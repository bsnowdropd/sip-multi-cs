using System.Net;
using System.Net.Sockets;
using System.Security.Cryptography;
using System.Text;
using System.Text.RegularExpressions;

namespace SipMulti;

internal sealed class RegState
{
    public required string Suffix { get; init; }
    public int CSeq { get; set; }
    public int Expires { get; set; }
    public required string Tag { get; init; }
}

internal sealed class CallState
{
    public required int ShortId { get; init; }
    public required string CallId { get; init; }
    public required string Suffix { get; init; }
    public required string SockSuffix { get; init; }
    public required string User { get; init; }
    public required bool IsOutbound { get; init; }
    public string State { get; set; } = "ringing"; // calling, ringing, answered
    public required string LocalTag { get; init; }
    public string RemoteTag { get; set; } = "";
    public required string LocalUri { get; init; }
    public required string RemoteUri { get; set; }
    public List<(string Key, string Value)> InviteHeaders { get; set; } = new();
    public required IPEndPoint RemoteEndPoint { get; init; }
    public required string Peer { get; init; }
    public DateTime StartTime { get; init; }
    public DateTime? AnswerTime { get; set; }
    public required string Sdp { get; init; }
    public string RemoteContact { get; set; } = "";
    public List<string> RecordRoutes { get; set; } = new();
    public int LocalCSeq { get; set; } = 1;
    public bool AuthRetried { get; set; }
    public string PendingReferTo { get; set; } = "";
    public bool ReferAuthRetried { get; set; }
}

internal sealed class SipMultiClient : IDisposable
{
    private const int DefaultPort = 5060;
    private const int RegisterExpires = 300;

    private readonly string _host;
    private readonly IPAddress _remoteIp;
    private readonly int _remotePort;
    private readonly string _localIp;
    private readonly string _password;
    private readonly string[] _suffixes;
    private readonly bool _debug;

    private readonly Dictionary<string, string> _users = new();
    private readonly Dictionary<string, string> _userToSuffix = new();
    private readonly Dictionary<string, UdpClient> _clients = new();
    private readonly Dictionary<string, int> _ports = new();

    private readonly object _lock = new();
    private readonly Dictionary<string, RegState> _regState = new();
    private readonly Dictionary<string, bool> _registered = new();
    private readonly Dictionary<int, CallState> _calls = new();
    private int _nextShortId = 1;
    private int _rtpPortCounter = 20000;
    private volatile bool _running = true;

    public SipMultiClient(string[] suffixes, string password, string host, string prefix = "", int basePort = DefaultPort, bool debug = false)
    {
        if (string.IsNullOrWhiteSpace(host))
            throw new ArgumentException("SIP host is required.", nameof(host));
        _host = host.Trim();
        _remoteIp = Dns.GetHostAddresses(_host).First(ip => ip.AddressFamily == AddressFamily.InterNetwork);
        _remotePort = DefaultPort;
        _localIp = GetLocalIp(_remoteIp, _remotePort);
        _password = password;
        _suffixes = suffixes;
        _debug = debug;

        for (int i = 0; i < suffixes.Length; i++)
        {
            string s = suffixes[i];
            string user = string.IsNullOrEmpty(prefix) ? s : prefix + s;
            int port = basePort + i * 2;
            _users[s] = user;
            _userToSuffix[user] = s;
            _registered[s] = false;

            var udp = new UdpClient(new IPEndPoint(IPAddress.Any, port));
            _clients[s] = udp;
            _ports[s] = port;
        }
    }

    private static string NowStr() => DateTime.Now.ToString("HH:mm:ss");

    private static string RandomHex(int bytes) =>
        Convert.ToHexString(RandomNumberGenerator.GetBytes(bytes)).ToLowerInvariant();

    private static string Md5Hex(string text)
    {
        byte[] hash = MD5.HashData(Encoding.UTF8.GetBytes(text));
        return Convert.ToHexString(hash).ToLowerInvariant();
    }

    private static string GetLocalIp(IPAddress targetIp, int targetPort)
    {
        using var s = new Socket(AddressFamily.InterNetwork, SocketType.Dgram, ProtocolType.Udp);
        s.Connect(new IPEndPoint(targetIp, targetPort));
        return ((IPEndPoint)s.LocalEndPoint!).Address.ToString();
    }

    private static (string StartLine, List<(string Key, string Value)> Headers, string Body)? ParseSip(byte[] data)
    {
        string text = Encoding.UTF8.GetString(data);
        int sepIdx = text.IndexOf("\r\n\r\n", StringComparison.Ordinal);
        string head;
        string body;
        if (sepIdx >= 0)
        {
            head = text[..sepIdx];
            body = text[(sepIdx + 4)..];
        }
        else
        {
            sepIdx = text.IndexOf("\n\n", StringComparison.Ordinal);
            head = sepIdx >= 0 ? text[..sepIdx] : text;
            body = sepIdx >= 0 ? text[(sepIdx + 2)..] : "";
        }

        var lines = head.Split('\n')
            .Select(l => l.TrimEnd('\r'))
            .Where(l => !string.IsNullOrWhiteSpace(l))
            .ToList();
        if (lines.Count == 0)
            return null;

        var headers = new List<(string, string)>();
        for (int i = 1; i < lines.Count; i++)
        {
            int colon = lines[i].IndexOf(':');
            if (colon > 0)
            {
                headers.Add((lines[i][..colon].Trim(), lines[i][(colon + 1)..].Trim()));
            }
        }
        return (lines[0], headers, body);
    }

    private static List<string> GetHeaders(List<(string Key, string Value)> headers, string name) =>
        headers.Where(h => h.Key.Equals(name, StringComparison.OrdinalIgnoreCase)).Select(h => h.Value).ToList();

    private static string GetHeader(List<(string Key, string Value)> headers, string name, string def = "") =>
        headers.FirstOrDefault(h => h.Key.Equals(name, StringComparison.OrdinalIgnoreCase)).Value ?? def;

    private static string ExtractUriUser(string val)
    {
        var m = Regex.Match(val, @"sip:([^@>;:\s]+)");
        return m.Success ? m.Groups[1].Value : val;
    }

    private static string ExtractUri(string val)
    {
        var m = Regex.Match(val, @"<(sip:[^>]+)>");
        if (m.Success) return m.Groups[1].Value;
        m = Regex.Match(val, @"(sip:[^\s;>]+)");
        return m.Success ? m.Groups[1].Value : "";
    }

    private static string ExtractTag(string val)
    {
        var m = Regex.Match(val, @";\s*tag=([^;\s>]+)", RegexOptions.IgnoreCase);
        return m.Success ? m.Groups[1].Value : "";
    }

    private void Send(string suffix, string msg, IPEndPoint? ep = null)
    {
        ep ??= new IPEndPoint(_remoteIp, _remotePort);
        byte[] bytes = Encoding.UTF8.GetBytes(msg);
        try
        {
            _clients[suffix].Send(bytes, bytes.Length, ep);
        }
        catch (ObjectDisposedException) { }
    }

    private string BuildDigestAuthHeader(string method, string uri, string suffix, string startLine, List<(string Key, string Value)> headers)
    {
        bool is401 = startLine.Contains(" 401 ", StringComparison.Ordinal);
        string challenge = GetHeader(headers, is401 ? "WWW-Authenticate" : "Proxy-Authenticate");
        var mRealm = Regex.Match(challenge, @"realm=""([^""]+)""");
        var mNonce = Regex.Match(challenge, @"nonce=""([^""]+)""");
        if (!mNonce.Success) return "";

        string realm = mRealm.Success ? mRealm.Groups[1].Value : _host;
        string nonce = mNonce.Groups[1].Value;
        var mQop = Regex.Match(challenge, @"qop=""([^""]+)""");

        string user = _users[suffix];
        string ha1 = Md5Hex($"{user}:{realm}:{_password}");
        string ha2 = Md5Hex($"{method}:{uri}");
        string hdrName = is401 ? "Authorization" : "Proxy-Authorization";

        if (mQop.Success && mQop.Groups[1].Value.Split(',').Contains("auth"))
        {
            const string nc = "00000001";
            string cnonce = RandomHex(4);
            string resp = Md5Hex($"{ha1}:{nonce}:{nc}:{cnonce}:auth:{ha2}");
            return $"{hdrName}: Digest username=\"{user}\", realm=\"{realm}\", nonce=\"{nonce}\", " +
                   $"uri=\"{uri}\", response=\"{resp}\", algorithm=MD5, qop=auth, nc={nc}, cnonce=\"{cnonce}\"";
        }
        else
        {
            string resp = Md5Hex($"{ha1}:{nonce}:{ha2}");
            return $"{hdrName}: Digest username=\"{user}\", realm=\"{realm}\", nonce=\"{nonce}\", " +
                   $"uri=\"{uri}\", response=\"{resp}\", algorithm=MD5";
        }
    }

    private string BuildRegister(string suffix, int expires, int cseq, string callId, string tag, string authHeader = "")
    {
        string user = _users[suffix];
        int lport = _ports[suffix];
        string branch = "z9hG4bK" + RandomHex(6);
        string contact = expires == 0 ? "*" : $"<sip:{user}@{_localIp}:{lport}>";

        var lines = new List<string>
        {
            $"REGISTER sip:{_host} SIP/2.0",
            $"Via: SIP/2.0/UDP {_localIp}:{lport};rport;branch={branch}",
            "Max-Forwards: 70",
            $"From: <sip:{user}@{_host}>;tag={tag}",
            $"To: <sip:{user}@{_host}>",
            $"Call-ID: {callId}",
            $"CSeq: {cseq} REGISTER",
            $"Contact: {contact}",
            $"Expires: {expires}",
            "User-Agent: SipMultiCS/1.1"
        };
        if (!string.IsNullOrEmpty(authHeader))
            lines.Add(authHeader);
        lines.Add("Content-Length: 0");
        lines.Add("");
        lines.Add("");
        return string.Join("\r\n", lines);
    }

    private void RegisterAll(int expires = RegisterExpires)
    {
        foreach (string s in _suffixes)
        {
            string callId = $"{RandomHex(8)}@{_localIp}";
            string tag = RandomHex(4);
            lock (_lock)
            {
                _regState[callId] = new RegState
                {
                    Suffix = s,
                    CSeq = 1,
                    Expires = expires,
                    Tag = tag
                };
            }
            Send(s, BuildRegister(s, expires, 1, callId, tag));
        }
    }

    private void HandleRegAuthChallenge(string startLine, List<(string Key, string Value)> headers)
    {
        string callId = GetHeader(headers, "Call-ID");
        RegState? st;
        int cseq;
        lock (_lock)
        {
            if (!_regState.TryGetValue(callId, out st))
                return;
            st.CSeq++;
            cseq = st.CSeq;
        }

        if (cseq > 4)
        {
            Console.WriteLine($"[{NowStr()}] AUTH FAILED _{st.Suffix}");
            return;
        }

        string auth = BuildDigestAuthHeader("REGISTER", $"sip:{_host}", st.Suffix, startLine, headers);
        if (!string.IsNullOrEmpty(auth))
            Send(st.Suffix, BuildRegister(st.Suffix, st.Expires, cseq, callId, st.Tag, auth));
    }

    private string BuildResponse(
        string suffix,
        int statusCode,
        string reason,
        List<(string Key, string Value)> reqHeaders,
        string toTag = "",
        string contactUser = "",
        string body = "",
        string contentType = "")
    {
        int lport = _ports[suffix];
        var lines = new List<string> { $"SIP/2.0 {statusCode} {reason}" };
        foreach (string v in GetHeaders(reqHeaders, "Via"))
            lines.Add($"Via: {v}");
        foreach (string rr in GetHeaders(reqHeaders, "Record-Route"))
            lines.Add($"Record-Route: {rr}");
        lines.Add($"From: {GetHeader(reqHeaders, "From")}");
        string toHdr = GetHeader(reqHeaders, "To");
        if (!string.IsNullOrEmpty(toTag) && !toHdr.Contains(";tag=", StringComparison.OrdinalIgnoreCase))
            toHdr = $"{toHdr};tag={toTag}";
        lines.Add($"To: {toHdr}");
        lines.Add($"Call-ID: {GetHeader(reqHeaders, "Call-ID")}");
        lines.Add($"CSeq: {GetHeader(reqHeaders, "CSeq")}");
        if (!string.IsNullOrEmpty(contactUser))
            lines.Add($"Contact: <sip:{contactUser}@{_localIp}:{lport}>");
        lines.Add("User-Agent: SipMultiCS/1.1");
        if (!string.IsNullOrEmpty(contentType))
            lines.Add($"Content-Type: {contentType}");
        int bodyLen = Encoding.UTF8.GetByteCount(body);
        lines.Add($"Content-Length: {bodyLen}");
        lines.Add("");
        lines.Add(body);
        return string.Join("\r\n", lines);
    }

    private string MakeSdp(int rtpPort)
    {
        long sid = DateTimeOffset.UtcNow.ToUnixTimeSeconds();
        return string.Join("\r\n", new[]
        {
            "v=0",
            $"o=sipmulti {sid} {sid} IN IP4 {_localIp}",
            "s=SipMultiCS",
            $"c=IN IP4 {_localIp}",
            "t=0 0",
            $"m=audio {rtpPort} RTP/AVP 0 8",
            "a=rtpmap:0 PCMU/8000",
            "a=rtpmap:8 PCMA/8000",
            "a=sendrecv",
            ""
        });
    }

    private string BuildOutboundInvite(CallState c, string authHeader = "")
    {
        int lport = _ports[c.SockSuffix];
        string branch = "z9hG4bK" + RandomHex(6);
        var lines = new List<string>
        {
            $"INVITE {c.RemoteUri} SIP/2.0",
            $"Via: SIP/2.0/UDP {_localIp}:{lport};rport;branch={branch}",
            "Max-Forwards: 70",
            $"From: <{c.LocalUri}>;tag={c.LocalTag}",
            $"To: <{c.RemoteUri}>",
            $"Call-ID: {c.CallId}",
            $"CSeq: {c.LocalCSeq} INVITE",
            $"Contact: <sip:{c.User}@{_localIp}:{lport}>",
            "Allow: INVITE, ACK, CANCEL, BYE, REFER, NOTIFY, OPTIONS",
            "User-Agent: SipMultiCS/1.1",
            "Content-Type: application/sdp"
        };
        if (!string.IsNullOrEmpty(authHeader))
            lines.Add(authHeader);
        lines.Add($"Content-Length: {Encoding.UTF8.GetByteCount(c.Sdp)}");
        lines.Add("");
        lines.Add(c.Sdp);
        return string.Join("\r\n", lines);
    }

    private string BuildAck(CallState c, List<(string Key, string Value)> respHeaders, string reqUri, int cseqNum)
    {
        int lport = _ports[c.SockSuffix];
        string branch = "z9hG4bK" + RandomHex(6);
        string fromHdr = c.IsOutbound ? $"<{c.LocalUri}>;tag={c.LocalTag}" : GetHeader(respHeaders, "From");
        string toHdr = GetHeader(respHeaders, "To");
        if (string.IsNullOrEmpty(toHdr))
            toHdr = $"<{c.RemoteUri}>" + (string.IsNullOrEmpty(c.RemoteTag) ? "" : $";tag={c.RemoteTag}");

        var lines = new List<string>
        {
            $"ACK {reqUri} SIP/2.0",
            $"Via: SIP/2.0/UDP {_localIp}:{lport};rport;branch={branch}",
            "Max-Forwards: 70",
            $"From: {fromHdr}",
            $"To: {toHdr}",
            $"Call-ID: {c.CallId}",
            $"CSeq: {cseqNum} ACK"
        };
        foreach (string rr in c.RecordRoutes.AsEnumerable().Reverse())
            lines.Add($"Route: {rr}");
        lines.Add("Content-Length: 0");
        lines.Add("");
        lines.Add("");
        return string.Join("\r\n", lines);
    }

    private string BuildRefer(CallState c, string referTo, string authHeader = "")
    {
        int lport = _ports[c.SockSuffix];
        string branch = "z9hG4bK" + RandomHex(6);
        string reqUri = string.IsNullOrEmpty(c.RemoteContact) ? c.RemoteUri : c.RemoteContact;
        string fromHdr = $"<{c.LocalUri}>;tag={c.LocalTag}";
        string toHdr = $"<{c.RemoteUri}>" + (string.IsNullOrEmpty(c.RemoteTag) ? "" : $";tag={c.RemoteTag}");

        var lines = new List<string>
        {
            $"REFER {reqUri} SIP/2.0",
            $"Via: SIP/2.0/UDP {_localIp}:{lport};rport;branch={branch}",
            "Max-Forwards: 70",
            $"From: {fromHdr}",
            $"To: {toHdr}",
            $"Call-ID: {c.CallId}",
            $"CSeq: {c.LocalCSeq} REFER",
            $"Contact: <sip:{c.User}@{_localIp}:{lport}>",
            $"Refer-To: <{referTo}>",
            $"Referred-By: <{c.LocalUri}>",
            "User-Agent: SipMultiCS/1.1"
        };
        foreach (string rr in c.RecordRoutes.AsEnumerable().Reverse())
            lines.Add($"Route: {rr}");
        if (!string.IsNullOrEmpty(authHeader))
            lines.Add(authHeader);
        lines.Add("Content-Length: 0");
        lines.Add("");
        lines.Add("");
        return string.Join("\r\n", lines);
    }

    private void MakeOutboundCall(string suffix, string targetNumber)
    {
        if (!_clients.ContainsKey(suffix))
        {
            Console.WriteLine($"[{NowStr()}] Unknown account _{suffix}");
            return;
        }

        string targetUri = targetNumber.StartsWith("sip:", StringComparison.OrdinalIgnoreCase)
            ? targetNumber
            : $"sip:{targetNumber}@{_host}";

        CallState c;
        lock (_lock)
        {
            int sid = _nextShortId++;
            _rtpPortCounter += 2;
            c = new CallState
            {
                ShortId = sid,
                CallId = $"{RandomHex(8)}@{_localIp}",
                Suffix = suffix,
                SockSuffix = suffix,
                User = _users[suffix],
                IsOutbound = true,
                State = "calling",
                LocalTag = RandomHex(5),
                LocalUri = $"sip:{_users[suffix]}@{_host}",
                RemoteUri = targetUri,
                RemoteEndPoint = new IPEndPoint(_remoteIp, _remotePort),
                Peer = targetNumber,
                StartTime = DateTime.UtcNow,
                Sdp = MakeSdp(_rtpPortCounter),
                LocalCSeq = 1
            };
            _calls[sid] = c;
        }

        Send(suffix, BuildOutboundInvite(c));
        Console.WriteLine($"[{NowStr()}] <<< CALLING [#{c.ShortId}] _{suffix} -> {targetNumber} (cancel: b {c.ShortId})");
    }

    private void HandleInvite(string sockSuffix, string startLine, List<(string Key, string Value)> headers, IPEndPoint addr)
    {
        string callId = GetHeader(headers, "Call-ID");
        string suffix = sockSuffix;
        foreach (string candidate in new[] { startLine, GetHeader(headers, "To") })
        {
            string u = ExtractUriUser(candidate);
            if (_userToSuffix.TryGetValue(u, out string? mapped))
            {
                suffix = mapped;
                break;
            }
        }

        string user = _users[suffix];
        CallState? created = null;

        lock (_lock)
        {
            var existing = _calls.Values.FirstOrDefault(c => !c.IsOutbound && c.CallId == callId && c.Suffix == suffix);
            if (existing != null)
            {
                if (existing.State == "ringing")
                    Send(sockSuffix, BuildResponse(sockSuffix, 180, "Ringing", headers, existing.LocalTag, user), addr);
                else if (existing.State == "answered")
                    Send(sockSuffix, BuildResponse(sockSuffix, 200, "OK", headers, existing.LocalTag, user, existing.Sdp, "application/sdp"), addr);
                return;
            }

            int sid = _nextShortId++;
            _rtpPortCounter += 2;
            string localTag = RandomHex(5);
            string fromHdr = GetHeader(headers, "From");
            string caller = ExtractUriUser(fromHdr);
            created = new CallState
            {
                ShortId = sid,
                CallId = callId,
                Suffix = suffix,
                SockSuffix = sockSuffix,
                User = user,
                IsOutbound = false,
                State = "ringing",
                LocalTag = localTag,
                RemoteTag = ExtractTag(fromHdr),
                LocalUri = $"sip:{user}@{_host}",
                RemoteUri = ExtractUri(fromHdr),
                InviteHeaders = headers,
                RemoteEndPoint = addr,
                Peer = caller,
                StartTime = DateTime.UtcNow,
                Sdp = MakeSdp(_rtpPortCounter),
                RemoteContact = ExtractUri(GetHeader(headers, "Contact")),
                RecordRoutes = GetHeaders(headers, "Record-Route"),
                LocalCSeq = 100
            };
            _calls[sid] = created;
        }

        Send(sockSuffix, BuildResponse(sockSuffix, 100, "Trying", headers), addr);
        Send(sockSuffix, BuildResponse(sockSuffix, 180, "Ringing", headers, created.LocalTag, user), addr);
        Console.WriteLine($"\n[{NowStr()}] >>> RINGING [#{created.ShortId}] _{suffix} (from: {created.Peer}) [cmd: a {suffix} | r {suffix}]");
    }

    private void HandleCancel(string sockSuffix, List<(string Key, string Value)> headers, IPEndPoint addr)
    {
        string callId = GetHeader(headers, "Call-ID");
        CallState? call;
        double dur;

        lock (_lock)
        {
            call = _calls.Values.FirstOrDefault(c => c.CallId == callId && c.SockSuffix == sockSuffix);
            if (call == null)
            {
                Send(sockSuffix, BuildResponse(sockSuffix, 481, "Call/Transaction Does Not Exist", headers), addr);
                return;
            }
            dur = (DateTime.UtcNow - call.StartTime).TotalSeconds;
            _calls.Remove(call.ShortId);
        }

        Send(sockSuffix, BuildResponse(sockSuffix, 200, "OK", headers, call.LocalTag), addr);
        Send(sockSuffix, BuildResponse(sockSuffix, 487, "Request Terminated", call.InviteHeaders, call.LocalTag), addr);
        Console.WriteLine($"[{NowStr()}] --- CANCELLED [#{call.ShortId}] _{call.Suffix} (ringing: {dur:F1}s)");
    }

    private void HandleBye(string sockSuffix, List<(string Key, string Value)> headers, IPEndPoint addr)
    {
        string callId = GetHeader(headers, "Call-ID");
        CallState? call;

        lock (_lock)
        {
            call = _calls.Values.FirstOrDefault(c => c.CallId == callId && c.SockSuffix == sockSuffix);
            if (call != null)
                _calls.Remove(call.ShortId);
        }

        Send(sockSuffix, BuildResponse(sockSuffix, 200, "OK", headers), addr);
        if (call != null)
        {
            double dur = call.AnswerTime.HasValue ? (DateTime.UtcNow - call.AnswerTime.Value).TotalSeconds : 0.0;
            Console.WriteLine($"[{NowStr()}] --- ENDED [#{call.ShortId}] _{call.Suffix} (talk: {dur:F1}s)");
        }
    }

    private void HandleOptions(string sockSuffix, List<(string Key, string Value)> headers, IPEndPoint addr) =>
        Send(sockSuffix, BuildResponse(sockSuffix, 200, "OK", headers, RandomHex(4)), addr);

    private void HandleNotify(string sockSuffix, List<(string Key, string Value)> headers, string body, IPEndPoint addr)
    {
        Send(sockSuffix, BuildResponse(sockSuffix, 200, "OK", headers), addr);
        string line = body.Split('\n', StringSplitOptions.RemoveEmptyEntries).FirstOrDefault()?.Trim() ?? "";
        if (!string.IsNullOrEmpty(line))
            Console.WriteLine($"[{NowStr()}] NOTIFY _{sockSuffix}: {line}");
    }

    private void HandleCallResponse(string sockSuffix, string startLine, List<(string Key, string Value)> headers)
    {
        string callId = GetHeader(headers, "Call-ID");
        string cseqHdr = GetHeader(headers, "CSeq");
        var cseqParts = cseqHdr.Split(' ', StringSplitOptions.RemoveEmptyEntries);
        if (cseqParts.Length < 2) return;
        int.TryParse(cseqParts[0], out int cseqNum);
        string method = cseqParts[1].ToUpperInvariant();

        var mCode = Regex.Match(startLine, @"SIP/2\.0\s+(\d{3})");
        if (!mCode.Success) return;
        int code = int.Parse(mCode.Groups[1].Value);

        if (method == "INVITE")
        {
            CallState? c;
            lock (_lock)
            {
                c = _calls.Values.FirstOrDefault(x => x.CallId == callId && x.SockSuffix == sockSuffix);
            }
            if (c == null) return;

            if (code is 180 or 183)
            {
                lock (_lock) { if (c.State == "calling") c.State = "ringing"; }
                Console.WriteLine($"[{NowStr()}] ... RINGING [#{c.ShortId}] _{c.Suffix} -> {c.Peer}");
            }
            else if (code is 401 or 407)
            {
                Send(sockSuffix, BuildAck(c, headers, c.RemoteUri, cseqNum), c.RemoteEndPoint);
                bool retry = false;
                lock (_lock)
                {
                    if (!c.AuthRetried)
                    {
                        c.AuthRetried = true;
                        c.LocalCSeq++;
                        retry = true;
                    }
                    else
                    {
                        _calls.Remove(c.ShortId);
                    }
                }
                if (retry)
                {
                    string auth = BuildDigestAuthHeader("INVITE", c.RemoteUri, sockSuffix, startLine, headers);
                    Send(sockSuffix, BuildOutboundInvite(c, auth));
                }
                else
                {
                    Console.WriteLine($"[{NowStr()}] xxx OUTBOUND AUTH FAILED [#{c.ShortId}] _{c.Suffix}");
                }
            }
            else if (code == 200)
            {
                string contactUri = ExtractUri(GetHeader(headers, "Contact"));
                string reqUri = string.IsNullOrEmpty(contactUri) ? c.RemoteUri : contactUri;
                lock (_lock)
                {
                    c.State = "answered";
                    c.AnswerTime ??= DateTime.UtcNow;
                    c.RemoteTag = ExtractTag(GetHeader(headers, "To"));
                    if (!string.IsNullOrEmpty(contactUri)) c.RemoteContact = contactUri;
                    var rrs = GetHeaders(headers, "Record-Route");
                    if (rrs.Count > 0) c.RecordRoutes = rrs;
                }
                Send(sockSuffix, BuildAck(c, headers, reqUri, cseqNum), c.RemoteEndPoint);
                Console.WriteLine($"[{NowStr()}] +++ CONNECTED [#{c.ShortId}] _{c.Suffix} <-> {c.Peer}");
            }
            else if (code >= 300)
            {
                Send(sockSuffix, BuildAck(c, headers, c.RemoteUri, cseqNum), c.RemoteEndPoint);
                lock (_lock) { _calls.Remove(c.ShortId); }
                Console.WriteLine($"[{NowStr()}] xxx CALL FAILED [#{c.ShortId}] _{c.Suffix} -> {startLine}");
            }
        }
        else if (method == "REFER")
        {
            CallState? c;
            lock (_lock)
            {
                c = _calls.Values.FirstOrDefault(x => x.CallId == callId && x.SockSuffix == sockSuffix);
            }
            if (c == null) return;

            if ((code is 401 or 407) && !c.ReferAuthRetried && !string.IsNullOrEmpty(c.PendingReferTo))
            {
                string reqUri = string.IsNullOrEmpty(c.RemoteContact) ? c.RemoteUri : c.RemoteContact;
                lock (_lock)
                {
                    c.ReferAuthRetried = true;
                    c.LocalCSeq++;
                }
                string auth = BuildDigestAuthHeader("REFER", reqUri, sockSuffix, startLine, headers);
                Send(sockSuffix, BuildRefer(c, c.PendingReferTo, auth), c.RemoteEndPoint);
            }
            else if (code is 202 or 200)
            {
                Console.WriteLine($"[{NowStr()}] <-> TRANSFER ACCEPTED [#{c.ShortId}] _{c.Suffix}");
            }
            else if (code >= 300)
            {
                Console.WriteLine($"[{NowStr()}] xxx TRANSFER FAILED [#{c.ShortId}] _{c.Suffix}: {startLine}");
            }
        }
    }

    private CallState? FindCallLocked(string key, Func<CallState, bool> predicate)
    {
        if (int.TryParse(key, out int sid) && _calls.TryGetValue(sid, out CallState? byId) && predicate(byId))
            return byId;
        return _calls.Values.LastOrDefault(c => c.Suffix == key && predicate(c));
    }

    private void AnswerCall(string key)
    {
        CallState? target;
        string msg;
        lock (_lock)
        {
            target = FindCallLocked(key, c => !c.IsOutbound && c.State == "ringing");
            if (target == null)
            {
                Console.WriteLine($"[{NowStr()}] No incoming call on {key}");
                return;
            }
            target.State = "answered";
            target.AnswerTime = DateTime.UtcNow;
            msg = BuildResponse(
                target.SockSuffix, 200, "OK", target.InviteHeaders,
                target.LocalTag, target.User, target.Sdp, "application/sdp");
        }
        Send(target.SockSuffix, msg, target.RemoteEndPoint);
        Console.WriteLine($"[{NowStr()}] +++ ANSWERED [#{target.ShortId}] _{target.Suffix} (hangup: b {target.ShortId})");
    }

    private void RejectCall(string key)
    {
        CallState? target;
        string msg;
        lock (_lock)
        {
            target = FindCallLocked(key, c => !c.IsOutbound && c.State == "ringing");
            if (target == null)
            {
                Console.WriteLine($"[{NowStr()}] No incoming call on {key}");
                return;
            }
            msg = BuildResponse(target.SockSuffix, 486, "Busy Here", target.InviteHeaders, target.LocalTag);
            _calls.Remove(target.ShortId);
        }
        Send(target.SockSuffix, msg, target.RemoteEndPoint);
        Console.WriteLine($"[{NowStr()}] xxx REJECTED (486) [#{target.ShortId}] _{target.Suffix}");
    }

    private void ByeOrCancelCall(string key)
    {
        CallState? target;
        string msg;
        bool wasCancelled = false;
        double dur;
        lock (_lock)
        {
            target = string.IsNullOrEmpty(key)
                ? _calls.Values.LastOrDefault()
                : (FindCallLocked(key, c => c.State == "answered") ?? FindCallLocked(key, _ => true));

            if (target == null)
            {
                Console.WriteLine($"[{NowStr()}] No active call" + (string.IsNullOrEmpty(key) ? "" : $" for {key}"));
                return;
            }

            int lport = _ports[target.SockSuffix];
            string branch = "z9hG4bK" + RandomHex(6);
            _calls.Remove(target.ShortId);

            if (target.IsOutbound && target.State != "answered")
            {
                wasCancelled = true;
                var lines = new List<string>
                {
                    $"CANCEL {target.RemoteUri} SIP/2.0",
                    $"Via: SIP/2.0/UDP {_localIp}:{lport};rport;branch={branch}",
                    "Max-Forwards: 70",
                    $"From: <{target.LocalUri}>;tag={target.LocalTag}",
                    $"To: <{target.RemoteUri}>",
                    $"Call-ID: {target.CallId}",
                    $"CSeq: {target.LocalCSeq} CANCEL",
                    "Content-Length: 0",
                    "",
                    ""
                };
                msg = string.Join("\r\n", lines);
                dur = (DateTime.UtcNow - target.StartTime).TotalSeconds;
            }
            else
            {
                target.LocalCSeq++;
                string reqUri = string.IsNullOrEmpty(target.RemoteContact) ? target.RemoteUri : target.RemoteContact;
                string fromHdr = $"<{target.LocalUri}>;tag={target.LocalTag}";
                string toHdr = $"<{target.RemoteUri}>" + (string.IsNullOrEmpty(target.RemoteTag) ? "" : $";tag={target.RemoteTag}");

                var lines = new List<string>
                {
                    $"BYE {reqUri} SIP/2.0",
                    $"Via: SIP/2.0/UDP {_localIp}:{lport};rport;branch={branch}",
                    "Max-Forwards: 70",
                    $"From: {fromHdr}",
                    $"To: {toHdr}",
                    $"Call-ID: {target.CallId}",
                    $"CSeq: {target.LocalCSeq} BYE"
                };
                foreach (string rr in target.RecordRoutes.AsEnumerable().Reverse())
                    lines.Add($"Route: {rr}");
                lines.Add("Content-Length: 0");
                lines.Add("");
                lines.Add("");
                msg = string.Join("\r\n", lines);
                dur = target.AnswerTime.HasValue ? (DateTime.UtcNow - target.AnswerTime.Value).TotalSeconds : 0.0;
            }
        }

        Send(target.SockSuffix, msg, target.RemoteEndPoint);
        Console.WriteLine(wasCancelled
            ? $"[{NowStr()}] --- CANCELLED OUTBOUND [#{target.ShortId}] _{target.Suffix}"
            : $"[{NowStr()}] --- HANGUP [#{target.ShortId}] _{target.Suffix} (talk: {dur:F1}s)");
    }

    private void BlindTransfer(string key, string targetNumber)
    {
        CallState? c;
        string referTo = targetNumber.StartsWith("sip:", StringComparison.OrdinalIgnoreCase)
            ? targetNumber
            : $"sip:{targetNumber}@{_host}";
        string msg;
        lock (_lock)
        {
            c = FindCallLocked(key, x => x.State == "answered");
            if (c == null)
            {
                Console.WriteLine($"[{NowStr()}] No answered call for {key}");
                return;
            }
            c.LocalCSeq++;
            c.PendingReferTo = referTo;
            c.ReferAuthRetried = false;
            msg = BuildRefer(c, referTo);
        }
        Send(c.SockSuffix, msg, c.RemoteEndPoint);
        Console.WriteLine($"[{NowStr()}] <-> BLIND TRANSFER [#{c.ShortId}] _{c.Suffix} -> {targetNumber}");
    }

    private void AttendedTransfer(string arg1, string arg2)
    {
        CallState? c1 = null;
        CallState? c2 = null;
        string referTo;
        string msg;

        lock (_lock)
        {
            if (string.IsNullOrEmpty(arg2))
            {
                var list = _calls.Values.Where(x => x.Suffix == arg1 && x.State == "answered").OrderBy(x => x.ShortId).ToList();
                if (list.Count < 2)
                {
                    Console.WriteLine($"[{NowStr()}] Need 2 answered calls on _{arg1} (or use: at <id1> <id2>)");
                    return;
                }
                c1 = list[^2];
                c2 = list[^1];
            }
            else
            {
                c1 = FindCallLocked(arg1, x => x.State == "answered");
                c2 = FindCallLocked(arg2, x => x.State == "answered");
                if (c1 == null || c2 == null)
                {
                    Console.WriteLine($"[{NowStr()}] Both calls must be answered (check with 's')");
                    return;
                }
            }

            string replaces = Uri.EscapeDataString($"{c2.CallId};to-tag={c2.RemoteTag};from-tag={c2.LocalTag}");
            string baseUri = c2.RemoteUri.Split('?')[0];
            referTo = $"{baseUri}?Replaces={replaces}";

            c1.LocalCSeq++;
            c1.PendingReferTo = referTo;
            c1.ReferAuthRetried = false;
            msg = BuildRefer(c1, referTo);
        }

        Send(c1.SockSuffix, msg, c1.RemoteEndPoint);
        Console.WriteLine($"[{NowStr()}] <-> ATTENDED TRANSFER [#{c1.ShortId}] <-> [#{c2.ShortId}]");
    }

    private void PrintStatus()
    {
        lock (_lock)
        {
            string regStr = string.Join(", ", _suffixes.Select(s =>
                $"_{s}({_ports[s]}):{(_registered[s] ? "ONLINE" : "offline")}"));
            Console.WriteLine($"[{NowStr()}] Status: {regStr}");
            foreach (var c in _calls.Values.OrderBy(x => x.ShortId))
                Console.WriteLine($"  - [#{c.ShortId}] _{c.Suffix} ({(c.IsOutbound ? "OUT" : "IN")}): {c.State} <-> {c.Peer}");
        }
    }

    private void RecvWorker(string sockSuffix, UdpClient udp)
    {
        while (_running)
        {
            IPEndPoint? addr = null;
            byte[] data;
            try
            {
                data = udp.Receive(ref addr);
            }
            catch (SocketException)
            {
                if (!_running) break;
                continue;
            }
            catch (ObjectDisposedException)
            {
                break;
            }

            var parsed = ParseSip(data);
            if (parsed == null) continue;
            var (startLine, headers, body) = parsed.Value;
            if (_debug)
                Console.WriteLine($"[DBG _{sockSuffix}] {startLine}");

            if (startLine.StartsWith("SIP/2.0 ", StringComparison.Ordinal))
            {
                string cseq = GetHeader(headers, "CSeq");
                if (cseq.Contains("REGISTER", StringComparison.OrdinalIgnoreCase))
                {
                    if (startLine.Contains(" 401 ", StringComparison.Ordinal) || startLine.Contains(" 407 ", StringComparison.Ordinal))
                    {
                        HandleRegAuthChallenge(startLine, headers);
                    }
                    else if (startLine.Contains(" 200 ", StringComparison.Ordinal))
                    {
                        string cid = GetHeader(headers, "Call-ID");
                        RegState? st;
                        lock (_lock)
                        {
                            _regState.TryGetValue(cid, out st);
                            if (st != null)
                                _registered[st.Suffix] = st.Expires > 0;
                        }
                        if (st != null)
                        {
                            string lbl = st.Expires > 0 ? $"ONLINE (port {_ports[st.Suffix]})" : "OFFLINE (deregistered)";
                            Console.WriteLine($"[{NowStr()}] _{st.Suffix} -> {lbl}");
                        }
                    }
                }
                else
                {
                    HandleCallResponse(sockSuffix, startLine, headers);
                }
            }
            else if (addr != null)
            {
                string method = startLine.Split(' ', 2)[0].ToUpperInvariant();
                switch (method)
                {
                    case "INVITE":
                        HandleInvite(sockSuffix, startLine, headers, addr);
                        break;
                    case "CANCEL":
                        HandleCancel(sockSuffix, headers, addr);
                        break;
                    case "BYE":
                        HandleBye(sockSuffix, headers, addr);
                        break;
                    case "OPTIONS":
                        HandleOptions(sockSuffix, headers, addr);
                        break;
                    case "NOTIFY":
                        HandleNotify(sockSuffix, headers, body, addr);
                        break;
                }
            }
        }
    }

    private void ReregisterLoop()
    {
        while (_running)
        {
            for (int i = 0; i < RegisterExpires - 60 && _running; i++)
                Thread.Sleep(1000);
            if (_running)
                RegisterAll(RegisterExpires);
        }
    }

    public void Shutdown()
    {
        if (!_running) return;
        Console.WriteLine($"\n[{NowStr()}] Deregistering all accounts...");
        RegisterAll(expires: 0);
        Thread.Sleep(1200);
        _running = false;
        foreach (var udp in _clients.Values)
        {
            try { udp.Close(); } catch { }
        }
    }

    public void Run()
    {
        string portsInfo = string.Join(", ", _suffixes.Select(s => $"_{s}:{_ports[s]}"));
        Console.WriteLine($"Local IP: {_localIp} ({portsInfo}) -> {_host} ({_remoteIp}:{_remotePort})");
        Console.WriteLine("Commands:");
        Console.WriteLine("  a <100|id>            - answer incoming call");
        Console.WriteLine("  r <100|id>            - reject incoming call (486)");
        Console.WriteLine("  b [100|id]            - hangup / cancel call");
        Console.WriteLine("  c <100> <num>         - outbound call (number, 101, or scheme ext)");
        Console.WriteLine("  t <100|id> <num>      - blind transfer (REFER)");
        Console.WriteLine("  at <100> | <id1> <id2>- attended transfer (REFER + Replaces)");
        Console.WriteLine("  s                     - status & active calls");
        Console.WriteLine("  q                     - quit\n");

        foreach (var (s, udp) in _clients)
            new Thread(() => RecvWorker(s, udp)) { IsBackground = true }.Start();
        new Thread(ReregisterLoop) { IsBackground = true }.Start();

        RegisterAll(RegisterExpires);

        while (_running)
        {
            string? line = Console.ReadLine();
            if (line == null) break;
            var parts = line.Trim().Split(' ', StringSplitOptions.RemoveEmptyEntries);
            if (parts.Length == 0) continue;
            string cmd = parts[0].ToLowerInvariant();
            string arg1 = parts.Length > 1 ? parts[1] : "";
            string arg2 = parts.Length > 2 ? parts[2] : "";

            switch (cmd)
            {
                case "a":
                case "answer":
                    if (string.IsNullOrEmpty(arg1)) Console.WriteLine("Usage: a <100|id>");
                    else AnswerCall(arg1);
                    break;
                case "r":
                case "reject":
                    if (string.IsNullOrEmpty(arg1)) Console.WriteLine("Usage: r <100|id>");
                    else RejectCall(arg1);
                    break;
                case "b":
                case "bye":
                    ByeOrCancelCall(arg1);
                    break;
                case "c":
                case "call":
                    if (string.IsNullOrEmpty(arg1) || string.IsNullOrEmpty(arg2))
                        Console.WriteLine("Usage: c <100|101|102> <number>");
                    else
                        MakeOutboundCall(arg1, arg2);
                    break;
                case "t":
                case "xfer":
                    if (string.IsNullOrEmpty(arg1) || string.IsNullOrEmpty(arg2))
                        Console.WriteLine("Usage: t <100|id> <target_number>");
                    else
                        BlindTransfer(arg1, arg2);
                    break;
                case "at":
                    if (string.IsNullOrEmpty(arg1))
                        Console.WriteLine("Usage: at <100>  OR  at <id1> <id2>");
                    else
                        AttendedTransfer(arg1, arg2);
                    break;
                case "s":
                case "status":
                    PrintStatus();
                    break;
                case "q":
                case "quit":
                case "exit":
                    Shutdown();
                    return;
                default:
                    Console.WriteLine("Commands: a, r, b, c <acc> <num>, t <acc|id> <num>, at <acc|id1 id2>, s, q");
                    break;
            }
        }
        Shutdown();
    }

    public void Dispose() => Shutdown();
}

internal static class Program
{
    public static void Main(string[] args)
    {
        bool debug = false;
        int basePort = 5060;
        string? host = null;
        string prefix = "";
        string? password = null;
        var accounts = new List<string>();

        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--debug") debug = true;
            else if (args[i] == "--port" && i + 1 < args.Length && int.TryParse(args[++i], out int p)) basePort = p;
            else if (args[i] == "--host" && i + 1 < args.Length) host = args[++i];
            else if (args[i] == "--prefix" && i + 1 < args.Length) prefix = args[++i];
            else if ((args[i] == "--pass" || args[i] == "--password") && i + 1 < args.Length) password = args[++i];
            else accounts.Add(args[i]);
        }

        if (string.IsNullOrWhiteSpace(host))
        {
            Console.Write("SIP host (e.g. sip.example.com): ");
            host = Console.ReadLine()?.Trim();
        }

        if (string.IsNullOrWhiteSpace(host))
        {
            Console.WriteLine("No SIP host provided. Exiting.");
            return;
        }

        if (accounts.Count == 0)
        {
            Console.Write("Account prefix (optional, Enter if full usernames): ");
            prefix = Console.ReadLine()?.Trim() ?? "";

            Console.Write("Accounts (space or comma separated, e.g. 100 101): ");
            string? accLine = Console.ReadLine();
            if (!string.IsNullOrWhiteSpace(accLine))
                accounts.AddRange(accLine.Split(new[] { ' ', ',' }, StringSplitOptions.RemoveEmptyEntries));
        }

        if (accounts.Count == 0)
        {
            Console.WriteLine("No accounts provided. Exiting.");
            return;
        }

        if (string.IsNullOrEmpty(password))
        {
            Console.Write("SIP password: ");
            password = ReadPassword();
        }

        if (string.IsNullOrEmpty(password))
        {
            Console.WriteLine("No password provided. Exiting.");
            return;
        }

        using var client = new SipMultiClient(accounts.ToArray(), password, host, prefix, basePort, debug);
        Console.CancelKeyPress += (_, e) =>
        {
            e.Cancel = true;
            client.Shutdown();
            Environment.Exit(0);
        };
        client.Run();
    }

    private static string ReadPassword()
    {
        var sb = new System.Text.StringBuilder();
        while (true)
        {
            var key = Console.ReadKey(intercept: true);
            if (key.Key == ConsoleKey.Enter)
            {
                Console.WriteLine();
                return sb.ToString();
            }
            if (key.Key == ConsoleKey.Backspace)
            {
                if (sb.Length > 0) sb.Length--;
                continue;
            }
            if (!char.IsControl(key.KeyChar))
                sb.Append(key.KeyChar);
        }
    }
}
