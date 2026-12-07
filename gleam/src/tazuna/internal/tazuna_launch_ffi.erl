-module(tazuna_launch_ffi).
-export([unicode_stdout/0, argv/0, getenv/1, spawn/2, capture/1, gleam_build/0, exit/1, guard/1, os_arch/0, read_url/1, sha256_hex/1, gunzip/1, pid/0]).

%% Every line the launcher prints is UTF-8, whatever the locale: with none set, Erlang's standard output reads text as
%% Latin-1 and prints each character past it as \x{...}.
unicode_stdout() ->
    ok = io:setopts(standard_io, [{encoding, unicode}]),
    nil.

argv() ->
    [unicode:characters_to_binary(A) || A <- init:get_plain_arguments()].

getenv(Name) ->
    case os:getenv(unicode:characters_to_list(Name)) of
        false -> {error, nil};
        Value -> {ok, unicode:characters_to_binary(Value)}
    end.

%% Runs the engine, printing its whole lines only, so a UTF-8 sequence split across reads stays intact. A line the
%% engine left unfinished is no line, so it goes to standard error, and the result says so.
spawn(Path, Args) ->
    case run(Path, Args, [{line, 65536}], fun relay/2, {0, []}) of
        {ok, {Status, {Lines, Partial}}} ->
            Unfinished = iolist_size(Partial) > 0,
            case Unfinished of
                true -> ok = file:write(standard_error, [Partial, $\n]);
                false -> ok
            end,
            {ok, {ended, Status, Lines, Unfinished}};
        {error, Reason} -> {error, Reason}
    end.

relay({noeol, Part}, {Lines, Partial}) -> {Lines, [Partial, Part]};
relay({eol, Line}, {Lines, Partial}) ->
    io:put_chars([Partial, Line, $\n]),
    {Lines + 1, []}.

%% Runs Path with no arguments and returns its exit status and what it printed on standard output.
capture(Path) ->
    case run(Path, [], [], fun(Data, Out) -> [Out, Data] end, []) of
        {ok, {Status, Out}} ->
            case unicode:characters_to_binary(Out) of
                Text when is_binary(Text) -> {ok, {Status, Text}};
                _ -> {ok, {Status, <<"bytes that are not UTF-8">>}}
            end;
        {error, Reason} -> {error, Reason}
    end.

%% Runs Path with Args, folding each piece of its standard output into Acc with Handle, and returns its exit status
%% with the folded Acc. The port reports the end of the output and the exit status in either order, and a process that
%% is killed can report its status first, so both are awaited, and no output is lost.
run(Path, Args, Options, Handle, Acc) ->
    Spawn = {spawn_executable, unicode:characters_to_list(Path)},
    try open_port(Spawn, [{args, [unicode:characters_to_list(A) || A <- Args]},
                          exit_status, eof, binary, use_stdio | Options]) of
        Port ->
            Ended = drain(Port, Handle, Acc, none, false),
            port_close(Port),
            {ok, Ended}
    catch
        error:Reason -> {error, describe(Reason)}
    end.

drain(_, _, Acc, Status, true) when is_integer(Status) -> {Status, Acc};
drain(Port, Handle, Acc, Status, Eof) ->
    receive
        {Port, {data, Data}} -> drain(Port, Handle, Handle(Data, Acc), Status, Eof);
        {Port, eof} -> drain(Port, Handle, Acc, Status, true);
        {Port, {exit_status, Code}} -> drain(Port, Handle, Acc, Code, Eof)
    end.

%% Runs `gleam build` in the current directory. Gleam's own lines reach the user as Gleam prints them: its standard
%% error is the launcher's, and what it prints on standard output goes to standard error, since the launcher's standard
%% output holds only its JSON lines.
gleam_build() ->
    case os:find_executable("gleam") of
        false -> {error, <<"there is no gleam on PATH">>};
        Gleam ->
            ToStderr = fun(Data, ok) -> _ = file:write(standard_error, Data), ok end,
            case run(Gleam, ["build"], [], ToStderr, ok) of
                {ok, {Status, ok}} -> {ok, Status};
                {error, Reason} -> {error, Reason}
            end
    end.

exit(Code) ->
    erlang:halt(Code).

%% Runs F, turning an exception it raises into an error that names it, on one line.
guard(F) ->
    try {ok, F()}
    catch
        Class:Reason -> {error, unicode:characters_to_binary(io_lib:format("~tw: ~tw", [Class, Reason]))}
    end.

%% The operating system and the architecture, as the release's asset names spell them.
os_arch() ->
    Os = case os:type() of
             {unix, darwin} -> <<"darwin">>;
             {win32, _} -> <<"win32">>;
             {_, Name} -> atom_to_binary(Name)
         end,
    Arch = case os:type() of
               {win32, _} -> os:getenv("PROCESSOR_ARCHITECTURE", "");
               _ -> erlang:system_info(system_architecture)
           end,
    {Os, arch(string:lowercase(Arch))}.

arch("x86_64" ++ _) -> <<"x64">>;
arch("amd64" ++ _) -> <<"x64">>;
arch("aarch64" ++ _) -> <<"arm64">>;
arch("arm64" ++ _) -> <<"arm64">>;
arch(Other) -> unicode:characters_to_binary(hd(string:split(Other, "-"))).

read_url(<<"file://", Path/binary>>) ->
    case file:read_file(Path) of
        {ok, Bits} -> {ok, Bits};
        {error, Reason} -> {error, atom_to_binary(Reason)}
    end;
read_url(Url) ->
    try
        {ok, _} = application:ensure_all_started(ssl),
        {ok, _} = application:ensure_all_started(inets),
        Ssl = [{verify, verify_peer}, {cacerts, public_key:cacerts_get()},
               {customize_hostname_check,
                [{match_fun, public_key:pkix_verify_hostname_match_fun(https)}]}],
        httpc:request(get, {unicode:characters_to_list(Url), [{"user-agent", "tazuna"}]},
                      [{ssl, Ssl}, {autoredirect, true}], [{body_format, binary}])
    of
        {ok, {{_, 200, _}, _, Body}} -> {ok, Body};
        {ok, {{_, Status, _}, _, _}} -> {error, <<"HTTP status ", (integer_to_binary(Status))/binary>>};
        {error, Reason} -> {error, describe(Reason)}
    catch
        Class:Reason -> {error, describe({Class, Reason})}
    end.

describe(Term) ->
    unicode:characters_to_binary(io_lib:format("~p", [Term])).

sha256_hex(Bits) ->
    binary:encode_hex(crypto:hash(sha256, Bits), lowercase).

gunzip(Bits) ->
    try zlib:gunzip(Bits) of
        Out -> {ok, Out}
    catch
        _:Reason -> {error, describe(Reason)}
    end.

pid() ->
    list_to_integer(os:getpid()).
