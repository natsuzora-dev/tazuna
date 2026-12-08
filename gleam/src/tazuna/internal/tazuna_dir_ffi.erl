-module(tazuna_dir_ffi).
-export([write_new/2, random_hex/1, digest/2, system/0]).

%% Creates Path and writes Bits to it, failing where any file, a symbolic link included, is already there: the
%% exclusive open never follows a link at Path.
write_new(Path, Bits) ->
    case file:open(Path, [write, exclusive, binary, raw]) of
        {ok, File} ->
            Written = file:write(File, Bits),
            Closed = file:close(File),
            case {Written, Closed} of
                {ok, ok} -> {ok, nil};
                {{error, Reason}, _} -> {error, atom_to_binary(Reason)};
                {_, {error, Reason}} -> {error, atom_to_binary(Reason)}
            end;
        {error, Reason} -> {error, atom_to_binary(Reason)}
    end.

%% Digits random hex digits, Digits even.
random_hex(Digits) ->
    binary:encode_hex(crypto:strong_rand_bytes(Digits div 2), lowercase).

%% The first Digits hex digits of the SHA-256 of Bits.
digest(Bits, Digits) ->
    binary:part(binary:encode_hex(crypto:hash(sha256, Bits), lowercase), 0, Digits).

system() ->
    case os:type() of
        {win32, _} -> windows;
        {unix, darwin} -> macos;
        _ -> linux
    end.
