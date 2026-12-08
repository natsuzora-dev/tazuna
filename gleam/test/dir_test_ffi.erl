-module(dir_test_ffi).
-export([calls/1]).

%% What the Erlang source at Path can call outside its own module, read off the Core Erlang the compiler makes of it:
%% after macros, with imported and auto-imported functions resolved to their modules, so the spelling of a call does
%% not matter. In Core a module reaches another only by a remote call, or by an external fun, which is a literal or
%% made by erlang:make_fun/3. Guard BIFs and operators are left out: they compute a value and do nothing else. A call
%% whose module or function is not a literal comes back as "M:F", since it can call anything. A call of httpc:request/4
%% comes back with its options, or "_" where they are not a literal: one option, {stream, Path}, writes the body to a
%% file.
calls(Path) ->
    case compile:file(unicode:characters_to_list(Path), [to_core, binary, return_errors]) of
        {ok, _, Core} ->
            Found = cerl_trees:fold(fun(Node, Acc) -> node_calls(Node) ++ Acc end, [], Core),
            {ok, lists:usort(Found)};
        {error, Errors, _} ->
            {error, unicode:characters_to_binary(io_lib:format("~tp", [Errors]))}
    end.

node_calls(Node) ->
    case cerl:type(Node) of
        call ->
            M = cerl:call_module(Node),
            F = cerl:call_name(Node),
            case cerl:is_c_atom(M) andalso cerl:is_c_atom(F) of
                true ->
                    case named(cerl:atom_val(M), cerl:atom_val(F), cerl:call_arity(Node)) of
                        [<<"httpc:request/4">> = Name] ->
                            [<<Name/binary, " ", (options(lists:last(cerl:call_args(Node))))/binary>>];
                        Named -> Named
                    end;
                false -> [<<"M:F">>]
            end;
        literal -> lists:append([named(M, F, A) || {M, F, A} <- funs(cerl:concrete(Node))]);
        _ -> []
    end.

options(Node) ->
    Folded = cerl:fold_literal(Node),
    case cerl:is_literal(Folded) of
        true -> unicode:characters_to_binary(io_lib:format("~tp", [cerl:concrete(Folded)]));
        false -> <<"_">>
    end.

named(erlang, F, A) ->
    Pure = erl_internal:guard_bif(F, A) orelse erl_internal:arith_op(F, A) orelse erl_internal:comp_op(F, A)
        orelse erl_internal:bool_op(F, A) orelse erl_internal:list_op(F, A),
    case Pure of
        true -> [];
        false -> [name(erlang, F, A)]
    end;
named(M, F, A) -> [name(M, F, A)].

name(M, F, A) ->
    unicode:characters_to_binary(io_lib:format("~ts:~ts/~b", [M, F, A])).

funs(F) when is_function(F) ->
    {module, M} = erlang:fun_info(F, module),
    {name, N} = erlang:fun_info(F, name),
    {arity, A} = erlang:fun_info(F, arity),
    [{M, N, A}];
funs(T) when is_tuple(T) -> funs(tuple_to_list(T));
funs([H | T]) -> funs(H) ++ funs(T);
funs(M) when is_map(M) -> funs(maps:to_list(M));
funs(_) -> [].
