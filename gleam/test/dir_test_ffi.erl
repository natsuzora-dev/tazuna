-module(dir_test_ffi).
-export([calls/1]).

%% What the Erlang source at Path can call outside its own module, read off the Core Erlang the compiler makes of it:
%% after macros, with imported and auto-imported functions resolved to their modules, so the spelling of a call does
%% not matter. In Core a module reaches another only by a remote call, or by an external fun, which is a literal or
%% made by erlang:make_fun/3. Guard BIFs and operators are left out: they compute a value and do nothing else. A call
%% whose module or function is not a literal comes back as "M:F", since it can call anything. A call of httpc:request/4
%% comes back with its HTTP options and its options, since an option can make httpc write a file ({stream, Path} writes
%% the body to one).
calls(Path) ->
    case compile:file(unicode:characters_to_list(Path), [to_core, binary, return_errors]) of
        {ok, _, Core} -> {ok, lists:usort(walk(Core, #{}))};
        {error, Errors, _} ->
            {error, unicode:characters_to_binary(io_lib:format("~tp", [Errors]))}
    end.

%% Env maps each variable a let binds to its expression and the Env of that expression, so httpc's options read through
%% the variables that hold them. Any other binding hides the variables it names.
walk(Node, Env) ->
    case cerl:type(Node) of
        'let' ->
            Arg = cerl:let_arg(Node),
            Body = case cerl:let_vars(Node) of
                [V] -> Env#{cerl:var_name(V) => {Arg, Env}};
                Vs -> hide(Vs, Env)
            end,
            walk(Arg, Env) ++ walk(cerl:let_body(Node), Body);
        Type ->
            Inner = hide(bound(Type, Node), Env),
            node_calls(Node, Env) ++ lists:append([walk(T, Inner) || G <- cerl:subtrees(Node), T <- G])
    end.

bound(clause, Node) -> cerl:clause_vars(Node);
bound('fun', Node) -> cerl:fun_vars(Node);
bound('try', Node) -> cerl:try_vars(Node) ++ cerl:try_evars(Node);
bound(_, _) -> [].

hide(Vars, Env) -> maps:without([cerl:var_name(V) || V <- Vars], Env).

node_calls(Node, Env) ->
    case cerl:type(Node) of
        call ->
            M = cerl:call_module(Node),
            F = cerl:call_name(Node),
            case cerl:is_c_atom(M) andalso cerl:is_c_atom(F) of
                true ->
                    case named(cerl:atom_val(M), cerl:atom_val(F), cerl:call_arity(Node)) of
                        [<<"httpc:request/4">> = Name] ->
                            [_, _, HttpOptions, Options] = cerl:call_args(Node),
                            [unicode:characters_to_binary([Name, " ", term(HttpOptions, Env), " ", term(Options, Env)])];
                        Named -> Named
                    end;
                false -> [<<"M:F">>]
            end;
        literal -> lists:append([named(M, F, A) || {M, F, A} <- funs(cerl:concrete(Node))]);
        _ -> []
    end.

%% The term Node makes, as text, with each call in it as a call and "_" for each part that is neither a literal, a list,
%% a tuple, a call nor a variable a let binds to one.
term(Node, Env) ->
    Folded = cerl:fold_literal(Node),
    Terms = fun(Nodes) -> lists:join(",", [term(N, Env) || N <- Nodes]) end,
    case cerl:is_literal(Folded) of
        true -> io_lib:format("~tp", [cerl:concrete(Folded)]);
        false ->
            case cerl:type(Folded) of
                var ->
                    case maps:find(cerl:var_name(Folded), Env) of
                        {ok, {Bound, At}} -> term(Bound, At);
                        error -> "_"
                    end;
                cons ->
                    case cerl:is_c_list(Folded) of
                        true -> ["[", Terms(cerl:list_elements(Folded)), "]"];
                        false -> ["[", term(cerl:cons_hd(Folded), Env), "|", term(cerl:cons_tl(Folded), Env), "]"]
                    end;
                tuple -> ["{", Terms(cerl:tuple_es(Folded)), "}"];
                call ->
                    case cerl:is_c_atom(cerl:call_module(Folded)) andalso cerl:is_c_atom(cerl:call_name(Folded)) of
                        true ->
                            io_lib:format("~tp:~tp(~ts)", [cerl:atom_val(cerl:call_module(Folded)),
                                cerl:atom_val(cerl:call_name(Folded)), Terms(cerl:call_args(Folded))]);
                        false -> "_"
                    end;
                _ -> "_"
            end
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
