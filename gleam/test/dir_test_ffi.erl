-module(dir_test_ffi).
-export([calls/1, compiled/1]).

%% The functions of other modules that a compiled module calls, which its table of imports holds, or names as a value
%% (fun simplifile:delete/1), which only its code holds.
calls(Beam) ->
    {ok, {_, [{imports, Called}, {abstract_code, {_, Code}}]}} = beam_lib:chunks(Beam, [imports, abstract_code]),
    [{atom_to_binary(M), atom_to_binary(F)} || {M, F} <- lists:usort([{M, F} || {M, F, _} <- Called] ++ named(Code))].

named({'fun', _, {function, {atom, _, M}, {atom, _, F}, _}}) -> [{M, F}];
named(Code) when is_tuple(Code) -> named(tuple_to_list(Code));
named([Head | Tail]) -> named(Head) ++ named(Tail);
named(_) -> [].

compiled(Source) ->
    {ok, Tokens, _} = erl_scan:string(unicode:characters_to_list(Source)),
    {ok, _, Beam} = compile:forms(forms(Tokens, []), [debug_info]),
    Beam.

forms([], []) -> [];
forms([{dot, _} = Dot | Rest], Form) ->
    {ok, Parsed} = erl_parse:parse_form(lists:reverse([Dot | Form])),
    [Parsed | forms(Rest, [])];
forms([Token | Rest], Form) -> forms(Rest, [Token | Form]).
