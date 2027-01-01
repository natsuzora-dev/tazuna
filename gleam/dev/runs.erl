%% What tazuna's functions do, written for the comparison of Gleam's answers
%% with Lean's (dev/meaning.gleam), from what their documents say. A moment, a
%% duration and a date are whole numbers. A bag is a sorted list, so that `==`
%% does not see an order.
-module(runs).

-export([main/1]).
-export([bag_from_list/1, bag_insert/2, bag_size/1, bag_filter/2, bag_map/2,
         bag_count/2, bag_sum/2, bag_any/2, bag_all/2, bag_contains/2,
         bag_min_by/2, bag_max_by/2]).
-export([table_new/0, table_from_list/1, table_insert/3, table_delete/2,
         table_get/2, table_merge/2, table_size/1, table_keys/1,
         table_values/1, table_filter/2, table_map_values/2, table_count/2,
         table_any/2, table_all/2]).
-export([string_length/1, date_from_epoch_day/1, date_add_days/2,
         date_days_between/2]).
-export([duration_milliseconds/1, duration_seconds/1, duration_minutes/1,
         duration_hours/1, duration_days/1, duration_add/2]).
-export([instant_add/2, instant_diff/2, instant_is_before/2,
         instant_is_after/2]).
-export([tazuna_new_id/2]).

bag_from_list(L) -> {'$bag', lists:sort(L)}.
bag_insert({'$bag', L}, X) -> bag_from_list([X | L]).
bag_size({'$bag', L}) -> length(L).
bag_filter({'$bag', L}, F) -> {'$bag', lists:filter(F, L)}.
bag_map({'$bag', L}, F) -> bag_from_list(lists:map(F, L)).
bag_count({'$bag', L}, F) -> length(lists:filter(F, L)).
bag_sum({'$bag', L}, F) -> lists:sum(lists:map(F, L)).
bag_any({'$bag', L}, F) -> lists:any(F, L).
bag_all({'$bag', L}, F) -> lists:all(F, L).
bag_contains({'$bag', L}, X) -> lists:member(X, L).
bag_min_by({'$bag', []}, _) -> {error, empty};
bag_min_by({'$bag', L}, F) -> the_one(L, F, lists:min(lists:map(F, L))).
bag_max_by({'$bag', []}, _) -> {error, empty};
bag_max_by({'$bag', L}, F) -> the_one(L, F, lists:max(lists:map(F, L))).

the_one(L, F, Best) ->
    case [X || X <- L, F(X) =:= Best] of
        [X] -> {ok, X};
        _ -> {error, tie}
    end.

table_new() -> {'$table', #{}}.
table_from_list(L) -> {'$table', maps:from_list(L)}.
table_insert({'$table', M}, K, V) -> {'$table', M#{K => V}}.
table_delete({'$table', M}, K) -> {'$table', maps:remove(K, M)}.
table_get({'$table', M}, K) ->
    case M of
        #{K := V} -> {ok, V};
        _ -> {error, nil}
    end.
table_merge({'$table', M}, {'$table', N}) -> {'$table', maps:merge(M, N)}.
table_size({'$table', M}) -> maps:size(M).
table_keys({'$table', M}) -> bag_from_list(maps:keys(M)).
table_values({'$table', M}) -> bag_from_list(maps:values(M)).
table_filter({'$table', M}, F) -> {'$table', maps:filter(F, M)}.
table_map_values({'$table', M}, F) -> {'$table', maps:map(F, M)}.
table_count(T, F) -> table_size(table_filter(T, F)).
table_any(T, F) -> table_count(T, F) > 0.
table_all(T, F) -> table_count(T, F) =:= table_size(T).

string_length(S) -> length(unicode:characters_to_list(S)).

date_from_epoch_day(N) -> N.
date_add_days(D, N) -> D + N.
date_days_between(From, To) -> To - From.

duration_milliseconds(N) -> N.
duration_seconds(N) -> N * 1000.
duration_minutes(N) -> N * 60000.
duration_hours(N) -> N * 3600000.
duration_days(N) -> N * 86400000.
duration_add(A, B) -> A + B.

instant_add(I, D) -> I + D.
instant_diff(From, To) -> To - From.
instant_is_before(A, B) -> A < B.
instant_is_after(A, B) -> A > B.

tazuna_new_id({step, _, Fresh}, Label) -> {'$id', Fresh, Label}.

%% Each public function of these modules, by name, and what it gives.
main(Modules) ->
    lists:foreach(fun module/1, Modules),
    nil.

module(Name) ->
    Module = binary_to_atom(binary:replace(Name, <<"/">>, <<"@">>, [global])),
    {module, _} = code:ensure_loaded(Module),
    Functions = lists:sort([{atom_to_list(F), A}
                            || {F, A} <- Module:module_info(exports),
                               F =/= module_info]),
    [function(Name, Module, list_to_atom(F), A) || {F, A} <- Functions].

function(Name, Module, F, 0) ->
    say([Name, ".", atom_to_list(F), ": ", text(Module:F())]);
function(Name, Module, F, 1) ->
    [say([Name, ".", atom_to_list(F), " at ", integer_to_list(Now), ": ",
          text(Module:F({step, Now, 3}))])
     || Now <- [-86400001, 0, 1700000000123]].

say(Line) -> io:put_chars([Line, "\n"]).

text(N) when is_integer(N) -> integer_to_binary(N);
text(A) when is_atom(A) -> atom_to_binary(A);
text(S) when is_binary(S) ->
    Points = unicode:characters_to_list(S),
    iolist_to_binary(["\"", lists:map(fun point/1, Points), "\""]);
text(L) when is_list(L) -> among("[", lists:map(fun text/1, L), "]");
text({'$bag', L}) -> among("bag(", sorted(lists:map(fun text/1, L)), ")");
text({'$table', M}) ->
    Rows = [<<(text(K))/binary, ": ", (text(V))/binary>>
            || {K, V} <- maps:to_list(M)],
    among("table(", sorted(Rows), ")");
text({'$id', Fresh, Label}) ->
    among("id(", [text(Fresh), text(Label)], ")");
text(T) when is_tuple(T) ->
    among("{", lists:map(fun text/1, tuple_to_list(T)), "}").

sorted(Texts) -> lists:sort(Texts).

among(Open, Texts, Close) ->
    iolist_to_binary([Open, lists:join(", ", Texts), Close]).

point(C) when C >= 32, C < 127, C =/= $", C =/= $\\ -> C;
point(C) -> ["\\u{", string:lowercase(integer_to_list(C, 16)), "}"].
