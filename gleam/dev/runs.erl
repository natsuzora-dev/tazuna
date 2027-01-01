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
-export([tazuna_new_id/2, tazuna_topic/0, tazuna_own_events/0, tazuna_rule/1,
         tazuna_deadline/3, tazuna_history/2, tazuna_heard/2,
         tazuna_on_command/4, tazuna_on_query/3, tazuna_on_message/3,
         tazuna_on_timer/4, tazuna_send/3, tazuna_service/8,
         tazuna_external/4, tazuna_receives/1, tazuna_sends/2, tazuna_spec/2,
         tazuna_model/3, tazuna_limit/2, named/2]).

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

%% A part of a spec is what it was made of. A topic is its name.
tazuna_topic() -> topic.
tazuna_own_events() -> own_events.
tazuna_rule(Holds) -> {rule, Holds}.
tazuna_deadline(After, By, Done) -> {deadline, After, By, Done}.
tazuna_history({past, Sent, _}, Topic) -> bag_from_list(maps:get(Topic, Sent)).
tazuna_heard({own_past, {past, _, Heard}, _}, Topic) ->
    bag_from_list(maps:get(Topic, Heard)).
tazuna_on_command(Allows, Requires, Events, Ensures) ->
    {command, Allows, Requires, Events, Ensures}.
tazuna_on_query(Allows, Requires, Result) -> {query, Allows, Requires, Result}.
tazuna_on_message(From, LateBy, Events) -> {message, From, LateBy, Events}.
tazuna_on_timer(Rows, Due, LateBy, Events) -> {timer, Rows, Due, LateBy, Events}.
tazuna_send(To, Messages, Promises) -> {send, To, Messages, Promises}.
tazuna_service(Name, Start, Apply, Inputs, Outputs, Always, Deadlines, Own) ->
    {service, Name, Start, Apply, Inputs, Outputs, Always, Deadlines, Own}.
tazuna_external(Name, Inputs, Outputs, Deadlines) ->
    {external, Name, Inputs, Outputs, Deadlines}.
tazuna_receives(From) -> From.
tazuna_sends(To, Promises) -> {sends, To, Promises}.
tazuna_spec(Services, Externals) -> {spec, Services, Externals}.
tazuna_model(AtMost, Except, Values) -> {model, AtMost, Except, Values}.
tazuna_limit(Of, AtMost) -> {limit, Of, AtMost}.

%% What the function of this name gives, as dev/meaning.gleam has it called.
named(Name, topic) -> Name;
named(Name, {named, _, Part}) -> {named, Name, Part};
named(Name, Part) -> {named, Name, Part}.

%% Each public function of these modules, by name, and what it gives. Of a
%% module with a spec, each part of it.
main(Modules) ->
    lists:foreach(fun module/1, Modules),
    nil.

module(Name) ->
    Module = binary_to_atom(binary:replace(Name, <<"/">>, <<"@">>, [global])),
    {module, _} = code:ensure_loaded(Module),
    Functions = lists:sort([{atom_to_list(F), A}
                            || {F, A} <- Module:module_info(exports),
                               F =/= module_info]),
    case lists:member({"spec", 0}, Functions) of
        false ->
            [function(Name, Module, list_to_atom(F), A) || {F, A} <- Functions];
        true ->
            Given = [Module:(list_to_atom(F))() || {F, 0} <- Functions],
            Lines = parts(Module, Given),
            [say([Name, ".", Line]) || Line <- lists:usort(Lines)]
    end.

function(Name, Module, F, 0) ->
    say([Name, ".", atom_to_list(F), ": ", text(Module:F())]);
function(Name, Module, F, 1) ->
    [say([Name, ".", atom_to_list(F), " at ", integer_to_list(Now), ": ",
          text(Module:F({step, Now, 3}))])
     || Now <- [-86400001, 0, 1700000000123]].

%% What is given to the functions of a spec: each with the text that names it.
tried(Module, Given) ->
    Of = fun(F) -> [{text(V), V} || V <- Module:F({step, 0, 3})] end,
    Topics = lists:sort([T || T <- Given, is_binary(T)]),
    Messages = Of(tried_message),
    Events = Of(tried_event),
    Timed = fun(Values) ->
        [{timed, V, I * 1000}
         || {I, {_, V}} <- lists:zip(lists:seq(1, length(Values)), Values)]
    end,
    Sent = fun(On) ->
        maps:from_list([{T, case lists:member(T, On) of
                                true -> Timed(Messages);
                                false -> []
                            end} || T <- Topics])
    end,
    Pasts = [{<<"nothing">>, Sent([])}, {<<"all">>, Sent(Topics)}
             | [{T, Sent([T])} || T <- Topics]],
    Nothing = Sent([]),
    Own = fun(What, {Text, Shared, Heard, Es}) ->
        {[What, Text],
         {own_past, {past, Shared, Heard}, bag_from_list(Timed(Es))}}
    end,
    Data = Of(tried_data),
    #{data => Data, event => Events, message => Messages,
      instant => [{text(I), I} || I <- [0, 2000]],
      step => [{text(S), S} || S <- [{step, 0, 3}, {step, 2000, 3}]],
      what => Of(tried_what),
      ask => [{text(A), A} || {_, Who} <- Of(tried_who),
                              {_, What} <- Of(tried_what),
                              A <- [{ask, Who, What}]],
      change => [{text(C), C} || {_, Before} <- Data, {_, After} <- Data,
                                 C <- [{change, Before, After}]],
      past => [{T, {past, Sends, Nothing}} || {T, Sends} <- Pasts],
      own_past =>
          [Own("sent ", {T, P, Nothing, []}) || {T, P} <- Pasts] ++
          [Own("heard ", {T, Nothing, P, []}) || {T, P} <- Pasts] ++
          [Own("event ", {T, Nothing, Nothing, [E]}) || {T, _} = E <- Events] ++
          [Own("", {"all", Sent(Topics), Sent(Topics), Events})]}.

%% A line for each way to give the function what it takes.
ran(Name, F, Takes) ->
    [[Name, "(", lists:join(", ", [T || {T, _} <- Args]), "): ",
      text(apply(F, [V || {_, V} <- Args]))] || Args <- ways(Takes)].

ways([]) -> [[]];
ways([Ones | Rest]) -> [[One | Args] || One <- Ones, Args <- ways(Rest)].

parts(Module, Given) ->
    Tried = tried(Module, Given),
    [Spec] = [S || {spec, _, _} = S <- Given],
    Models = [M || {named, _, {model, _, _, _}} = M <- Given],
    Lines = [[party(P, Tried) || P <- element(2, Spec) ++ element(3, Spec)],
             [model(M, maps:get(data, Tried)) || M <- Models]],
    [iolist_to_binary(L) || L <- lists:append(lists:flatmap(fun lists:append/1, Lines))].

is(Name, Value) -> [[Name, ": ", text(Value)]].

party({service, Name, Start, Apply, Inputs, Outputs, Always, Deadlines, Own},
      #{data := Data, event := Event, own_past := OwnPast} = Tried) ->
    [is([Name, ".start"], Start),
     ran([Name, ".apply"], Apply, [Data, Event])] ++
    lists:append([input([Name, ".", N], I, Tried) || {named, N, I} <- Inputs]) ++
    lists:append([output([Name, ".", To], O, Tried)
                  || {send, To, _, _} = O <- Outputs]) ++
    rules([Name, ".always"], Always, [Data, OwnPast]) ++
    deadlines([Name, ".deadlines"], Deadlines, past, Tried) ++
    deadlines([Name, ".own_deadlines"], Own, own_past, Tried);
party({external, Name, Inputs, Outputs, Deadlines}, Tried) ->
    [is([Name, ".receives"], Inputs)] ++
    lists:append([output([Name, ".", To], O, Tried)
                  || {sends, To, _} = O <- Outputs]) ++
    deadlines([Name, ".deadlines"], Deadlines, past, Tried).

rules(Name, Rules, Takes) ->
    [ran([Name, ".", N], Holds, Takes) || {named, N, {rule, Holds}} <- Rules].

input(Name, {command, Allows, Requires, Events, Ensures},
      #{data := Data, ask := Ask, what := What, step := Step, change := Change}) ->
    [ran([Name, ".allows"], Allows, [Ask]),
     ran([Name, ".events"], Events, [Data, Ask, Step])] ++
    rules([Name, ".requires"], Requires, [What]) ++
    rules([Name, ".ensures"], Ensures, [Change, Ask, Step]);
input(Name, {query, Allows, Requires, Result},
      #{data := Data, ask := Ask, what := What, instant := Instant}) ->
    [ran([Name, ".allows"], Allows, [Ask]),
     ran([Name, ".result"], Result, [Data, Ask, Instant])] ++
    rules([Name, ".requires"], Requires, [What]);
input(Name, {message, From, LateBy, Events},
      #{data := Data, message := Message, step := Step}) ->
    [is([Name, ".from"], From), is([Name, ".late_by"], LateBy),
     ran([Name, ".events"], Events, [Data, Message, Step])];
input(Name, {timer, Rows, Due, LateBy, Events}, #{data := Data, step := Step}) ->
    All = [{K, V} || {_, D} <- Data, {'$table', M} <- [Rows(D)],
                     {K, V} <- maps:to_list(M)],
    [ran([Name, ".rows"], Rows, [Data]),
     ran([Name, ".due"], Due, [[{text(V), V} || {_, V} <- All]]),
     is([Name, ".late_by"], LateBy),
     ran([Name, ".events"], Events,
         [Data, [{text(R), R} || {K, V} <- All, R <- [{row, K, V}]], Step])].

output(Name, {send, To, Messages, Promises}, #{event := Event} = Tried) ->
    [ran([Name, ".messages"], Messages, [Event])
     | output(Name, {sends, To, Promises}, Tried)];
output(Name, {sends, _, Promises},
       #{message := Message, instant := Instant, past := Past}) ->
    rules([Name, ".promises"], Promises, [Message, Instant, Past]).

deadlines(Name, Deadlines, Past, #{instant := Instant} = Tried) ->
    lists:append(
      [begin
           Told = maps:get(case After of own_events -> event; _ -> message end,
                           Tried),
           [is([Name, ".", N, ".after"], After),
            ran([Name, ".", N, ".by"], By, [Told, Instant]),
            ran([Name, ".", N, ".done"], Done, [Told, maps:get(Past, Tried)])]
       end || {named, N, {deadline, After, By, Done}} <- Deadlines]).

model({named, Name, {model, AtMost, Except, Values}}, Data) ->
    [is([Name, ".at_most"], AtMost)] ++
    [ran([Name, ".limits"], fun(D) -> {Of(D), N} end, [Data])
     || {limit, Of, N} <- Except] ++
    [is([Name, ".", atom_to_list(Kind)], lists:append([L || {K, L} <- Values, K =:= Kind]))
     || Kind <- [ints, strings, dates]] ++
    [is([Name, ".outside_ids"], lists:sum([N || {outside_ids, N} <- Values]))].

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
