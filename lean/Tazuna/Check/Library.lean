import Tazuna.Check.Elab

/-! The functions whose meaning is `Core`'s, or a part of a spec, and not what their Gleam text says. All
others that a spec uses are read as they are written, and one that cannot be is refused where it is used. -/

namespace Tazuna.Check

open Core

/-- What a function is called with, or gives. -/
private inductive Io where
  | value (t : Ty)
  | fn (takes : List Ty) (gives : Ty)

private def ioOf (at_ : Option Place) : MTy → B Io
  | .fn takes gives => return .fn (← every (B.ty at_) takes) (← B.ty at_ gives)
  | t => return .value (← B.ty at_ t)

/-! ## In `Core` -/

private abbrev InCore := List Io → Io → Option SomeBi

private def keyed (k : Ty) (f : k.simple = true → SomeBi) : Option SomeBi := if h : k.simple = true then some (f h) else none

private def inCore : List (String × String × InCore) :=
  let one {i o} (b : Bi i [] o) : InCore := fun _ _ => some ⟨b⟩
  let bag (f : Ty → Io → SomeBi) : InCore := fun
    | .value (.bag a) :: _, o => some (f a o)
    | _, _ => none
  let list (f : Ty → SomeBi) : InCore := fun
    | .value (.list a) :: _, _ => some (f a)
    | _, _ => none
  let table (f : (k v : Ty) → k.simple = true → SomeBi) : InCore := fun
    | .value (.table k v) :: _, _ => keyed k (f k v)
    | _, _ => none
  [("tazuna/string", "length", one .strLength),
   ("tazuna/instant", "add", one .instantAdd), ("tazuna/instant", "diff", one .instantDiff),
   ("tazuna/instant", "is_before", one .instantIsBefore), ("tazuna/instant", "is_after", one .instantIsAfter),
   ("tazuna/duration", "milliseconds", one .durationMilliseconds), ("tazuna/duration", "seconds", one .durationSeconds),
   ("tazuna/duration", "minutes", one .durationMinutes), ("tazuna/duration", "hours", one .durationHours),
   ("tazuna/duration", "days", one .durationDays), ("tazuna/duration", "add", one .durationAdd),
   ("tazuna/date", "from_epoch_day", one .dateFromEpochDay), ("tazuna/date", "add_days", one .dateAddDays),
   ("tazuna/date", "days_between", one .dateDaysBetween),
   ("gleam/list", "length", list fun a => ⟨.listLength a⟩), ("gleam/list", "contains", list fun a => ⟨.listContains a⟩),
   ("gleam/list", "any", list fun a => ⟨.listAny a⟩), ("gleam/list", "all", list fun a => ⟨.listAll a⟩),
   ("gleam/list", "map", fun | .value (.list a) :: _, .value (.list b) => some ⟨.listMap a b⟩ | _, _ => none),
   ("tazuna/table", "new", fun | _, .value (.table k v) => keyed k fun h => ⟨.tableNew k v h⟩ | _, _ => none),
   ("tazuna/table", "from_list", fun
     | _, .value (.table k v) => keyed k fun h => ⟨.tableFromList k v h⟩
     | _, _ => none),
   ("tazuna/table", "insert", table fun k v h => ⟨.tableInsert k v h⟩), ("tazuna/table", "delete", table fun k v h => ⟨.tableDelete k v h⟩),
   ("tazuna/table", "get", table fun k v h => ⟨.tableGet k v h⟩), ("tazuna/table", "merge", table fun k v h => ⟨.tableMerge k v h⟩),
   ("tazuna/table", "size", table fun k v h => ⟨.tableSize k v h⟩), ("tazuna/table", "keys", table fun k v h => ⟨.tableKeys k v h⟩),
   ("tazuna/table", "values", table fun k v h => ⟨.tableValues k v h⟩),
   ("tazuna/table", "filter", table fun k v h => ⟨.tableFilter k v h⟩),
   ("tazuna/table", "map_values", fun
     | .value (.table k v) :: _, .value (.table _ w) => keyed k fun h => ⟨.tableMapValues k v w h⟩
     | _, _ => none),
   ("tazuna/table", "count", table fun k v h => ⟨.tableCount k v h⟩), ("tazuna/table", "any", table fun k v h => ⟨.tableAny k v h⟩),
   ("tazuna/table", "all", table fun k v h => ⟨.tableAll k v h⟩),
   ("tazuna/bag", "from_list", list fun a => ⟨.bagFromList a⟩), ("tazuna/bag", "insert", bag fun a _ => ⟨.bagInsert a⟩),
   ("tazuna/bag", "size", bag fun a _ => ⟨.bagSize a⟩), ("tazuna/bag", "contains", bag fun a _ => ⟨.bagContains a⟩),
   ("tazuna/bag", "filter", bag fun a _ => ⟨.bagFilter a⟩),
   ("tazuna/bag", "map", fun | .value (.bag a) :: _, .value (.bag b) => some ⟨.bagMap a b⟩ | _, _ => none),
   ("tazuna/bag", "count", bag fun a _ => ⟨.bagCount a⟩), ("tazuna/bag", "sum", bag fun a _ => ⟨.bagSum a⟩),
   ("tazuna/bag", "any", bag fun a _ => ⟨.bagAny a⟩), ("tazuna/bag", "all", bag fun a _ => ⟨.bagAll a⟩),
   ("tazuna/bag", "min_by", bag fun a _ => ⟨.bagMinBy a⟩), ("tazuna/bag", "max_by", bag fun a _ => ⟨.bagMaxBy a⟩)]

/-- A function of these types that is walked over with its arguments when it is called. -/
private def function (f : List MTy → MTy → Option Place → List Any → B Any) : Builtin := fun takes gives at_ =>
  return .ofFn at_ takes gives (f takes gives at_)

private def ofCore (b : InCore) : Builtin := function fun takes gives at_ args => do
  let some b := b (← every (ioOf at_) takes) (← ioOf at_ gives) | B.bug at_ "a function of the library is used at a type it has not"
  let mut values := []
  let mut fs := []
  for (t, x) in takes.zip args do
    match t with
    | .fn ts _ =>
      let f ← x.toBody at_ ts
      fs := (f.params.map (·.1), f.body) :: fs
    | _ => values := (← x.toCode at_) :: values
  return .code (.bi b values.reverse fs.reverse)

/-! ## Over what is in `Core` -/

private def itemOf (at_ : Option Place) (t : MTy) : B Ty := do
  match ← B.ty at_ t with
  | .list a => return a
  | _ => B.bug at_ "a list is wanted"

/-- A function that is given a list and a function of its items. That gives `b`, and the whole gives `gives`. -/
private def withItems (f : Option Place → (a b gives : Ty) → Rough → Nat → Rough → B Rough) : Builtin :=
  function fun takes gives at_ args => do
    match takes, args with
    | [l, .fn ts b], [x, g] =>
      let x ← x.toCode at_
      let g ← g.toBody at_ ts
      return .code (← f at_ (← itemOf at_ l) (← B.ty at_ b) (← B.ty at_ gives) x (g.params.head?.elim 0 (·.1)) g.body)
    | _, _ => B.bug at_ "a list and a function are wanted"

/-- What a `Result` or an `Option` holds, as a list of one item or none. -/
private def held (at_ : Option Place) (t : Ty) (x : Rough) : B Rough := do
  match t with
  | .data name cs@(.cons _ (.cons _ b .nil) (.cons _ fs .nil)) =>
    let y ← B.fresh
    return .case name cs x [([y], .listCons b (.var y) (.listNil b)), (List.range' (← B.freshes fs.tys.length) fs.tys.length, .listNil b)]
  | _ => B.bug at_ "a list of results is wanted"

private def joined : Builtin := function fun _ gives at_ args => do
  let xs : List Data ← every (·.toData at_) args
  match xs with
  | [.parts xs, .parts ys] => return .data (.parts (xs ++ ys))
  | _ =>
    let a ← itemOf at_ gives
    match ← every (·.toCode at_) args with
    | [x, y] => return .code (.append at_ a x y)
    | _ => B.bug at_ "two lists are wanted"

private def overCore : List (String × String × Builtin) :=
  let item (f : Option Place → (a gives : Ty) → Rough → B Rough) : Builtin := function fun takes gives at_ args => do
    match takes, args with
    | [l], [x] => return .code (← f at_ (← itemOf at_ l) (← B.ty at_ gives) (← x.toCode at_))
    | _, _ => B.bug at_ "a list is wanted"
  let flat (f : Option Place → Ty → Rough → B Rough) : Builtin := item fun at_ a gives x => do
    let .list b := gives | B.bug at_ "a list is given"
    let n ← B.fresh
    return .flat at_ a b x n (← f at_ a (.var n))
  let flatWith (f : Option Place → Ty → Rough → B Rough) : Builtin := withItems fun at_ a c gives x n g => do
    let .list b := gives | B.bug at_ "a list is given"
    return .flat at_ a b x n (← f at_ c g)
  [("gleam/int", "sum", item fun _ a _ x => do let n ← B.fresh; return .bi ⟨.listSum a⟩ [x] [([n], .var n)]),
   ("gleam/list", "count", withItems fun _ a _ _ x n p => return .bi ⟨.listSum a⟩ [x] [([n], .ite p (.int 1) (.int 0))]),
   ("gleam/list", "filter", withItems fun at_ a _ _ x n p => return .filter at_ a x n p),
   ("gleam/list", "append", joined),
   ("gleam/list", "reverse", item fun at_ a _ x => return .reverse at_ a x),
   ("gleam/list", "flatten", flat fun _ _ x => return x),
   ("gleam/list", "flat_map", flatWith fun _ _ x => return x),
   ("gleam/list", "filter_map", flatWith held),
   ("gleam/result", "values", flat held), ("gleam/option", "values", flat held)]

/-! ## Parts of a spec -/

private def namelessText (what example_ : String) : String := s!"{what} is written in place here, so it has no name. Write a \
  function that returns it, such as `{example_}`, and call that function here: the function's name is what a finding and a \
  verdict call it."

private def partsText : String := "The parts of a spec are listed one by one where they belong, so that all of them can be \
  read there. Write this list out: no `case`, no `list.map` and no fold makes one."

/-- A list of parts. -/
private def partsOf (at_ : Option Place) (x : Any) : B (List Data) := do
  match ← x.toData at_ with
  | .parts xs => return xs.filter fun | .lost => false | _ => true
  | _ => B.say .structureValue at_ partsText

private def rulesOf (at_ : Option Place) (x : Any) : B (List NamedRule) := do
  B.parts (fun
    | .named _ (some n) (.rule b) => return (n, b)
    | .named a none (.rule _) =>
      B.say .notFunctionBody a (namelessText "A rule" "fn no_total_below_zero() { tazuna.rule(fn(..) { .. }) }")
    | _ => B.say .structureValue at_ Any.partText) (← partsOf at_ x)

private def duesOf (at_ : Option Place) (x : Any) : B (List (Name × Option Place × Due)) := do
  B.parts (fun
    | .named a (some n) (.deadline d) => return (n, a, d)
    | .named a none (.deadline _) =>
      B.say .notFunctionBody a (namelessText "A deadline" "fn each_order_is_answered() { tazuna.deadline(..) }")
    | _ => B.say .structureValue at_ Any.partText) (← partsOf at_ x)

private def topicOf (at_ : Option Place) (x : Any) : B Name := do
  match ← x.toData at_ with
  | .topic (some n) _ => return n
  | .topic none a =>
    B.say .notFunctionBody a s!"{namelessText "A topic" "pub fn orders() -> tazuna.Topic(Order) { tazuna.topic() }"} The \
      function takes nothing."
  | .ownEvents => B.say .structureValue at_ "`own_events` stands where a topic is wanted. Only the `after` of an own deadline \
      takes it: nobody else hears a service's events. Send a message for those that others need."
  | _ => B.say .structureValue at_ Any.partText

private def written_ (at_ : Option Place) (what : String) (t : MTy) : B Unit := do
  if !t.open_.isEmpty then B.say .annotationNeeded at_ s!"Nothing says what type {what} has. Write the type of the parameter \
    in one of the functions that are given it."

private def sent (messages : Bool) : Builtin := function fun takes _ at_ args => do
  let topic := args.head?.elim (B.bug at_ "a topic is wanted") (topicOf at_)
  match messages, takes, args with
  | true, [_, .fn ts _, _], [_, m, ps] =>
    return .data (.sent { at_, topic := ← topic, messages := some (← m.toBody at_ ts), promises := ← rulesOf at_ ps })
  | false, _, [_, ps] => return .data (.sent { at_, topic := ← topic, messages := none, promises := ← rulesOf at_ ps })
  | _, _, _ => B.bug at_ "a topic and its promises are wanted"

/-- What a topic has in a record of one bag for each. -/
private def bagOf (at_ : Option Place) (topic : Name) (past : Rough) : B Rough := do
  let s ← get
  let some k := s.topics.idxOf? topic | B.bug at_ s!"`{topic.text}` is no topic of this spec"
  match s.types.topics.map Ty.past with
  | some (.data name cs) =>
    let count := s.topics.length
    return (Rough.ofRecord name cs count k (← B.freshes count) past)
  | _ => B.bug at_ "the topics are not known"

private def ask (at_ : Option Place) (what : String) : MTy → B Unit
  | .fn [.con _ [caller, payload]] _ => do
    written_ at_ s!"the caller of this {what}" caller
    written_ at_ s!"the payload of this {what}" payload
  | _ => return

private def language : List (String × Builtin) :=
  let empty (x : Option Place → Any) : Builtin := function fun _ _ at_ _ => return x at_
  [("topic", empty fun a => .data (.topic none a)), ("own_events", empty fun _ => .data .ownEvents),
   ("model", function fun _ _ at_ args => do
      match args with
      | [most, except, values] =>
        let except ← B.parts (fun
          | .limit x => return x
          | _ => B.say .structureValue at_ Any.partText) (← partsOf at_ except)
        return .data (.model { at_, atMost := ← constant at_ most, except, values := ← constant at_ values })
      | _ => B.bug at_ "a model is wanted"),
   ("limit", function fun takes _ at_ args => do
      match takes, args with
      | [.fn [data] _, _], [collection, most] =>
        return .data (.limit { at_, dataAs := data, collection := ← collection.toBody at_ [data], atMost := ← constant at_ most })
      | _, _ => B.bug at_ "a collection and a limit are wanted"),
   ("new_id", function fun _ _ at_ args => do
      match ← every (·.toCode at_) args with
      | [step, label] =>
        let .data name cs := Ty.step | B.bug at_ "a step is wanted"
        return .code (.newId at_ (Rough.ofRecord name cs 2 1 (← B.freshes 2) step) label)
      | _ => B.bug at_ "a step and a label are wanted"),
   ("rule", function fun takes _ at_ args => do
      match takes, args with
      | [.fn ts _], [f] => return .data (.named at_ none (.rule (← f.toBody at_ ts)))
      | _, _ => B.say .structureValue at_ "A rule is made of something that is no function. Give `rule` a function that says \
          whether it holds."),
   ("deadline", function fun takes _ at_ args => do
      match takes, args with
      | [.con _ [of], .fn bys _, .fn dones _], [after, by_, done] =>
        let after ← match ← after.toData at_ with
          | .ownEvents => written_ at_ "the event of this deadline" of; pure (After.ownEvents of)
          | _ => .topic <$> topicOf at_ after
        return .data (.named at_ none (.deadline { after, due := ← by_.toBody at_ bys, done := ← done.toBody at_ dones }))
      | _, _ => B.bug at_ "a deadline is wanted"),
   ("history", function fun _ _ at_ args => do
      match args with
      | [past, topic] => return .code (← bagOf at_ (← topicOf at_ topic) (← past.toCode at_))
      | _ => B.bug at_ "a past and a topic are wanted"),
   ("heard", function fun takes _ at_ args => do
      match takes, args with
      | t :: _, [own, topic] =>
        let topic ← topicOf at_ topic
        modify fun s => { s with heard := (topic, at_) :: s.heard }
        let (name, cs) ← dataOf at_ t
        bagOf at_ topic (Rough.ofRecord name cs 3 1 (← B.freshes 3) (← own.toCode at_)) >>= (return .code ·)
      | _, _ => B.bug at_ "a past and a topic are wanted"),
   ("on_command", function fun takes gives at_ args => do
      match takes, gives, args with
      | [asks@(.fn as_ _), _, .fn es (.con _ [_, refusal]), _], .con _ [_, event], [allows, needs, events, after] =>
        ask at_ "command" asks
        return .data (.named at_ none (.input (.command (← B.ty at_ event) (← B.ty at_ refusal) (← allows.toBody at_ as_)
          (← rulesOf at_ needs) (← events.toBody at_ es) (← rulesOf at_ after))))
      | _, _, _ => B.bug at_ "a command is wanted"),
   ("on_query", function fun takes _ at_ args => do
      match takes, args with
      | [asks@(.fn as_ _), _, .fn rs answer], [allows, needs, result] =>
        ask at_ "query" asks
        return .data (.named at_ none (.input (.query (← allows.toBody at_ as_) (← rulesOf at_ needs) (← result.toBody at_ rs)
          (← B.ty at_ answer))))
      | _, _ => B.bug at_ "a query is wanted"),
   ("on_message", function fun takes gives at_ args => do
      match takes, gives, args with
      | [_, _, .fn es _], .con _ [_, event], [topic, late, events] =>
        return .data (.named at_ none (.input (.message (← B.ty at_ event) (← topicOf at_ topic) (← constant at_ late)
          (← events.toBody at_ es))))
      | _, _, _ => B.bug at_ "a message's input is wanted"),
   ("on_timer", function fun takes gives at_ args => do
      match takes, gives, args with
      | [.fn rs (.con _ [key, value]), .fn ds _, _, .fn es _], .con _ [_, event], [rows, due, late, events] =>
        return .data (.named at_ none (.input (.timer (← B.ty at_ event) (← B.ty at_ key) (← B.ty at_ value)
          (← rows.toBody at_ rs) (← due.toBody at_ ds) (← constant at_ late) (← events.toBody at_ es))))
      | _, _, _ => B.bug at_ "a timer is wanted"),
   ("send", sent true), ("sends", sent false),
   ("receives", function fun _ _ at_ args => do
      match args with
      | [t] => return .data (.receives (← topicOf at_ t))
      | _ => B.bug at_ "a topic is wanted"),
   ("service", function fun takes _ at_ args => do
      match takes, args with
      | [_, _, .fn [data, event] _, _, _, _, _, _], [name, start, apply, inputs, outputs, always, dues, owns] =>
        let inputs ← B.parts (fun
          | .named a (some n) (.input x) => return (n, a, x)
          | .named a none (.input _) =>
            B.say .notFunctionBody a (namelessText "An input" "fn add_task() { tazuna.on_command(..) }")
          | _ => B.say .structureValue at_ Any.partText) (← partsOf at_ inputs)
        let outputs ← B.parts (fun
          | .sent x => return x
          | _ => B.say .structureValue at_ Any.partText) (← partsOf at_ outputs)
        let always ← rulesOf at_ always
        let deadlines ← duesOf at_ dues
        let ownDeadlines ← B.parts (fun (n, a, d) => do
          if let .ownEvents as := d.after then if as != event then
            B.say .otherEvent a s!"The events of this service are of the type `{event.fullText}`, and this deadline takes them for \
              `{as.fullText}`. Let `by` and `done` take a `{event.fullText}`, or let `after` be a topic with such messages."
          return (n, a, d)) (← duesOf at_ owns)
        -- the functions of this service have all been walked by now, and none of the next one
        -- what a lost input hears is not known
        let heard ← modifyGet fun s => (if s.lost then [] else s.heard, { s with heard := [] })
        return .data (.service { at_, name := ← constant at_ name, data := ← B.ty at_ data, dataAs := data, event := ← B.ty at_ event
                                 start := ← constant at_ start, apply := ← apply.toBody at_ [data, event]
                                 inputs, outputs, always, deadlines, ownDeadlines, heard })
      | _, _ => B.bug at_ "a service is wanted"),
   ("external", function fun _ _ at_ args => do
      match args with
      | [name, inputs, outputs, dues] =>
        let hears ← B.parts (fun
          | .receives t => return t
          | _ => B.say .structureValue at_ Any.partText) (← partsOf at_ inputs)
        let outputs ← B.parts (fun
          | .sent x => return x
          | _ => B.say .structureValue at_ Any.partText) (← partsOf at_ outputs)
        return .data (.external { at_, name := ← constant at_ name, hears, outputs, deadlines := ← duesOf at_ dues })
      | _ => B.bug at_ "an external is wanted"),
   ("spec", function fun _ _ at_ args => do
      match args with
      | [services, externals] =>
        let services ← B.parts (fun
          | .service s => return s
          | _ => B.say .structureValue at_ Any.partText) (← partsOf at_ services)
        let externals ← B.parts (fun
          | .external x => return x
          | _ => B.say .structureValue at_ Any.partText) (← partsOf at_ externals)
        return .data (.spec services externals)
      | _ => B.bug at_ "services and externals are wanted")]
where
  constant (at_ : Option Place) (x : Any) : B Body := return { params := [], body := ← x.toCode at_, at_ }

def builtins : Std.HashMap Name Builtin := .ofList <|
  inCore.map (fun (m, n, b) => (⟨m, n⟩, ofCore b)) ++ overCore.map (fun (m, n, b) => (⟨m, n⟩, b)) ++
    language.map fun (n, b) => (⟨"tazuna", n⟩, b)

/-! ## What cannot be read -/

/-- Why a function of a package has no meaning here, and what does the same. -/
def refusalOf (n : Name) (external : Bool) : Refusal :=
  let instead := match n.module, n.name with
    | "gleam/string", "length" => "It counts what a reader sees as one character. `tazuna/string.length` counts code points, \
        and has a meaning."
    | "gleam/list", "first" | "gleam/list", "last" | "gleam/list", "find" | "gleam/list", "key_find" =>
      "Keep a `Table`, and find a row by its key, or a `Bag`, and pick with `bag.min_by` or `bag.max_by`."
    | "gleam/list", _ => "Ask of all items with `list.any`, `list.all` or `list.count`, add up with `int.sum`, or change each \
        with `list.map`. A `Table` or a `Bag` has more such functions."
    | "gleam/dict", _ => "Use `tazuna/table`."
    | "gleam/set", _ => "Use a `Table` to `Nil`, or a `Bag`."
    | "gleam/int", "to_string" | "gleam/int", "parse" => "A spec has no text of a number. Keep the number itself, and leave \
        how it is written to what shows it."
    | "gleam/int", _ | "gleam/float", _ => "Work out what is needed with `+`, `-`, `*`, `/`, `%` and comparisons of Ints."
    | "gleam/string", _ => "Only `<>`, `==` and `tazuna/string.length` look at a text. Hold what a text says as a custom type."
    | _, _ => "Write what it does as a function of the spec, with what the language has."
  let why := if external then "is written in another language, so nothing here says what it gives"
    else if n == ⟨"gleam/list", "first"⟩ || n == ⟨"gleam/list", "rest"⟩ then
      "takes a list apart, and how many items it has shows only when the spec runs"
    else "goes through its input step by step, or uses something that does, and a proof cannot follow it for every length"
  ⟨.foreignFunction, s!"`{n.text}` {why}. {instead}"⟩

end Tazuna.Check
