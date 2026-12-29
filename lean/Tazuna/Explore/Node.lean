import Tazuna.SortOnce
import Tazuna.Explore.CodeValues
import Tazuna.Explore.Draws
import Tazuna.Ir.Literal
import Tazuna.Semantics.Bounded
import Tazuna.Semantics.InputKind
import Tazuna.Semantics.Deadline
import Tazuna.Trace.Run

namespace Tazuna.Explore

variable {T : Ir.Program}

open Tazuna.Ir Tazuna.Ir.Step

variable {v : ServiceV T}

structure Node (v : ServiceV T) where
  state : State v
  shown : List IdV
  watch : List (List (v.event.den0 T × Int))

def Node.init (v : ServiceV T) : Node v := ⟨State.init v, [], v.deadlines.map fun _ => []⟩

def IdV.le : IdV → IdV → Bool
  | .fresh c i, .fresh c' i' => c < c' || (c == c' && decide (i.1 ≤ i'.1))
  | .fresh .., .named _ => true
  | .named _, .fresh .. => false
  | .named a, .named b => a.1 ≤ b.1

def sortIds (xs : List IdV) : List IdV := sortOnce IdV.le xs

def around (points : List Int) : List Int := sortOnce (· ≤ ·) (points.flatMap fun t => [t - 1, t, t + 1])

/-- Each of the points, and each moved on and back by each of the lengths. -/
def moved (lengths points : List Int) : List Int := points ++ points.flatMap fun p => lengths.flatMap fun d => [p + d, p - d]

def strLe (a b : Str) : Bool := decide (a.1 ≤ b.1)

/-- The most characters of a text made for its length, and of one a run goes on from (`Limits.of`). -/
def longestText : Nat := 10000

/-- Texts of `n` characters, two of them unless there is only one. -/
def textsOf (n : Nat) : List Str :=
  let a (n : Nat) : String := "".pushn 'a' n
  (match n with
    | 0 => [""]
    | n + 1 => [a (n + 1), a n ++ "b"]).filterMap Str.of?

#guard [0, 1, 3].flatMap textsOf |>.map (·.1) |> (· == ["", "a", "b", "aaa", "aab"])

/-- What the inputs of a service take besides what a state holds. Each list is in order and without repeats, so that how a
spec or a model lists the values changes no run. -/
structure InputValues where
  ints : List Int
  strs : List Str
  /-- The lengths for which texts are made (`textsOf`). -/
  lengths : List Nat
  dates : List Int
  durations : List Int
  outsideNames : List Str
  /-- How many outside ids are tried that the code does not name. -/
  otherIds : Nat
  /-- The lengths of time and the days that a time and a date of the state are moved by. -/
  spans : List Int
  days : List Int
  /-- The most items of a collection. -/
  items : Nat
  texts : Thunk (List Str) := .mk fun _ => sortOnce strLe (strs ++ lengths.flatMap textsOf)

/-- The values one source gives, by what they are. -/
structure ValuesByKind where
  ints : List Int := []
  strs : List Str := []
  dates : List Int := []
  durations : List Int := []
  /-- Outside ids, by name. -/
  names : List Str := []
  /-- How many outside ids more. -/
  otherIds : Nat := 0

def ValuesByKind.ofCode (xs : List CodeValue) : ValuesByKind :=
  xs.foldr (init := {}) fun
    | .int n, by_ => { by_ with ints := n :: by_.ints }
    | .text s, by_ => { by_ with strs := s :: by_.strs }
    | .date d, by_ => { by_ with dates := d :: by_.dates }
    | .duration ms, by_ => { by_ with durations := ms :: by_.durations }
    | .id (.named s), by_ => { by_ with names := s :: by_.names }
    | .id (.fresh ..), by_ => by_

def ValuesByKind.ofModel (xs : List (ValuesV Nat)) : ValuesByKind :=
  xs.foldr (init := {}) fun
    | .ints xs, by_ => { by_ with ints := xs ++ by_.ints }
    | .strings xs, by_ => { by_ with strs := xs ++ by_.strs }
    | .dates xs, by_ => { by_ with dates := xs ++ by_.dates }
    | .outsideIds n _, by_ => { by_ with otherIds := n + by_.otherIds }

/-- The values of the code, those the model lists and a few small ones. A rule that a number, a length or a date limits is
told both ways by the numbers around the one written. -/
def InputValues.of (v : ServiceV T) (sc : ScopeV T Nat) : InputValues :=
  let code := ValuesByKind.ofCode v.codeValues
  let listed := ValuesByKind.ofModel sc.values
  let spans := sortOnce (· ≤ ·) code.durations
  let days := if v.usesPrim [.dateAddDays, .dateDaysBetween] then sortOnce (· ≤ ·) code.ints else []
  let counts := if v.usesPrim [.length] then ((around code.ints).filterMap (·.toNat?)).filter (· ≤ longestText) else []
  { ints := sortOnce (· ≤ ·) ([0, 1, 2] ++ around code.ints ++ listed.ints)
    strs := sortOnce strLe (code.strs ++ listed.strs)
    lengths := sortOnce (· ≤ ·) ([0, 1] ++ counts)
    dates := sortOnce (· ≤ ·) ([0, 1] ++ around (moved days code.dates) ++ listed.dates)
    durations := sortOnce (· ≤ ·) ([0, 1, 2] ++ (around spans).filter (0 ≤ ·))
    outsideNames := sortOnce strLe code.names
    otherIds := 2 + listed.otherIds
    spans, days, items := sc.maxItems }

/-- The `k`-th of the `otherIds` names, or one that many on where the code names it. -/
def InputValues.otherName (values : InputValues) (k : Nat) : Str :=
  let rec go : Nat → Nat → Str
    | 0, k => Ir.nameStr k
    | fuel + 1, k => if values.outsideNames.contains (Ir.nameStr k) then go fuel (k + values.otherIds) else Ir.nameStr k
  go values.outsideNames.length k

/-- One of the outside ids: those the state holds, those the code writes and the others. Draws which one and makes only
that, since a model may ask for any number of them. -/
def InputValues.outsideId (values : InputValues) (held : List Str) : Random IdV := do
  let names := sortOnce strLe (held ++ values.outsideNames)
  let k := (← draw) % (names.length + values.otherIds)
  return .named (match names[k]? with
    | some name => name
    | none => values.otherName (k - names.length))

/-- What a state may hold for a run to go on from it. -/
structure Limits where
  written : Written
  number : Nat
  text : Nat

/-- The model's bounds, and 2^53 for a number and `longestText` for a text unless the code or the model writes a larger
one. A service that multiplies a number of its data by itself, or puts a text after itself, would else make states that
grow without end. JavaScript, where many an implementation runs, holds no larger whole number exactly. -/
def Limits.of (written : Written) (values : InputValues) : Limits where
  written := written
  number := (values.ints ++ values.dates ++ values.durations).foldl (max · ·.natAbs) (2 ^ 53)
  text := values.strs.foldl (max · ·.1.length) longestText

def Limits.state (l : Limits) (s : State v) : Bool :=
  l.written.state s && (stateParts tooLarge s).isEmpty
where
  tooLarge : (t : Ty) → t.den0 T → List Unit
    | .int, n | .point _, n | .span, n => if (show Int from n).natAbs ≤ l.number then [] else [()]
    | .str, s => if (show Str from s).1.length ≤ l.text then [] else [()]
    | .bool, _ | .list _, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _ | .bag _, _ | .table .., _ | .id, _
    | .dsl .., _ => []

def inputTypes (v : ServiceV T) : List Ty :=
  v.commands.flatMap (fun c => [v.caller, c.payload]) ++ v.queries.flatMap (fun q => [v.caller, q.payload]) ++
    (shapes v).map (fun sh => responseTy sh.result sh.rejection) ++ v.subscriptions.map (·.event)

def IdV.isNamed : IdV → Bool
  | .named _ => true
  | .fresh .. => false

/-- The instants the state holds, and those at which a timer or a deadline of it is due. -/
def Node.instants (n : Node v) : List Int :=
  let s := n.state
  let timers := s.machines.toSigma.flatMap fun ⟨_, insts⟩ => insts.1.filterMap fun i =>
    (timerOf s.data i).map (·.1)
  let bounds := s.machines.toSigma.flatMap fun ⟨m, insts⟩ => match m.bound with
    | some b => insts.1.filterMap fun i => (timerOf s.data i).map (·.1 + b)
    | none => []
  let dues := (v.deadlines.zip n.watch).flatMap fun (deadline, trs) => trs.map fun (_, t) => t + (deadline.within : Int)
  stateParts instantLeaf s ++ timers ++ bounds ++ dues

def dayMilliseconds : Int := 86400000

/-- What the inputs take at the node. An id that the state holds is one that an out line showed, as an input may name no
other, and a collection it holds may be past what an input holds, by a bound of its own. The waiting requests are read for
ids alone. -/
def Node.values (values : InputValues) (n : Node v) : ValuesAt T :=
  let part (t : Ty) (x : t.den0 T) : List (Part T) := [⟨t, x⟩]
  let parts := (partsIn v.data n.state.data ++ machineParts part n.state.machines).filter fun p =>
    p.1 != .id && Ty.maxItemsOk (some values.items) p.1 p.2 &&
      (readIn idLeaf p.1 p.2).all fun id => IdV.isNamed id || n.shown.contains id
  let held := n.shown.map (⟨.id, ·⟩) ++ parts
  let outside := (stateParts idLeaf n.state).filterMap fun | .named s => some s | .fresh .. => none
  let now := n.state.now
  { held
    ints := .oneOf values.ints.toArray
    strs := .oneOf values.texts.get.toArray
    dates := .oneOf (sortOnce (· ≤ ·) (values.dates ++ around (moved values.days (heldOf held (.point .day))))).toArray
    durations := .oneOf values.durations.toArray
    ids := some (values.outsideId outside)
    times := .mk fun _ => around (moved values.spans (now :: n.instants) ++ [now + dayMilliseconds])
    items := values.items }

/-- Whether a value of the type with this outermost constructor is of the kind that `variant` names (`kindVariant`). -/
def ofVariant (T : TypeTable) (t : Ty) (variant : Option String) (constructor : Option String) : Bool :=
  (if (variantsOf T t).length ≥ 2 then constructor else none) == variant

/-- An input of the kind that a run may take at the node, where inputs take the values `d`. -/
def inputOfKind (n : Node v) (d : ValuesAt T) : InputKind → Gen (Input v)
  | .command name variant =>
    let commands := v.commands
    .among <| (List.finRange commands.length).map fun i =>
      let c := commands.get i
      if c.name != name then none else
        (gen d v.caller).pair (.command i) (gen d c.payload (ofVariant T c.payload variant))
  | .query name variant =>
    let queries := v.queries
    .among <| (List.finRange queries.length).map fun i =>
      let q := queries.get i
      if q.name != name then none else
        (gen d v.caller).pair (.query i) (gen d q.payload (ofVariant T q.payload variant))
  | .response external name variant => .among <| n.state.pending.map fun p =>
    if p.external != external || p.request.name != name then none else
      let t := responseTy p.request.result p.request.rejection
      (gen d t (ofVariant T t variant)).map fun x => .response p.id ⟨t, x⟩
  | .event owner name variant =>
    let subscriptions := v.subscriptions
    .among <| (List.finRange subscriptions.length).map fun i =>
      let sb := subscriptions.get i
      if sb.declaredBy != owner || sb.name != name then none else
        (gen d sb.event (ofVariant T sb.event variant)).map (.event i)
  | .clock => (Gen.oneOf (d.times.get.filter (n.state.now ≤ ·)).toArray).map fun t => .clock (t - n.state.now).toNat
  | .timer name => .oneOf <| List.toArray <| (List.finRange v.machines.length).flatMap fun j =>
    if (v.machines.get j).name != name then [] else
      ((n.state.machines.get j).filter (dueAt n.state.data n.state.now)).map fun i => .timer ⟨j, i.key⟩

/-- The input by a hash, to tell drawn ones apart: two unlike inputs of one hash count as one, which can only lose a run. -/
def Input.hash : Input v → UInt64
  | .command i c x => mix 1 [i.1.toUInt64, valueHash v.caller c, valueHash _ x]
  | .query i c x => mix 2 [i.1.toUInt64, valueHash v.caller c, valueHash _ x]
  | .response n ⟨t, x⟩ => mix 3 [n.toUInt64, valueHash t x]
  | .event i x => mix 4 [i.1.toUInt64, valueHash _ x]
  | .clock n => mix 5 [n.toUInt64]
  | .timer ⟨j, k⟩ => mix 6 [j.1.toUInt64, valueHash _ k]

section
variable (l : Limits)

def watchStep (deadline : DeadlineV T Nat v.data v.event) (m : Moment T v.event) (trs : List (v.event.den0 T × Int)) :
    Bool × List (v.event.den0 T × Int) :=
  let late := trs.any fun (_, t) => decide (m.time > t + (deadline.within : Int))
  let kept := trs.filter fun (ev, t) => !decide (m.time > t + (deadline.within : Int)) && !deadline.meets ev m
  let opened := (m.events.filter fun ev => deadline.opens ev && !deadline.meets ev m).map (·, m.time)
  (late, kept ++ opened)

structure Move (v : ServiceV T) where
  result : Stepped v
  /-- The deadlines the step leaves an event late for, by name. -/
  late : List String
  next : Option (Node v)

def watchNext (n : Node v) (r : Stepped v) : List String × List (List (v.event.den0 T × Int)) :=
  let steps := (v.deadlines.zip n.watch).map fun (deadline, trs) => (deadline.name, watchStep deadline r.moment trs)
  ((steps.filter (·.2.1)).map (·.1), steps.map (·.2.2))

def shownNext (n : Node v) (x : Input v) (r : Stepped v) : List IdV :=
  sortIds ((n.shown ++ (r.shownIds x).filter (!IdV.isNamed ·)).filter (stateParts idLeaf r.state).contains)

def moveOf (n : Node v) (x : Input v) (r : Stepped v) : Move v :=
  let wn := watchNext n r
  ⟨r, wn.1, match r.outcome with
    | .halted (.fault _) => none
    | .halted (.notEnabled _) => some n
    -- Such a step changes no data, machine or request, so only an id it is the first to show is looked for in the state.
    | .halted _ =>
      let known := (r.shownIds x).all fun id => IdV.isNamed id || n.shown.contains id
      some { n with state := r.state, shown := if known then n.shown else shownNext n x r }
    | .accepted => if l.state r.state then some ⟨r.state, shownNext n x r, wn.2⟩ else none⟩

def move [Runnable v] (n : Node v) (x : Input v) : Move v := moveOf l n x (step v n.state x)

end

end Tazuna.Explore
