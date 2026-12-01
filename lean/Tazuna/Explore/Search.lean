import Tazuna.Explore.Key
import Tazuna.Ir.Literal
import Tazuna.Explore.CommuteCheck
import Tazuna.Semantics.InputKind
import Tazuna.Semantics.Response

/-! `explore`: breadth-first search over the states a service reaches from its initial state on the inputs a model's
scope generates (`Tazuna.Explore.Inputs`), as TLC searches a TLA+ spec (Specifying Systems, sec 14.3.1). Each state
reached is kept once per key (`Tazuna.Explore.Key`), the first time, so at its least depth. Every transition from a
state of a complete level is checked: the classes of out line its step shows, the fault it ends in, and each response
it breaks. A faulted step ends its run, as search's runs end at their first fault. The search stops at the scope's
depth or once its state cap is reached, never by wall time, so what it covers is a function of the spec and the
model. -/

namespace Tazuna.Explore

open Tazuna.Ir Tazuna.Ir.Step

variable {v : ServiceV}

/-- A state explore keeps, with what a run that reached it may still use and what its responses wait for. -/
structure Node (v : ServiceV) where
  state : State v
  /-- The ids the service made that an out line showed and the state still holds, sorted and distinct: the only ones
  an input may carry (`Assumption.validInputs`). -/
  shown : List IdV
  /-- Per response, in the service's order, each trigger that waits for its answer with the time of the step that
  applied it. -/
  watch : List (List (v.event.den0 × Int))

/-- The initial node: the initial state, no id shown, no trigger waiting. -/
def Node.init (v : ServiceV) : Node v := ⟨State.init v, [], v.responses.map fun _ => []⟩

/-- The order on ids explore keeps its lists in: the service's own before outside ones, each by its parts. -/
def IdV.le : IdV → IdV → Bool
  | .fresh c i, .fresh c' i' => c < c' || (c == c' && i ≤ i')
  | .fresh .., .named _ => true
  | .named _, .fresh .. => false
  | .named a, .named b => a.1 ≤ b.1

/-- Sorted and distinct. -/
def sortIds (xs : List IdV) : List IdV := (xs.mergeSort IdV.le).eraseDups

/-- What explore's inputs range over: the model's scope for the service, and the outside ids the spec names
(`Defs.namedIds`), sorted and distinct. -/
structure Tries where
  scope : ScopeV
  named : List Str
  /-- The lengths of time the spec writes as a duration of a literal amount, in milliseconds (`Defs.spans`). -/
  spans : List Int

/-- The scope's value set for the input kind `kind` named `name`; none where it gives none, which tries no Int, String,
Date or id from outside the spec does not name. -/
def valuesOf (sc : ScopeV) (kind : DeclKind) (name : String) : Option ValuesV :=
  sc.values.find? fun vs => vs.input.kind == kind && vs.input.name == name

/-- Whether an id is from outside. -/
def IdV.isNamed : IdV → Bool
  | .named _ => true
  | .fresh .. => false

/-- The names of the first `count` outside ids the spec does not name: the names `Ir.nameStr` gives from 0 on,
skipping the names in `named`. The same for every state, so they are ids no input carried before only where the state
holds none of them. -/
def anonNames (named : List Str) (count : Nat) : List Str :=
  let rec go : Nat → Nat → Nat → List Str
    | 0, _, _ | _, 0, _ => []
    | fuel + 1, n + 1, k =>
      if named.contains (Ir.nameStr k) then go fuel (n + 1) (k + 1) else Ir.nameStr k :: go fuel n (k + 1)
  go (count + named.length) count 0

/-- The ids an input of a kind trying `count` anonymous outside ids may carry from a node: the shown ones, then the
outside ones its state holds, the ones the spec names and the kind's anonymous ones, sorted and distinct. -/
def Node.ids (sc : Tries) (n : Node v) (count : Nat) : List IdV :=
  n.shown ++ sortIds ((stateIds n.state).filter IdV.isNamed ++ (sc.named ++ anonNames sc.named count).map .named)

/-- The instants the node holds: in its state's data, each timer's deadline and that plus its machine's firing bound,
the latest time a clock line may come to while it waits, and the end of `within` for each trigger a response waits on.
-/
def Node.held (n : Node v) : List Int :=
  let s := n.state
  let timers := s.machines.toSigma.flatMap fun ⟨_, insts⟩ => insts.filterMap fun i =>
    (timerOf s.records i).map (·.1)
  let bounds := s.machines.toSigma.flatMap fun ⟨m, insts⟩ => match m.bound with
    | some b => insts.filterMap fun i => (timerOf s.records i).map (·.1 + b)
    | none => []
  let dues := (v.responses.zip n.watch).flatMap fun (resp, trs) => trs.map fun (_, t) => t + (resp.withinNat : Int)
  stateInstants s ++ timers ++ bounds ++ dues

/-- Each instant, and that instant plus and minus each of `spans`. -/
def spread (spans refs : List Int) : List Int := refs ++ refs.flatMap fun r => spans.flatMap fun d => [r + d, r - d]

/-- Each point with the millisecond before and the millisecond after, ascending and each once. -/
def around (points : List Int) : List Int := ((points.flatMap fun t => [t - 1, t, t + 1]).mergeSort (· ≤ ·)).eraseDups

theorem mem_around {points : List Int} {t d : Int} (ht : t ∈ points) (hd : d = t - 1 ∨ d = t ∨ d = t + 1) :
    d ∈ around points := by
  unfold around
  rw [List.mem_eraseDups, List.mem_mergeSort, List.mem_flatMap]
  refine ⟨t, ht, ?_⟩
  rcases hd with rfl | rfl | rfl <;> simp

/-- The greatest point below `x`, where there is one. -/
theorem below_max (x : Int) : (points : List Int) →
    (∀ p ∈ points, ¬ p < x) ∨ ∃ m ∈ points, m < x ∧ ∀ p ∈ points, p < x → p ≤ m
  | [] => .inl (by simp)
  | q :: ps => by
    rcases below_max x ps with h | ⟨m, hm, hmx, hle⟩
    · by_cases hq : q < x
      · exact .inr ⟨q, List.mem_cons_self, hq, fun p hp hpx => by
          rcases List.mem_cons.1 hp with rfl | hp
          · omega
          · exact absurd hpx (h p hp)⟩
      · exact .inl fun p hp => by
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hq
          · exact h p hp
    · by_cases hq : q < x ∧ m < q
      · exact .inr ⟨q, List.mem_cons_self, hq.1, fun p hp hpx => by
          rcases List.mem_cons.1 hp with rfl | hp
          · omega
          · have := hle p hp hpx; omega⟩
      · exact .inr ⟨m, List.mem_cons_of_mem _ hm, hmx, fun p hp hpx => by
          rcases List.mem_cons.1 hp with rfl | hp
          · omega
          · exact hle p hp hpx⟩

/-- The least point above `x`, where there is one. -/
theorem above_min (x : Int) : (points : List Int) →
    (∀ p ∈ points, ¬ x < p) ∨ ∃ m ∈ points, x < m ∧ ∀ p ∈ points, x < p → m ≤ p
  | [] => .inl (by simp)
  | q :: ps => by
    rcases above_min x ps with h | ⟨m, hm, hmx, hle⟩
    · by_cases hq : x < q
      · exact .inr ⟨q, List.mem_cons_self, hq, fun p hp hpx => by
          rcases List.mem_cons.1 hp with rfl | hp
          · omega
          · exact absurd hpx (h p hp)⟩
      · exact .inl fun p hp => by
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hq
          · exact h p hp
    · by_cases hq : x < q ∧ q < m
      · exact .inr ⟨q, List.mem_cons_self, hq.1, fun p hp hpx => by
          rcases List.mem_cons.1 hp with rfl | hp
          · omega
          · have := hle p hp hpx; omega⟩
      · exact .inr ⟨m, List.mem_cons_of_mem _ hm, hmx, fun p hp hpx => by
          rcases List.mem_cons.1 hp with rfl | hp
          · omega
          · exact hle p hp hpx⟩

/-- The one-dimensional regions of Alur and Dill: for any time `x` and any points but none, one of `around points`
lies on the same side of every point as `x` does, or at it where `x` is. A step that reads a time only by comparing it
with the points cannot tell `x` from that time. -/
theorem around_cover {points : List Int} (hne : points ≠ []) (x : Int) :
    ∃ c ∈ around points, ∀ q ∈ points, (x < q ↔ c < q) ∧ (q < x ↔ q < c) := by
  by_cases hx : x ∈ points
  · exact ⟨x, mem_around hx (.inr (.inl rfl)), fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  rcases below_max x points with hb | ⟨m, hm, hmx, hle⟩
  · rcases above_min x points with ha | ⟨m, hm, hmx, hle⟩
    · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil points hne
      have h1 := hb q hq
      have h2 := ha q hq
      exact absurd (show x = q by omega ▸ hq) hx
    · refine ⟨m - 1, mem_around hm (.inl rfl), fun q hq => ?_⟩
      have hqx : x < q := by
        rcases Int.lt_trichotomy x q with h | rfl | h
        · exact h
        · exact absurd hq hx
        · exact absurd h (hb q hq)
      have := hle q hq hqx
      omega
  · refine ⟨m + 1, mem_around hm (.inr (.inr rfl)), fun q hq => ?_⟩
    by_cases hqx : q < x
    · have := hle q hq hqx
      omega
    · have : q ≠ x := fun e => hx (e ▸ hq)
      omega

/-- The lengths of time explore spreads instants by: each the spec writes as a literal, and each wait. -/
def Tries.lengths (sc : Tries) : List Int := sc.spans ++ sc.scope.waits

/-- The times an instant field of an input takes from the node: the state's time and each instant the node holds,
each spread by `Tries.lengths`, each with the millisecond before and after. The step compares the field with the
state's time and with what the state holds. -/
def Node.times (sc : Tries) (n : Node v) : List Int := around (spread sc.lengths (n.state.now :: n.held))

/-- The times a clock line goes to from the node: each instant the node holds spread by `Tries.lengths`, the state's
time and that time plus each wait, each with the millisecond before and after, and one before the state's time moved to
it, as a clock line back would be refused. A clock line's time becomes the state's time, so its step compares it with
what the state holds and with the time it keeps (`timely`), not with the time before plus a length. -/
def Node.clockTimes (sc : Tries) (n : Node v) : List Int :=
  let now := n.state.now
  (((around (now :: sc.scope.waits.map (now + ·) ++ spread sc.lengths n.held)).map (max now)).mergeSort
    (· ≤ ·)).eraseDups

/-- `explore` covers every time an instant field can take, as far as a step reads it by comparing it with the state's
time or an instant the node holds, each spread by a length of time the spec writes as a literal or a wait: some time it
tries lies on the same side of each such instant. -/
theorem times_cover (sc : Tries) (n : Node v) (x : Int) :
    ∃ c ∈ n.times sc, ∀ q ∈ spread sc.lengths (n.state.now :: n.held), (x < q ↔ c < q) ∧ (q < x ↔ q < c) :=
  around_cover (by simp [spread]) x

/-- `explore` covers every time a clock line can go to, as far as its step reads the time by comparing it with the
state's time and that time plus a wait or with an instant the node holds, spread by a length of time the spec writes as
a literal or a wait: some time it moves the clock to lies on the same side of each. -/
theorem clockTimes_cover (sc : Tries) (n : Node v) {x : Int} (hx : n.state.now ≤ x) :
    ∃ c ∈ n.clockTimes sc, ∀ q ∈ n.state.now :: sc.scope.waits.map (n.state.now + ·) ++ spread sc.lengths n.held,
      (x < q ↔ c < q) ∧ (q < x ↔ q < c) := by
  obtain ⟨c, hc, h⟩ := around_cover (List.cons_ne_nil _ _) x
    (points := n.state.now :: sc.scope.waits.map (n.state.now + ·) ++ spread sc.lengths n.held)
  have hnow := h n.state.now List.mem_cons_self
  have hcn : n.state.now ≤ c := by
    rcases Int.lt_or_eq_of_le hx with hlt | heq
    · have := hnow.2.1 hlt; omega
    · have : ¬ c < n.state.now := fun hc' => by have := hnow.1.2 hc'; omega
      omega
  refine ⟨c, ?_, h⟩
  unfold Node.clockTimes
  rw [List.mem_eraseDups, List.mem_mergeSort, List.mem_map]
  exact ⟨c, hc, by omega⟩

-- A kind with no value set tries no Int, String or Date and no anonymous outside id: the empty list is the meaning,
-- as `tazuna.values` says.
set_option linter.tazuna.silentDefault false in
/-- The leaves an input of the kind tries from the node, its instant fields taking the `times` given. -/
def domainOf (sc : Tries) (n : Node v) (times : List Int) (kind : DeclKind) (name : String) : Domain :=
  let vs := valuesOf sc.scope kind name
  { ints := (vs.map (·.ints)).getD [], strs := (vs.map (·.strings)).getD [], dates := (vs.map (·.dates)).getD [],
    ids := n.ids sc ((vs.map (·.outsideIds)).getD 0), instants := times, items := sc.scope.items.toNat }

/-- The kind of a request to an external: a command's has a rejection type, a query's none. -/
def requestKindOf : Option Ty → DeclKind
  | some _ => .externalCommand
  | none => .externalQuery

mutual
/-- The leaf types a value set gives that occur in the type, with repeats. -/
def leafTys : Ty → List Leaf
  | .int | .span => [.int]
  | .str => [.string]
  | .point .day => [.date]
  | .id => [.id]
  | .list t | .bag t => leafTys t
  | .table k w => leafTys k ++ leafTys w
  | .tuple ts => leafTyss ts
  | .adt _ _ vs => leafTysss vs
  | .point .ms | .bool | .fn .. | .param _ | .dsl .. => []
def leafTyss : List Ty → List Leaf
  | [] => []
  | t :: ts => leafTys t ++ leafTyss ts
def leafTysss : List (List Ty) → List Leaf
  | [] => []
  | ts :: vs => leafTyss ts ++ leafTysss vs
end

mutual
/-- How many instants a value of the type holds, at most, where it is at most 2: a collection of instants holds 2. -/
def instantCount : Ty → Nat
  | .point .ms => 1
  | .list t | .bag t => if instantCount t = 0 then 0 else 2
  | .table k w => if instantCount k + instantCount w = 0 then 0 else 2
  | .tuple ts => min 2 (instantCounts ts)
  | .adt _ _ vs => min 2 (instantCountss vs)
  | .int | .span | .str | .point .day | .id | .bool | .fn .. | .param _ | .dsl .. => 0
def instantCounts : List Ty → Nat
  | [] => 0
  | t :: ts => instantCount t + instantCounts ts
def instantCountss : List (List Ty) → Nat
  | [] => 0
  | ts :: vs => max (instantCounts ts) (instantCountss vs)
end

/-- The leaf types among `tys` the values give none of, each once; with no value set, every one. -/
def missingLeaves (vs : Option ValuesV) (tys : List Ty) : List Leaf :=
  ((leafTyss tys).filter fun l => match vs with
    | some vs => !vs.gives l
    | none => true).eraseDups

/-- The input kinds explore tries, each with the types of what an input of it carries: the commands and queries an
outside caller may send (caller and input), the external requests the service sends (the answer) and its
subscriptions (the event). -/
def inputTys (v : ServiceV) : List (DeclKind × String × List Ty) :=
  (v.commands.filter (hasOutside ·.callers)).map (fun x => (.command, x.name, [v.caller, x.input])) ++
    (v.queries.filter (hasOutside ·.callers)).map (fun q => (.query, q.name, [v.caller, q.input])) ++
    dedupBy (fun a b => a.1 == b.1 && a.2.1 == b.2.1) ((shapes v).map fun sh =>
      (requestKindOf sh.rejection, sh.name, [answerTy sh.output sh.rejection])) ++
    v.subscribes.map fun sb => (.source, sb.name, [sb.event])

/-- Each input kind the scope tries no input of that holds a field of a leaf type its values give none of, with those
types, as `kind name` (`inputTys`). For `Id` it is the kind's anonymous outside ids it tries none of: such a field
still takes the ids a state holds and those the spec names. -/
def untried (sc : ScopeV) (v : ServiceV) : List (String × List Leaf) :=
  (inputTys v).filterMap fun (kind, name, tys) => match missingLeaves (valuesOf sc kind name) tys with
    | [] => none
    | ms => some (kind.text ++ " " ++ name, ms)

/-- The kept functions the service's steps run: every one (`rootFuns`) but each response's `deadline`, which only
`prove` reads, as the deadline its proof of the response keeps; explore judges a response by its `within`. Each
response is matched whole, so a field added to `ResponseV` stops this from compiling until it is classified. -/
def stepFuns (v : ServiceV) : List AnyClosure :=
  rootFuns { v with responses := [] } ++
    v.responses.flatMap fun (⟨_name, after, then_, _within, _deadline⟩ : ResponseV v.records v.event) =>
      [after.any, then_.any]

/-- The types of what the service keeps from one step to a later one: its records, each machine's key and state, a
pending request of each shape (`shapes`), and its event where it has a response, as its waiting triggers are events
that `then` reads. -/
def keptTys (v : ServiceV) : List Ty :=
  v.records :: pendingEntry (shapes v) :: v.machines.flatMap (fun m => [m.key, m.state]) ++
    if v.responses.isEmpty then [] else [v.event]

/-- The ways the service's steps compute with times that the times explore tries are not shown to cover: their uses
of the time built-ins, in the kept functions they run (`stepFuns`) and every global those read, `inputTimes` where
one of its input kinds carries more than one instant, and `keptTimes` where what it keeps can hold an instant. -/
def timeUses (v : ServiceV) : List Ir.TimeUse :=
  TimeUse.ofUses ((stepFuns v).flatMap fun r => r.2.uses fun _ e => e.primUses Prim.computesTime) ++
    (if (inputTys v).any (fun (_, _, tys) => instantCounts tys ≥ 2) then [.inputTimes] else []) ++
    if instantCounts (keptTys v) > 0 then [.keptTimes] else []

/-- Whether explore's line for a target of the service that it finds no run of judges the target: only where
`timeUses` lists nothing. Elsewhere the line would speak of times explore never tried, so explore prints none; a target
`Target.route` sends on to search goes there, and any other keeps prove's lines as its verdict. -/
def judgesUnmet (v : ServiceV) : Bool := (timeUses v).isEmpty

/-- Whether a request kind is a command's: it has a rejection type. -/
def requestKind {e : Ty} (r : RequestV e) : DeclKind := requestKindOf r.rejection

/-- The clock lines explore tries to the time `t`: one that names no timer, and one that names each timer due at `t`,
machines in order and instances in key order. -/
def clockLines (n : Node v) (t : Int) : List (Input v) :=
  .clock t none :: (List.finRange v.machines.length).flatMap fun j =>
    ((n.state.machines.get j).filter (dueAt n.state.records t)).map fun i => .clock t (some ⟨j, i.key⟩)

/-- Every input explore tries from the node, in a fixed order: each command with each caller and input, each query
likewise, an answer of each value to each pending request in the order of their wire ids, each subscribed event,
then the clock lines to each of `Node.clockTimes`. -/
def inputsOf (sc : Tries) (n : Node v) : List (Input v) :=
  let s := n.state
  let ts := n.times sc
  let commands := (List.finRange v.commands.length).flatMap fun i =>
    let d := domainOf sc n ts .command (v.commands.get i).name
    (cands d v.caller).flatMap fun c => (cands d (v.commands.get i).input).map (.command i c ·)
  let queries := (List.finRange v.queries.length).flatMap fun i =>
    let d := domainOf sc n ts .query (v.queries.get i).name
    (cands d v.caller).flatMap fun c => (cands d (v.queries.get i).input).map (.query i c ·)
  let answers := s.pending.flatMap fun p =>
    let t := answerTy p.request.output p.request.rejection
    (cands (domainOf sc n ts (requestKind p.request) p.request.name) t).map fun x => .answer p.id ⟨t, x⟩
  let events := (List.finRange v.subscribes.length).flatMap fun i =>
    (cands (domainOf sc n ts .source (v.subscribes.get i).name) (v.subscribes.get i).event).map (.event i ·)
  commands ++ queries ++ answers ++ events ++ (n.clockTimes sc).flatMap (clockLines n)

section
variable (T : List TypeDecl)

/-- One response's waiting triggers after a step with the moment `m`: those it answers leave, those it opens and does
not answer join with the step's time, and those it comes past the deadline of leave too, as the run already broke the
response there (`late`). -/
def watchStep (resp : ResponseV v.records v.event) (m : Moment v.event) (trs : List (v.event.den0 × Int)) :
    Bool × List (v.event.den0 × Int) :=
  let late := trs.any fun (_, t) => decide (m.time > t + (resp.withinNat : Int))
  let kept := trs.filter fun (ev, t) => !decide (m.time > t + (resp.withinNat : Int)) && !resp.answers ev m
  let opened := (m.events.filter fun ev => resp.opens ev && !resp.answers ev m).map (·, m.time)
  (late, kept ++ opened)

/-- What one transition shows: the step's result, the responses it breaks (by index), and the node it reaches unless
it faults. -/
structure Move (v : ServiceV) where
  result : Result v
  broken : List Nat
  next : Option (Node v)

/-- The responses a step from the node with the result `r` breaks (by index), and what they wait for after it. -/
def watchNext (n : Node v) (r : Result v) : List Nat × List (List (v.event.den0 × Int)) :=
  let steps := (v.responses.zip n.watch).map fun (resp, trs) => watchStep resp r.moment trs
  ((steps.zipIdx.filter (·.1.1)).map (·.2), steps.map (·.2))

/-- The ids shown after a step from the node with the result `r`: those shown before and those its out lines show
that the service made, while the state still holds them. -/
def shownNext (n : Node v) (r : Result v) : List IdV :=
  sortIds ((n.shown ++ (r.shownIds T).filter (!IdV.isNamed ·)).filter (stateIds r.state).contains)

/-- The transition from the node by a step whose result is `r`. -/
def moveOf (n : Node v) (r : Result v) : Move v :=
  let w := watchNext n r
  ⟨r, w.1, match r.outcome with
    | .fault _ => none
    | _ => some ⟨r.state, shownNext T n r, w.2⟩⟩

/-- The transition from the node on the input. -/
def move (n : Node v) (x : Input v) : Move v := moveOf T n (step T v n.state x)

/-- The transition from the node on the input, and the places in `checks` of the commute targets an accepted step's
cascade breaks (`commuteBreaks`), read off the one run of the step (`Step.stepStates`). -/
def moveChecked (checks : List (Ir.OwnKey × Ir.OwnKey)) (n : Node v) (x : Input v) : Move v × List Nat :=
  match checks with
  | [] => (move T n x, [])
  | _ :: _ =>
    let r := Step.stepStates T n.state x
    (moveOf T n r.1, match r.1.outcome with
      | .accepted => breaksIn T checks r.2
      | _ => [])

theorem moveOf_result (n : Node v) (r : Result v) : (moveOf T n r).result = r := rfl

theorem moveChecked_eq (checks : List (Ir.OwnKey × Ir.OwnKey)) (n : Node v) (x : Input v) :
    moveChecked T checks n x = (move T n x, match checks, (move T n x).result.outcome with
      | _ :: _, .accepted => commuteBreaks T checks n.state x
      | _, _ => []) := by
  cases checks with
  | nil => rfl
  | cons =>
    simp only [moveChecked, Step.stepStates_eq, move, commuteBreaks, moveOf_result]
    cases (step T v n.state x).outcome <;> rfl

end

/-- The step counters the node holds: in its state, in its waiting triggers and in its shown ids. -/
def Node.ctrs (n : Node v) : List Nat :=
  stateCtrs n.state ++ n.watch.flatMap (fun trs => trs.flatMap fun (ev, _) => ctrsIn v.event ev) ++
    n.shown.flatMap (ctrsIn .id)

/-- How the node's key renames counters. -/
def Node.ctrRen (n : Node v) : Nat → Nat := renameBelow (belowOf n.ctrs n.state.fresh) n.state.fresh

/-- How the node's key renames wire ids. -/
def Node.wireRen (n : Node v) : Nat → Nat :=
  renameBelow (belowOf (n.state.pending.map (·.id)) n.state.nextId) n.state.nextId

/-- The node as a term, the same for two nodes exactly when they are the same once counters and wire ids are renamed
(`renameBelow`) and instants read relative to the state's time. -/
def Node.key (n : Node v) : Erl :=
  let s := n.state
  let σ := n.ctrRen
  let ω := n.wireRen
  let δ := -s.now
  .tuple [.int (belowOf n.ctrs s.fresh).size, .int (belowOf (s.pending.map (·.id)) s.nextId).size,
    Ty.canonBy σ δ v.records s.records,
    .list (s.machines.toSigma.map fun ⟨m, insts⟩ =>
      .list (insts.map fun i => .tuple [Ty.canonBy σ δ m.key i.key, Ty.canonBy σ δ m.state i.state])),
    .list (s.pending.map (pendingKey σ ω δ)),
    .list (n.shown.map (Ty.canonBy σ δ .id)),
    .list (n.watch.map fun trs => .list (trs.map fun (ev, t) => .tuple [Ty.canonBy σ δ v.event ev, .int (t + δ)]))]

/-- A structural hash of a term. -/
partial def Erl.hash : Erl → UInt64
  | .int n => mixHash 1 (Hashable.hash n)
  | .atom s => mixHash 2 (Hashable.hash s)
  | .bin s => mixHash 3 (Hashable.hash s)
  | .tuple xs => xs.foldl (fun h x => mixHash h (Erl.hash x)) 4
  | .list xs => xs.foldl (fun h x => mixHash h (Erl.hash x)) 5
  | .map ks vs => vs.foldl (fun h x => mixHash h (Erl.hash x)) (ks.foldl (fun h x => mixHash h (Erl.hash x)) 6)

instance : Hashable Erl := ⟨Erl.hash⟩

/-- The first transition explore met that shows something: the run of its node's inputs and then its own. -/
structure Hit (v : ServiceV) where
  /-- The number of inputs of the run. -/
  depth : Nat
  node : Nat
  input : Input v

/-- Why the search stopped: no state was left to reach, or the scope's cap that stopped it, named as the scope prints
it: a level hit `exploreStates` before the depth, or it reached `exploreDepth` with states left. -/
inductive Stopped where
  | exhausted
  | exploreStates
  | exploreDepth
  deriving DecidableEq

/-- The reason as explore's scope prints it. -/
def Stopped.name : Stopped → String
  | exhausted => "exhausted"
  | exploreStates => "exploreStates"
  | exploreDepth => "exploreDepth"

/-- What explore covered: every run of at most `depth` inputs on the scope's inputs, or of any length where it
stopped `exhausted`. `levels` counts the states first reached at each depth. -/
structure Coverage where
  depth : Nat
  stopped : Stopped
  levels : List Nat
  transitions : Nat

/-- What explore found: each node it kept with the node and input it came from, the first transition per class of
out line and per fault (in the order met, `Hits`), per broken response (by index) and per broken commute target (by its
place in the checks), per pair of input kinds the first run's node and input of its first kind (`kindPairs`), and what
it covered. -/
structure Found (v : ServiceV) where
  nodes : Array (Node v × Nat × Option (Input v))
  classes : List (OutClass × Hit v)
  faults : List (Fault × Hit v)
  responses : List (Nat × Hit v)
  commutes : List (Nat × Hit v)
  pairs : Std.HashMap (InputKind × InputKind) (Nat × Input v)
  coverage : Coverage

/-- The inputs of the run from the initial state to the node at `i`, in order. -/
partial def Found.path (f : Found v) (i : Nat) : List (Input v) :=
  match f.nodes[i]? with
  | some (_, p, some x) => f.path p ++ [x]
  | _ => []

/-- The run's inputs of a hit: its node's path and its input. -/
def Found.hitPath (f : Found v) (h : Hit v) : List (Input v) := f.path h.node ++ [h.input]

/-- The run of a pair of input kinds `a then b` from its entry in `pairs`, the node at `i` and its input `x` of kind
`a`: the path to the node, `x`, and a second input of kind `b`, one that changes the state where one can, else the first
that does not fault. -/
def Found.pairRun (T : List TypeDecl) (sc : Tries) (f : Found v) (b : InputKind) (i : Nat) (x : Input v) :
    Except String (List (Input v) × Input v × Input v) := do
  let ys := f.path i
  let some m := (ys ++ [x]).foldlM (fun n z => (move T n z).next) (Node.init v) | throw "the run explore found faults"
  let moves := ((inputsOf sc m).filter fun y => inputKind T v m.state y == some b).filterMap fun y =>
    (move T m y).next.map (y, ·.key != m.key)
  let some (y, _) := (moves.find? (·.2)).or moves.head? | throw "explore found no second step"
  pure (ys, x, y)

/-- The first transition per key that shows it, in the order explore met them. The search goes level by level, so a
hit met later has at least as many inputs. -/
abbrev Hits (κ : Type) (v : ServiceV) := Array (κ × Hit v)

/-- Whether the hits hold one for `c`. -/
def Hits.has {κ : Type} [BEq κ] (hs : Hits κ v) (c : κ) : Bool := hs.any (·.1 == c)

/-- Where the search is: the nodes kept and their keys, the first transition per class, fault and broken response,
whether the current level hit the state cap, and the transitions run. For pairs of input kinds: per key of a state a transition reached, each kind of
an accepted input that reached it from a node of another key, first with the node and input it came from
(`pairIn`), and per key of a node the kinds of the inputs from it whose step does not fault (`pairOut`). For the
commute targets explore checks (`checks`, each by its two own kinds): the first accepted transition whose cascade
breaks each (`commutes`, by its place in `checks`). -/
structure SearchSt (v : ServiceV) where
  nodes : Array (Node v × Nat × Option (Input v))
  seen : Std.HashSet Erl
  classes : Hits OutClass v
  faults : Hits Fault v
  responses : Hits Nat v
  checks : List (Ir.OwnKey × Ir.OwnKey)
  commutes : Hits Nat v
  full : Bool
  transitions : Nat
  pairIn : Std.HashMap Erl (List (InputKind × Nat × Input v))
  pairOut : Std.HashMap Erl (List InputKind)

/-- The hits after a transition that shows `c`: `hit` put last unless `c` has one already. -/
def addHit {κ : Type} [BEq κ] (hit : Hit v) (hs : Hits κ v) (c : κ) : Hits κ v :=
  if hs.has c then hs else hs.push (c, hit)

/-- The nodes, their keys and whether the level hit the cap, after a transition from the node at `i` on `x` that
reaches `next`: a node is kept unless one with its key is, or the level hit the cap. -/
def keep (cap i : Nat) (x : Input v) (st : SearchSt v) :
    Option (Node v) → Array (Node v × Nat × Option (Input v)) × Std.HashSet Erl × Bool
  | some n' =>
    if st.full || st.seen.contains n'.key then (st.nodes, st.seen, st.full)
    else if st.nodes.size ≥ cap then (st.nodes, st.seen, true)
    else (st.nodes.push (n', i, some x), st.seen.insert n'.key, false)
  | none => (st.nodes, st.seen, st.full)

-- A key or node with no entry has seen no kind yet: the empty list is the meaning.
set_option linter.tazuna.silentDefault false in
/-- The search after running the transition from the node `n` at `i` of level `k`, whose key is `nk`, on the input
`x`: each class, fault, broken response and broken commute target it is the first to show is kept with it, and the
node it reaches is kept (`keep`). -/
def visit (T : List TypeDecl) (cap k i : Nat) (n : Node v) (nk : Erl) (st : SearchSt v) (x : Input v) : SearchSt v :=
  let mc := moveChecked T st.checks n x
  let mv := mc.1
  let hit : Hit v := ⟨k + 1, i, x⟩
  let kept := keep cap i x st mv.next
  let kind := inputKind T v n.state x
  { nodes := kept.1, seen := kept.2.1, classes := (classes T v x mv.result).foldl (addHit hit) st.classes,
    faults := match mv.result.outcome with
      | .fault f => addHit hit st.faults f
      | _ => st.faults
    responses := mv.broken.foldl (addHit hit) st.responses, checks := st.checks,
    commutes := mc.2.foldl (addHit hit) st.commutes, full := kept.2.2,
    transitions := st.transitions + 1
    pairIn := match kind, mv.result.outcome, mv.next with
      | some a, .accepted, some n' =>
        let key := n'.key
        let es := st.pairIn.getD key []
        if es.any (·.1 == a) || key == nk then st.pairIn else st.pairIn.insert key (es ++ [(a, i, x)])
      | _, _, _ => st.pairIn
    pairOut := match kind, mv.result.outcome with
      | _, .fault _ | none, _ => st.pairOut
      | some b, _ =>
        let ks := st.pairOut.getD nk []
        if ks.contains b then st.pairOut else st.pairOut.insert nk (ks ++ [b]) }

/-- The search after running every transition from the nodes at `lo` up to `hi`, which form level `k`. -/
def level (T : List TypeDecl) (sc : Tries) (cap k : Nat) (st : SearchSt v) (lo hi : Nat) : SearchSt v :=
  (List.range' lo (hi - lo)).foldl (fun st i => match st.nodes[i]? with
    | some (n, _, _) =>
      let nk := n.key
      (inputsOf sc n).foldl (visit T cap k i n nk) st
    | none => st) st

/-- Where the levels end: the search, the levels' sizes, the levels covered and why it stopped. -/
structure Levels (v : ServiceV) where
  st : SearchSt v
  sizes : Array Nat
  covered : Nat
  stopped : Stopped

/-- The search from level `k` on, whose nodes are those at `lo` up to `hi`, the last kept: it stops at `depth`
levels, at an empty level, or once a level hits the cap. A level starts with `full` false, since the levels go on only
while it is. -/
def levels (T : List TypeDecl) (sc : Tries) (depth cap k : Nat) (st : SearchSt v) (lo hi : Nat)
    (sizes : Array Nat) : Levels v :=
  if k < depth then
    if lo = hi then ⟨st, sizes, k, .exhausted⟩
    else
      let st' := level T sc cap k st lo hi
      let sizes := sizes.push (st'.nodes.size - hi)
      if st'.full then ⟨st', sizes, k + 1, .exploreStates⟩
      else levels T sc depth cap (k + 1) st' hi st'.nodes.size sizes
  else ⟨st, sizes, k, if lo = hi then .exhausted else .exploreDepth⟩
termination_by depth - k

/-- The search's start: the initial node kept, nothing found, the commute targets `checks` to check. -/
def SearchSt.init (v : ServiceV) (checks : List (Ir.OwnKey × Ir.OwnKey)) : SearchSt v :=
  { nodes := #[(Node.init v, 0, none)], seen := ({} : Std.HashSet Erl).insert (Node.init v).key, classes := #[],
    faults := #[], responses := #[], checks, commutes := #[], full := false, transitions := 0, pairIn := {},
    pairOut := {} }

-- A node's key with no entry was reached by no accepted input yet: the empty list is the meaning.
set_option linter.tazuna.silentDefault false in
/-- Per pair of input kinds `a then b`, the node and input of a transition of kind `a` whose input is accepted and
changes the key, reaching the key of a kept node from which a transition of kind `b` does not fault: the one from the
earliest node, so the run is one of the fewest inputs among them. A transition that reaches a state already kept
counts for the node with its key, so every two transitions in a row that the search ran count. -/
def kindPairs (st : SearchSt v) : Std.HashMap (InputKind × InputKind) (Nat × Input v) :=
  (List.range st.nodes.size).foldl (fun acc j => match st.nodes[j]? with
    | some (n, _, _) =>
      let nk := n.key
      (st.pairIn.getD nk []).foldl (fun acc (a, i, x) => (st.pairOut.getD nk []).foldl (fun acc b => match acc.get? (a, b) with
        | some (i', _) => if i' ≤ i then acc else acc.insert (a, b) (i, x)
        | none => acc.insert (a, b) (i, x)) acc) acc
    | none => acc) {}

/-- Searches from the initial node, at most `depth` inputs deep, keeping at most `cap` nodes, and checks the commute
targets `checks` on the cascades it runs. -/
def search (T : List TypeDecl) (v : ServiceV) (sc : Tries) (depth cap : Nat) (checks : List (Ir.OwnKey × Ir.OwnKey)) :
    Found v :=
  let ⟨st, sizes, covered, stopped⟩ := levels T sc depth cap 0 (SearchSt.init v checks) 0 1 #[1]
  { nodes := st.nodes
    classes := st.classes.toList
    faults := st.faults.toList
    responses := st.responses.toList.mergeSort fun a b => a.1 ≤ b.1
    commutes := st.commutes.toList.mergeSort fun a b => a.1 ≤ b.1
    pairs := kindPairs st
    coverage := { depth := covered, stopped, levels := sizes.toList, transitions := st.transitions } }

end Tazuna.Explore
