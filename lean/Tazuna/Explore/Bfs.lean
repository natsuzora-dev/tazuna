import Tazuna.Explore.Key
import Tazuna.Semantics.Bounded
import Tazuna.Explore.Boundary
import Tazuna.Explore.Times
import Tazuna.Ir.Literal
import Tazuna.Explore.CommuteCheck
import Tazuna.Semantics.InputKind
import Tazuna.Semantics.Response

/-! `explore`: breadth-first search over the states a service reaches from its initial state on the inputs a model's
scope generates (`Tazuna.Explore.Inputs`), as TLC searches a TLA+ spec (Specifying Systems, sec 14.3.1). Each state
reached is kept once per key (`Tazuna.Explore.Key`), the first time, so at its least depth. Every transition from a
state of a complete level is checked: the classes of out line its step shows, the fault it ends in, and each response
it breaks. A faulted step ends its run, as `search`'s runs end at their first fault, and so does a step into a state
past a written bound of the scope, whose state no verdict speaks of (`moveOf`); an initial state past one leaves the
search no state at all (`BfsState.init`). The search stops at the scope's
depth or once its state cap is reached, never by wall time, so what it covers is a function of the spec and the
model. -/

namespace Tazuna.Explore

open Tazuna.Ir Tazuna.Ir.Step

variable {v : ServiceV}

/-- A state explore keeps, with what a run that reached it may still use and what its responses wait for. -/
structure Node (v : ServiceV) where
  state : State v
  /-- The ids the service made that an out line showed and the state still holds, sorted and distinct: the only ones
  an input may carry (`Assumption.idsShownBeforeUse`). -/
  shown : List IdV
  /-- Per response, in the service's order, each trigger that waits for its answer with the time of the step that
  applied it. -/
  watch : List (List (v.event.den0 × Int))

/-- The initial node: the initial state, no id shown, no trigger waiting. -/
def Node.init (v : ServiceV) : Node v := ⟨State.init v, [], v.responses.map fun _ => []⟩

/-- The order on ids explore keeps its lists in: the service's own before outside ones, each by its parts. -/
def IdV.le : IdV → IdV → Bool
  | .fresh c i, .fresh c' i' => c < c' || (c == c' && decide (i.1 ≤ i'.1))
  | .fresh .., .named _ => true
  | .named _, .fresh .. => false
  | .named a, .named b => a.1 ≤ b.1

def sortIds (xs : List IdV) : List IdV := (xs.mergeSort IdV.le).eraseDups

/-- What explore's inputs range over: the model's scope for the service, and the outside ids the spec names
(`Defs.namedIds`), sorted and distinct. -/
structure Tries where
  scope : ScopeV
  named : List Str
  /-- The lengths of time the spec writes as a duration of a literal amount, in milliseconds (`Defs.spans`). -/
  spans : List Int
  /-- The limits each command's and query's rules set its places (`kindLimits`). -/
  limits : List (DeclKind × String × List (Place × Limit))

/-- The scope's value set for the service's input kind `kind` that `owner` declares as `name` (`ValuesV.owner`); none
where it gives none, which tries no Int, String, Date or id from outside the spec does not name. -/
def valuesOf (v : ServiceV) (sc : ScopeV) (kind : DeclKind) (owner : Option String) (name : String) : Option ValuesV :=
  sc.values.find? fun vs => vs.input.kind == kind && vs.owner v == owner && vs.input.name == name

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
  n.shown ++ sortIds ((stateLeaves idLeaf n.state).filter IdV.isNamed ++ (sc.named ++ anonNames sc.named count).map .named)

/-- The instants the node holds: in its state's data, each timer's deadline and that plus its machine's firing bound,
the latest time a clock line may come to while it waits, and the end of `within` for each trigger a response waits on.
-/
def Node.held (n : Node v) : List Int :=
  let s := n.state
  let timers := s.machines.toSigma.flatMap fun ⟨_, insts⟩ => insts.1.filterMap fun i =>
    (timerOf s.records i).map (·.1)
  let bounds := s.machines.toSigma.flatMap fun ⟨m, insts⟩ => match m.bound with
    | some b => insts.1.filterMap fun i => (timerOf s.records i).map (·.1 + b)
    | none => []
  let dues := (v.responses.zip n.watch).flatMap fun (resp, trs) => trs.map fun (_, t) => t + (resp.withinNat : Int)
  stateLeaves instantLeaf s ++ timers ++ bounds ++ dues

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

/-- The values of one leaf type that explore tries at a place, by where they come from: the boundary values of the
limits the kind's rules set the place (`Limit.ints`, `Limit.strs`), and the model's value set's (`model`). Each is
ascending and distinct; a value can come from both. -/
structure Sources (α : Type) where
  boundaries : List α
  model : List α

/-- Every value the sources give, ascending and each once. -/
def Sources.all {α : Type} [BEq α] (le : α → α → Bool) (s : Sources α) : List α :=
  ((s.boundaries ++ s.model).mergeSort le).eraseDups

/-- The sources from what each gives, each ascending and distinct. -/
def Sources.of {α : Type} [BEq α] (le : α → α → Bool) (b m : List α) : Sources α :=
  ⟨(b.mergeSort le).eraseDups, (m.mergeSort le).eraseDups⟩

def strLe (a b : Str) : Bool := decide (a.1 ≤ b.1)

/-- The limits the rules of the command or query `name` (`kind`) set its places; none for another kind. -/
def Tries.limitsOf (sc : Tries) (kind : DeclKind) (name : String) : List (Place × Limit) :=
  match sc.limits.find? fun (k, n, _) => k == kind && n == name with
  | some (_, _, ls) => ls
  | none => []

-- No value set gives no value of its own: the empty list is the meaning, as `tazuna.values` says.
set_option linter.tazuna.silentDefault false in
/-- The Ints a field at `p` tries, by source, given the kind's value set and limits. -/
def intSources (vs : Option ValuesV) (ls : List (Place × Limit)) (p : Place) : Sources Int :=
  Sources.of (· ≤ ·) ((ls.filter (·.1 == p)).flatMap (·.2.ints)) ((vs.map (·.ints)).getD [])

-- No value set gives no value of its own: the empty list is the meaning, as `tazuna.values` says.
set_option linter.tazuna.silentDefault false in
/-- The Strings a field at `p` tries, by source, given the kind's value set and limits. -/
def strSources (vs : Option ValuesV) (ls : List (Place × Limit)) (p : Place) : Sources Str :=
  Sources.of strLe ((ls.filter (·.1 == p)).flatMap (·.2.strs)) ((vs.map (·.strings)).getD [])

-- No value set gives no value of its own: the empty list is the meaning, as `tazuna.values` says.
set_option linter.tazuna.silentDefault false in
/-- The Dates a field tries, by source: only the model's, as no rule reads a Date as a literal. -/
def dateSources (vs : Option ValuesV) : Sources Int := Sources.of (· ≤ ·) [] ((vs.map (·.dates)).getD [])

-- A kind with no value set tries no anonymous outside id: the zero is the meaning, as `tazuna.values` says.
set_option linter.tazuna.silentDefault false in
/-- The leaves an input of the kind tries from the node, its instant fields taking the `times` given. -/
def domainOf (sc : Tries) (n : Node v) (times : List Int) (kind : DeclKind) (owner : Option String) (name : String) :
    Domain :=
  let vs := valuesOf v sc.scope kind owner name
  let ls := sc.limitsOf kind name
  { ints := fun p => (intSources vs ls p).all (· ≤ ·), strs := fun p => (strSources vs ls p).all strLe,
    dates := fun _ => (dateSources vs).all (· ≤ ·),
    ids := n.ids sc ((vs.map (·.outsideIds)).getD 0), instants := times, items := sc.scope.collectionsAtMost.toNat }

/-- The kind of a request to an external: a command's has a rejection type, a query's none. -/
def requestKindOf : Option Ty → DeclKind
  | some _ => .externalCommand
  | none => .externalQuery

/-- The name a path gives a place: `caller`, `input`, or the field's. -/
def Place.root : Place → String
  | .caller => "caller"
  | .input | .field .. => "input"

/-- The name of field `k` of variant `j` of the type at `i` in a path: its label, or its position where it has none,
after the variant's name where the type has more than one. -/
def fieldName (T : List TypeDecl) (i j k : Nat) : String :=
  match T[i]? with
  | none => toString k
  | some d =>
    let f := match d.variants[j]? >>= (·.fields[k]?) >>= (·.label) with
      | some l => l
      | none => toString k
    match d.variants[j]? with
    | some vr => if d.variants.length > 1 then vr.name ++ "." ++ f else f
    | none => f

mutual
/-- Each leaf of the type, at the place `p` and the path `path` (field names, outermost first): its path, place and
leaf type, with repeats. A list's, bag's or table's items and a tuple's items sit at their container's path, and a
prelude type's fields too (`Place.enter`). -/
def leafPaths (T : List TypeDecl) (path : List String) (p : Place) : Ty → List (List String × Place × Leaf)
  | .int | .span => [(path, p, .int)]
  | .str => [(path, p, .string)]
  | .point .day => [(path, p, .date)]
  | .id => [(path, p, .id)]
  | .list t | .bag t => leafPaths T path p t
  | .table k w => leafPaths T path p k ++ leafPaths T path p w
  | .tuple ts => leafPathss T path p none 0 0 ts
  | .adt i _ vs => leafPathsAlts T path p i 0 vs
  | .point .ms | .bool | .fn .. | .param _ | .dsl .. => []
def leafPathss (T : List TypeDecl) (path : List String) (p : Place) (decl : Option Nat) (j k : Nat) :
    List Ty → List (List String × Place × Leaf)
  | [] => []
  | t :: ts =>
    let path' := match decl with
      | some i => if i < PreludeTy.all.length then path else path ++ [fieldName T i j k]
      | none => path
    leafPaths T path' (p.item decl k) t ++ leafPathss T path p decl j (k + 1) ts
def leafPathsAlts (T : List TypeDecl) (path : List String) (p : Place) (i j : Nat) :
    List (List Ty) → List (List String × Place × Leaf)
  | [] => []
  | fs :: vs => leafPathss T path p (some i) j 0 fs ++ leafPathsAlts T path p i (j + 1) vs
end

/-- Each field of an input of the given roots (`inputTys`), as its path's text, with its place and leaf type, each
once, in the order of the type. -/
def fieldsOf (T : List TypeDecl) (roots : List (Place × Ty)) : List (String × Place × Leaf) :=
  (roots.flatMap fun (p, t) =>
    (leafPaths T [p.root] p t).map fun (path, q, l) => (".".intercalate path, q, l)).eraseDups

inductive Instants where
  | zero
  | one
  | many
deriving DecidableEq

def Instants.add : Instants → Instants → Instants
  | .zero, n | n, .zero => n
  | _, _ => .many

def Instants.max : Instants → Instants → Instants
  | .zero, n | n, .zero => n
  | .one, n | n, .one => n
  | .many, .many => .many

mutual
def instants : Ty → Instants
  | .point .ms => .one
  | .list t | .bag t => if instants t == .zero then .zero else .many
  | .table k w => if (instants k).add (instants w) == .zero then .zero else .many
  | .tuple ts => instantsSum ts
  | .adt _ _ vs => instantsMaxAlt vs
  | .int | .span | .str | .point .day | .id | .bool | .fn .. | .param _ | .dsl .. => .zero
def instantsSum : List Ty → Instants
  | [] => .zero
  | t :: ts => (instants t).add (instantsSum ts)
def instantsMaxAlt : List (List Ty) → Instants
  | [] => .zero
  | ts :: vs => (instantsSum ts).max (instantsMaxAlt vs)
end

/-- Each input kind explore tries, with the places and types of its parts: a command's or query's caller and input,
an answer, an event. -/
def inputTys (v : ServiceV) : List (DeclKind × Option String × String × List (Place × Ty)) :=
  (v.commands.filter (hasOutside ·.callers)).map (fun x =>
      (.command, none, x.name, [(.caller, v.caller), (.input, x.input)])) ++
    (v.queries.filter (hasOutside ·.callers)).map (fun q =>
      (.query, none, q.name, [(.caller, v.caller), (.input, q.input)])) ++
    dedupBy (fun a b => a.1 == b.1 && a.2.1 == b.2.1 && a.2.2.1 == b.2.2.1) ((shapes v).map fun sh =>
      (requestKindOf sh.rejection, some sh.external, sh.name, [(.input, answerTy sh.output sh.rejection)])) ++
    v.subscriptions.map fun sb => (.source, sb.source, sb.name, [(.input, sb.event)])

/-- One field's values in an explore scope: its path, leaf type, and values by source. -/
inductive FieldValues where
  | ints (path : String) (s : Sources Int)
  | strs (path : String) (s : Sources Str)
  | dates (path : String) (s : Sources Int)

/-- The field's values, by source, as `domainOf` gives them; none for an Id field. -/
def fieldValues (vs : Option ValuesV) (ls : List (Place × Limit)) : String × Place × Leaf →
    Option FieldValues
  | (path, p, .int) => some (.ints path (intSources vs ls p))
  | (path, p, .string) => some (.strs path (strSources vs ls p))
  | (path, _, .date) => some (.dates path (dateSources vs))
  | (_, _, .id) => none

/-- Whether the field tries no value. -/
def FieldValues.empty : FieldValues → Bool
  | .ints _ s | .dates _ s => (s.all (· ≤ ·)).isEmpty
  | .strs _ s => (s.all strLe).isEmpty

-- A kind with no value set tries no anonymous outside id: the zero is the meaning, as `tazuna.values` says.
set_option linter.tazuna.silentDefault false in
/-- Per input kind explore tries (`inputTys`), as `kind name`, the values of each Int, String and Date field and how
many anonymous outside ids it tries, by that text. -/
def kindValues (T : List TypeDecl) (sc : Tries) (v : ServiceV) : List (String × List FieldValues × Nat) :=
  let rows := (inputTys v).map fun (kind, owner, name, roots) =>
    let vs := valuesOf v sc.scope kind owner name
    (kind.named owner name, (fieldsOf T roots).filterMap (fieldValues vs (sc.limitsOf kind name)),
      (vs.map (·.outsideIds)).getD 0)
  rows.mergeSort fun a b => decide (a.1 ≤ b.1)

-- A kind with no value set tries no anonymous outside id: the zero is the meaning, as `tazuna.values` says.
set_option linter.tazuna.silentDefault false in
/-- Each input kind explore tries no input of, with the fields that make it so (path and leaf type): an Int, String or
Date field that tries no value, and an Id field where the kind tries no anonymous outside id. Such an Id field still
takes the ids a state holds and those the spec names. -/
def untried (T : List TypeDecl) (sc : Tries) (v : ServiceV) : List (String × List (String × Leaf)) :=
  (inputTys v).filterMap fun (kind, owner, name, roots) =>
    let vs := valuesOf v sc.scope kind owner name
    let ls := sc.limitsOf kind name
    let anon := ((vs.map (·.outsideIds)).getD 0) > 0
    match (fieldsOf T roots).filterMap fun f => match f, fieldValues vs ls f with
      | (path, _, l), some fv => if fv.empty then some (path, l) else none
      | (path, _, l), none => if anon then none else some (path, l) with
    | [] => none
    | ms => some (kind.named owner name, ms)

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

def timeUses (v : ServiceV) : List Ir.TimeUse :=
  TimeUse.ofUses ((stepFuns v).flatMap fun r => r.2.uses fun D e => e.primUses D.consts Prim.computesTime) ++
    (if (inputTys v).any (fun (_, _, _, tys) => instantsSum (tys.map (·.2)) == .many) then [.inputTimes] else []) ++
    if instantsSum (keptTys v) != .zero then [.keptTimes] else []

/-- Whether explore's line for a target of the service that it finds no run of judges the target: only where
`timeUses` lists nothing. Elsewhere the line would speak of times explore never tried, so explore prints
`Explore.inconclusive`, and the target's verdict is search's or prove's. -/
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
    let d := domainOf sc n ts .command none (v.commands.get i).name
    (cands d .caller v.caller).flatMap fun c => (cands d .input (v.commands.get i).input).map (.command i c ·)
  let queries := (List.finRange v.queries.length).flatMap fun i =>
    let d := domainOf sc n ts .query none (v.queries.get i).name
    (cands d .caller v.caller).flatMap fun c => (cands d .input (v.queries.get i).input).map (.query i c ·)
  let answers := s.pending.flatMap fun p =>
    let t := answerTy p.request.output p.request.rejection
    (cands (domainOf sc n ts (requestKind p.request) (some p.external) p.request.name) .input t).map fun x =>
      .answer p.id ⟨t, x⟩
  let events := (List.finRange v.subscriptions.length).flatMap fun i =>
    (cands (domainOf sc n ts .source (v.subscriptions.get i).source (v.subscriptions.get i).name) .input
      (v.subscriptions.get i).event).map (.event i ·)
  commands ++ queries ++ answers ++ events ++ (n.clockTimes sc).flatMap (clockLines n)

section
variable (T : List TypeDecl) (w : Written)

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
it faults or ends past a written bound. -/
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
  sortIds ((n.shown ++ (r.shownIds T).filter (!IdV.isNamed ·)).filter (stateLeaves idLeaf r.state).contains)

/-- The transition from the node by a step whose result is `r`. A step that ends in a state past a written bound of
`w` is checked as any other, but explore keeps no node for that state, as prove's verdicts speak of no state past them
(`Written.state`). -/
def moveOf (n : Node v) (r : Result v) : Move v :=
  let wn := watchNext n r
  ⟨r, wn.1, match r.outcome with
    | .halted (.fault _) => none
    | _ => if w.state r.state then some ⟨r.state, shownNext T n r, wn.2⟩ else none⟩

def move (n : Node v) (x : Input v) : Move v := moveOf T w n (step T v n.state x)

/-- The transition from the node on the input, the places in `checks` of the commute targets an accepted step's
cascade breaks (`commuteBreaks`), and the transitions it counts: one per order of its cascade it runs, every order
where it checks targets (`Step.cascadeOrders`), else the semantics' one. All are read off the one run of the step
(`Step.stepStates`). -/
def moveChecked (checks : List (Ir.OwnKey × Ir.OwnKey)) (n : Node v) (x : Input v) : Move v × List Nat × Nat :=
  match checks with
  | [] => (move T w n x, [], 1)
  | _ :: _ =>
    let r := Step.stepStates T n.state x
    (moveOf T w n r.1, (match r.1.outcome with
      | .accepted => breaksIn T checks r.2.1
      | _ => []), r.2.2)

theorem moveOf_result (n : Node v) (r : Result v) : (moveOf T w n r).result = r := rfl

theorem moveChecked_eq (checks : List (Ir.OwnKey × Ir.OwnKey)) (n : Node v) (x : Input v) :
    moveChecked T w checks n x = (move T w n x, (match checks, (move T w n x).result.outcome with
      | _ :: _, .accepted => commuteBreaks T checks n.state x
      | _, _ => []), match checks with
      | [] => 1
      | _ :: _ => Step.cascadeOrders T n.state x) := by
  cases checks with
  | nil => rfl
  | cons =>
    simp only [moveChecked, Step.stepStates_eq, move, commuteBreaks, moveOf_result]
    cases (step T v n.state x).outcome <;> rfl

end

/-- The step counters the node holds: in its state, in its waiting triggers and in its shown ids. -/
def Node.ctrs (n : Node v) : List Nat :=
  stateLeaves ctrLeaf n.state ++ n.watch.flatMap (fun trs => trs.flatMap fun (ev, _) => leavesIn ctrLeaf v.event ev) ++
    n.shown.flatMap (leavesIn ctrLeaf .id)

/-- How the node's key renames counters. -/
def Node.counterRen (n : Node v) : Nat → Nat := renameBelow (belowOf n.ctrs n.state.fresh) n.state.fresh

/-- How the node's key renames wire ids. -/
def Node.wireRen (n : Node v) : Nat → Nat :=
  renameBelow (belowOf (n.state.pending.map (·.id)) n.state.nextId) n.state.nextId

/-- The node as a term, the same for two nodes exactly when they are the same once counters and wire ids are renamed
(`renameBelow`) and instants read relative to the state's time. -/
def Node.key (n : Node v) : ErlangTerm :=
  let s := n.state
  let σ := n.counterRen
  let ω := n.wireRen
  let δ := -s.now
  .tuple [.int (belowOf n.ctrs s.fresh).size, .int (belowOf (s.pending.map (·.id)) s.nextId).size,
    Ty.canonBy σ δ v.records s.records,
    .list (s.machines.toSigma.map fun ⟨m, insts⟩ =>
      .list (insts.1.map fun i => .tuple [Ty.canonBy σ δ m.key i.key, Ty.canonBy σ δ m.state i.state])),
    .list (s.pending.map (pendingKey σ ω δ)),
    .list (n.shown.map (Ty.canonBy σ δ .id)),
    .list (n.watch.map fun trs => .list (trs.map fun (ev, t) => .tuple [Ty.canonBy σ δ v.event ev, .int (t + δ)]))]

partial def ErlangTerm.hash : ErlangTerm → UInt64
  | .int n => mixHash 1 (Hashable.hash n)
  | .atom s => mixHash 2 (Hashable.hash s)
  | .bin s => mixHash 3 (Hashable.hash s)
  | .tuple xs => xs.foldl (fun h x => mixHash h (ErlangTerm.hash x)) 4
  | .list xs => xs.foldl (fun h x => mixHash h (ErlangTerm.hash x)) 5
  | .map ks vs => vs.foldl (fun h x => mixHash h (ErlangTerm.hash x)) (ks.foldl (fun h x => mixHash h (ErlangTerm.hash x)) 6)

instance : Hashable ErlangTerm := ⟨ErlangTerm.hash⟩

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
  classes : List (BehaviorTarget × Hit v)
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
`a`: the path to the node, `x`, and a second input of kind `b` whose step takes place, one that changes the state where
one can, else the first. A step that takes place and reaches no node ends past a written bound, which the node is
within, so it changes the state. -/
def Found.pairRun (T : List TypeDecl) (w : Written) (sc : Tries) (f : Found v) (b : InputKind) (i : Nat) (x : Input v) :
    Except String (List (Input v) × Input v × Input v) := do
  let ys := f.path i
  let some m := (ys ++ [x]).foldlM (fun n z => (move T w n z).next) (Node.init v)
    | throw "the run explore found faults or leaves a written bound"
  let moves := (inputsOf sc m).filter fun y => inputKind T v m.state y == some b &&
    (move T w m y).result.outcome.taken
  let changes (y : Input v) : Bool := match (move T w m y).next with
    | some n' => n'.key != m.key
    | none => true
  let some y := (moves.find? changes).or moves.head? | throw "explore found no second step"
  pure (ys, x, y)

/-- The first transition per key that shows it, in the order explore met them. The search goes level by level, so a
hit met later has at least as many inputs. -/
abbrev Hits (κ : Type) (v : ServiceV) := Array (κ × Hit v)

def Hits.has {κ : Type} [BEq κ] (hs : Hits κ v) (c : κ) : Bool := hs.any (·.1 == c)

/-- Where the search is: the nodes kept and their keys, the first transition per class, fault and broken response,
whether the current level hit the state cap, and the transitions run. For pairs of input kinds: per key of a state a transition reached, each kind of
an accepted input that reached it from a node of another key, first with the node and input it came from
(`pairIn`), and per key of a node the kinds of the inputs from it whose step takes place (`pairOut`,
`Outcome.taken`). For the commute targets explore checks (`checks`, each by its two own kinds): the first accepted
transition whose cascade breaks each (`commutes`, by its place in `checks`). -/
structure BfsState (v : ServiceV) where
  nodes : Array (Node v × Nat × Option (Input v))
  seen : Std.HashSet ErlangTerm
  classes : Hits BehaviorTarget v
  faults : Hits Fault v
  responses : Hits Nat v
  commutes : Hits Nat v
  full : Bool
  transitions : Nat
  pairIn : Std.HashMap ErlangTerm (List (InputKind × Nat × Input v))
  pairOut : Std.HashMap ErlangTerm (List InputKind)

/-- The hits after a transition that shows `c`: `hit` put last unless `c` has one already. -/
def addHit {κ : Type} [BEq κ] (hit : Hit v) (hs : Hits κ v) (c : κ) : Hits κ v :=
  if hs.has c then hs else hs.push (c, hit)

/-- The nodes, their keys and whether the level hit the cap, after a transition from the node at `i` on `x` that
reaches `next`, given with its key: a node is kept unless one with its key is, or the level hit the cap. -/
def keep (cap i : Nat) (x : Input v) (st : BfsState v) :
    Option (Node v × ErlangTerm) → Array (Node v × Nat × Option (Input v)) × Std.HashSet ErlangTerm × Bool
  | some (n', key) =>
    if st.full || st.seen.contains key then (st.nodes, st.seen, st.full)
    else if st.nodes.size ≥ cap then (st.nodes, st.seen, true)
    else (st.nodes.push (n', i, some x), st.seen.insert key, false)
  | none => (st.nodes, st.seen, st.full)

-- A key or node with no entry has seen no kind yet: the empty list is the meaning.
set_option linter.tazuna.silentDefault false in
/-- The search after running the transition from the node `n` at `i` of level `k`, whose key is `nk`, on the input
`x`: each class, fault, broken response and broken commute target it is the first to show is kept with it, and the
node it reaches is kept (`keep`). -/
def visit (T : List TypeDecl) (w : Written) (checks : List (Ir.OwnKey × Ir.OwnKey)) (cap k i : Nat) (n : Node v) (nk : ErlangTerm) (st : BfsState v)
    (x : Input v) : BfsState v :=
  let mc := moveChecked T w checks n x
  let mv := mc.1
  let hit : Hit v := ⟨k + 1, i, x⟩
  let next := mv.next.map fun n' => (n', n'.key)
  let kept := keep cap i x st next
  let kind := inputKind T v n.state x
  { nodes := kept.1, seen := kept.2.1, classes := (classes T v x mv.result).foldl (addHit hit) st.classes,
    faults := match mv.result.outcome with
      | .halted (.fault f) => addHit hit st.faults f
      | _ => st.faults
    responses := mv.broken.foldl (addHit hit) st.responses,
    commutes := mc.2.1.foldl (addHit hit) st.commutes, full := kept.2.2,
    transitions := st.transitions + mc.2.2
    pairIn := match kind, mv.result.outcome, next with
      | some a, .accepted, some (_, key) =>
        let es := st.pairIn.getD key []
        if es.any (·.1 == a) || key == nk then st.pairIn else st.pairIn.insert key (es ++ [(a, i, x)])
      | _, _, _ => st.pairIn
    pairOut := match kind with
      | some b =>
        let ks := st.pairOut.getD nk []
        if !mv.result.outcome.taken || ks.contains b then st.pairOut else st.pairOut.insert nk (ks ++ [b])
      | none => st.pairOut }

/-- The search after running every transition from the nodes at `lo` up to `hi`, which form level `k`. -/
def level (T : List TypeDecl) (w : Written) (checks : List (Ir.OwnKey × Ir.OwnKey)) (sc : Tries) (cap k : Nat) (st : BfsState v) (lo hi : Nat) : BfsState v :=
  (List.range' lo (hi - lo)).foldl (fun st i => match st.nodes[i]? with
    | some (n, _, _) =>
      let nk := n.key
      (inputsOf sc n).foldl (visit T w checks cap k i n nk) st
    | none => st) st

/-- Where the levels end: the search, the levels' sizes, the levels covered and why it stopped. -/
structure Levels (v : ServiceV) where
  st : BfsState v
  sizes : Array Nat
  covered : Nat
  stopped : Stopped

/-- The search from level `k` on, whose nodes are those at `lo` up to `hi`, the last kept: it stops at `depth`
levels, at an empty level, or once a level hits the cap. A level starts with `full` false, since the levels go on only
while it is. -/
def levels (T : List TypeDecl) (w : Written) (checks : List (Ir.OwnKey × Ir.OwnKey)) (sc : Tries) (depth cap k : Nat) (st : BfsState v) (lo hi : Nat)
    (sizes : Array Nat) : Levels v :=
  if k < depth then
    if lo = hi then ⟨st, sizes, k, .exhausted⟩
    else
      let st' := level T w checks sc cap k st lo hi
      let sizes := sizes.push (st'.nodes.size - hi)
      if st'.full then ⟨st', sizes, k + 1, .exploreStates⟩
      else levels T w checks sc depth cap (k + 1) st' hi st'.nodes.size sizes
  else ⟨st, sizes, k, if lo = hi then .exhausted else .exploreDepth⟩
termination_by depth - k

/-- The search's start: the initial node kept unless its state is past a written bound of `w`, as prove's verdicts
speak of no state past them (`initFits`), nothing found. -/
def BfsState.init (v : ServiceV) (w : Written) : BfsState v :=
  let within := w.state (State.init v)
  { nodes := if within then #[(Node.init v, 0, none)] else #[],
    seen := if within then ({} : Std.HashSet ErlangTerm).insert (Node.init v).key else {}, classes := #[],
    faults := #[], responses := #[], commutes := #[], full := false, transitions := 0, pairIn := {},
    pairOut := {} }

-- A node's key with no entry was reached by no accepted input yet: the empty list is the meaning.
set_option linter.tazuna.silentDefault false in
/-- Per pair of input kinds `a then b`, the node and input of a transition of kind `a` whose input is accepted and
changes the key, reaching the key of a kept node from which a transition of kind `b` takes place: the one from the
earliest node, so the run is one of the fewest inputs among them. A transition that reaches a state already kept
counts for the node with its key, so every two transitions in a row that the search ran count. -/
def kindPairs (st : BfsState v) : Std.HashMap (InputKind × InputKind) (Nat × Input v) :=
  (List.range st.nodes.size).foldl (fun acc j => match st.nodes[j]? with
    | some (n, _, _) =>
      let nk := n.key
      (st.pairIn.getD nk []).foldl (fun acc (a, i, x) => (st.pairOut.getD nk []).foldl (fun acc b => match acc.get? (a, b) with
        | some (i', _) => if i' ≤ i then acc else acc.insert (a, b) (i, x)
        | none => acc.insert (a, b) (i, x)) acc) acc
    | none => acc) {}

/-- Searches from the initial node, at most `depth` inputs deep, keeping at most `cap` nodes and none past the written
bounds `w`, and checks the commute targets `checks` on the cascades it runs. -/
def bfs (T : List TypeDecl) (v : ServiceV) (w : Written) (sc : Tries) (depth cap : Nat) (checks : List (Ir.OwnKey × Ir.OwnKey)) :
    Found v :=
  let st0 := BfsState.init v w
  let ⟨st, sizes, covered, stopped⟩ := levels T w checks sc depth cap 0 st0 0 st0.nodes.size #[st0.nodes.size]
  { nodes := st.nodes
    classes := st.classes.toList
    faults := st.faults.toList
    responses := st.responses.toList.mergeSort fun a b => a.1 ≤ b.1
    commutes := st.commutes.toList.mergeSort fun a b => a.1 ≤ b.1
    pairs := kindPairs st
    coverage := { depth := covered, stopped, levels := sizes.toList, transitions := st.transitions } }

end Tazuna.Explore
