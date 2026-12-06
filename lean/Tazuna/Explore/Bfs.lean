import Tazuna.Explore.Key
import Tazuna.Semantics.Bounded
import Tazuna.Explore.Boundary
import Tazuna.Explore.Times
import Tazuna.Ir.Literal
import Tazuna.Explore.CommuteCheck
import Tazuna.Semantics.InputKind
import Tazuna.Semantics.Response

namespace Tazuna.Explore

open Tazuna.Ir Tazuna.Ir.Step

variable {v : ServiceV}

structure Node (v : ServiceV) where
  state : State v
  shown : List IdV
  watch : List (List (v.event.den0 × Int))

def Node.init (v : ServiceV) : Node v := ⟨State.init v, [], v.responses.map fun _ => []⟩

def IdV.le : IdV → IdV → Bool
  | .fresh c i, .fresh c' i' => c < c' || (c == c' && decide (i.1 ≤ i'.1))
  | .fresh .., .named _ => true
  | .named _, .fresh .. => false
  | .named a, .named b => a.1 ≤ b.1

def sortIds (xs : List IdV) : List IdV := (xs.mergeSort IdV.le).eraseDups

structure Tries where
  scope : ScopeV
  named : List Str
  spans : List Int
  limits : List (DeclKind × String × List (Place × Limit))

def valuesOf (v : ServiceV) (sc : ScopeV) (kind : DeclKind) (owner : Option String) (name : String) : Option ValuesV :=
  sc.values.find? fun vs => vs.input.kind == kind && vs.owner v == owner && vs.input.name == name

def IdV.isNamed : IdV → Bool
  | .named _ => true
  | .fresh .. => false

def anonNames (named : List Str) (count : Nat) : List Str :=
  let rec go : Nat → Nat → Nat → List Str
    | 0, _, _ | _, 0, _ => []
    | fuel + 1, n + 1, k =>
      if named.contains (Ir.nameStr k) then go fuel (n + 1) (k + 1) else Ir.nameStr k :: go fuel n (k + 1)
  go (count + named.length) count 0

def Node.ids (sc : Tries) (n : Node v) (count : Nat) : List IdV :=
  n.shown ++ sortIds ((stateLeaves idLeaf n.state).filter IdV.isNamed ++ (sc.named ++ anonNames sc.named count).map .named)

def Node.held (n : Node v) : List Int :=
  let s := n.state
  let timers := s.machines.toSigma.flatMap fun ⟨_, insts⟩ => insts.1.filterMap fun i =>
    (timerOf s.records i).map (·.1)
  let bounds := s.machines.toSigma.flatMap fun ⟨m, insts⟩ => match m.bound with
    | some b => insts.1.filterMap fun i => (timerOf s.records i).map (·.1 + b)
    | none => []
  let dues := (v.responses.zip n.watch).flatMap fun (resp, trs) => trs.map fun (_, t) => t + (resp.withinNat : Int)
  stateLeaves instantLeaf s ++ timers ++ bounds ++ dues

def spread (spans refs : List Int) : List Int := refs ++ refs.flatMap fun r => spans.flatMap fun d => [r + d, r - d]

def around (points : List Int) : List Int := ((points.flatMap fun t => [t - 1, t, t + 1]).mergeSort (· ≤ ·)).eraseDups

theorem mem_around {points : List Int} {t d : Int} (ht : t ∈ points) (hd : d = t - 1 ∨ d = t ∨ d = t + 1) :
    d ∈ around points := by
  unfold around
  rw [List.mem_eraseDups, List.mem_mergeSort, List.mem_flatMap]
  refine ⟨t, ht, ?_⟩
  rcases hd with rfl | rfl | rfl <;> simp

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

def Tries.lengths (sc : Tries) : List Int := sc.spans ++ sc.scope.waits

def Node.times (sc : Tries) (n : Node v) : List Int := around (spread sc.lengths (n.state.now :: n.held))

def Node.clockTimes (sc : Tries) (n : Node v) : List Int :=
  let now := n.state.now
  (((around (now :: sc.scope.waits.map (now + ·) ++ spread sc.lengths n.held)).map (max now)).mergeSort
    (· ≤ ·)).eraseDups

theorem times_cover (sc : Tries) (n : Node v) (x : Int) :
    ∃ c ∈ n.times sc, ∀ q ∈ spread sc.lengths (n.state.now :: n.held), (x < q ↔ c < q) ∧ (q < x ↔ q < c) :=
  around_cover (by simp [spread]) x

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

structure Sources (α : Type) where
  boundaries : List α
  model : List α

def Sources.all {α : Type} [BEq α] (le : α → α → Bool) (s : Sources α) : List α :=
  ((s.boundaries ++ s.model).mergeSort le).eraseDups

def Sources.of {α : Type} [BEq α] (le : α → α → Bool) (b m : List α) : Sources α :=
  ⟨(b.mergeSort le).eraseDups, (m.mergeSort le).eraseDups⟩

def strLe (a b : Str) : Bool := decide (a.1 ≤ b.1)

def Tries.limitsOf (sc : Tries) (kind : DeclKind) (name : String) : List (Place × Limit) :=
  match sc.limits.find? fun (k, n, _) => k == kind && n == name with
  | some (_, _, ls) => ls
  | none => []

-- No value set gives no value of its own: the empty list is the meaning, as `tazuna.values` says.
set_option linter.tazuna.silentDefault false in
def intSources (vs : Option ValuesV) (ls : List (Place × Limit)) (p : Place) : Sources Int :=
  Sources.of (· ≤ ·) ((ls.filter (·.1 == p)).flatMap (·.2.ints)) ((vs.map (·.ints)).getD [])

-- No value set gives no value of its own: the empty list is the meaning, as `tazuna.values` says.
set_option linter.tazuna.silentDefault false in
def strSources (vs : Option ValuesV) (ls : List (Place × Limit)) (p : Place) : Sources Str :=
  Sources.of strLe ((ls.filter (·.1 == p)).flatMap (·.2.strs)) ((vs.map (·.strings)).getD [])

-- No value set gives no value of its own: the empty list is the meaning, as `tazuna.values` says.
set_option linter.tazuna.silentDefault false in
def dateSources (vs : Option ValuesV) : Sources Int := Sources.of (· ≤ ·) [] ((vs.map (·.dates)).getD [])

-- A kind with no value set tries no anonymous outside id: the zero is the meaning, as `tazuna.values` says.
set_option linter.tazuna.silentDefault false in
def domainOf (sc : Tries) (n : Node v) (times : List Int) (kind : DeclKind) (owner : Option String) (name : String) :
    Domain :=
  let vs := valuesOf v sc.scope kind owner name
  let ls := sc.limitsOf kind name
  { ints := fun p => (intSources vs ls p).all (· ≤ ·), strs := fun p => (strSources vs ls p).all strLe,
    dates := fun _ => (dateSources vs).all (· ≤ ·),
    ids := n.ids sc ((vs.map (·.outsideIds)).getD 0), instants := times, items := sc.scope.itemsAtMost.toNat }

def requestKindOf : Option Ty → DeclKind
  | some _ => .externalCommand
  | none => .externalQuery

def Place.root : Place → String
  | .caller => "caller"
  | .input | .field .. => "input"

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
    List (Alt Ty) → List (List String × Place × Leaf)
  | [] => []
  | ⟨_, fs, _⟩ :: vs => leafPathss T path p (some i) j 0 fs ++ leafPathsAlts T path p i (j + 1) vs
end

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
def instantsMaxAlt : List (Alt Ty) → Instants
  | [] => .zero
  | ⟨_, ts, _⟩ :: vs => (instantsSum ts).max (instantsMaxAlt vs)
end

def inputTys (v : ServiceV) : List (DeclKind × Option String × String × InputKind × List (Place × Ty)) :=
  (v.commands.filter (hasOutside ·.callers)).map (fun x =>
      (.command, none, x.name, .command x.name none, [(.caller, v.caller), (.input, x.input)])) ++
    (v.queries.filter (hasOutside ·.callers)).map (fun q =>
      (.query, none, q.name, .query q.name none, [(.caller, v.caller), (.input, q.input)])) ++
    dedupBy (fun a b => a.1 == b.1 && a.2.1 == b.2.1 && a.2.2.1 == b.2.2.1) ((shapes v).map fun sh =>
      (requestKindOf sh.rejection, some sh.external, sh.name, .answer sh.external sh.name none,
        [(.input, answerTy sh.output sh.rejection)])) ++
    v.subscriptions.map fun sb => (.source, sb.source, sb.name, .event sb.source sb.name none, [(.input, sb.event)])

inductive FieldValues where
  | ints (path : String) (s : Sources Int)
  | strs (path : String) (s : Sources Str)
  | dates (path : String) (s : Sources Int)

def fieldValues (vs : Option ValuesV) (ls : List (Place × Limit)) : String × Place × Leaf →
    Option FieldValues
  | (path, p, .int) => some (.ints path (intSources vs ls p))
  | (path, p, .string) => some (.strs path (strSources vs ls p))
  | (path, _, .date) => some (.dates path (dateSources vs))
  | (_, _, .id) => none

def FieldValues.empty : FieldValues → Bool
  | .ints _ s | .dates _ s => (s.all (· ≤ ·)).isEmpty
  | .strs _ s => (s.all strLe).isEmpty

-- A kind with no value set tries no anonymous outside id: the zero is the meaning, as `tazuna.values` says.
set_option linter.tazuna.silentDefault false in
def kindValues (T : List TypeDecl) (sc : Tries) (v : ServiceV) : List (InputKind × List FieldValues × Nat) :=
  let rows : List (String × InputKind × List FieldValues × Nat) := (inputTys v).map fun (kind, owner, name, k, roots) =>
    let vs := valuesOf v sc.scope kind owner name
    (kind.named owner name, k, (fieldsOf T roots).filterMap (fieldValues vs (sc.limitsOf kind name)),
      (vs.map (·.outsideIds)).getD 0)
  (rows.mergeSort fun a b => decide (a.1 ≤ b.1)).map (·.2)

-- A kind with no value set tries no anonymous outside id: the zero is the meaning, as `tazuna.values` says.
set_option linter.tazuna.silentDefault false in
def untried (T : List TypeDecl) (sc : Tries) (v : ServiceV) : List (InputKind × List (String × Leaf)) :=
  (inputTys v).filterMap fun (kind, owner, name, k, roots) =>
    let vs := valuesOf v sc.scope kind owner name
    let ls := sc.limitsOf kind name
    let anon := ((vs.map (·.outsideIds)).getD 0) > 0
    match (fieldsOf T roots).filterMap fun f => match f, fieldValues vs ls f with
      | (path, _, l), some fv => if fv.empty then some (path, l) else none
      | (path, _, l), none => if anon then none else some (path, l) with
    | [] => none
    | ms => some (k, ms)

def stepFuns (v : ServiceV) : List AnyClosure :=
  rootFuns { v with responses := [] } ++
    v.responses.flatMap fun (⟨_name, after, then_, _within, _deadline⟩ : ResponseV v.records v.event) =>
      [after.any, then_.any]

def keptTys (v : ServiceV) : List Ty :=
  v.records :: pendingEntry (shapes v) :: v.machines.flatMap (fun m => [m.key, m.state]) ++
    if v.responses.isEmpty then [] else [v.event]

def timeUses (v : ServiceV) : List Ir.TimeUse :=
  TimeUse.ofUses ((stepFuns v).flatMap fun r => r.2.uses fun D e => e.primUses D.consts Prim.computesTime) ++
    (if (inputTys v).any (fun (_, _, _, _, tys) => instantsSum (tys.map (·.2)) == .many) then [.inputTimes] else []) ++
    if instantsSum (keptTys v) != .zero then [.keptTimes] else []

def judgesUnmet (v : ServiceV) : Bool := (timeUses v).isEmpty

def requestKind {e : Ty} (r : RequestV e) : DeclKind := requestKindOf r.rejection

def clockLines (n : Node v) (t : Int) : List (Input v) :=
  .clock t none :: (List.finRange v.machines.length).flatMap fun j =>
    ((n.state.machines.get j).filter (dueAt n.state.records t)).map fun i => .clock t (some ⟨j, i.key⟩)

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

def watchStep (resp : ResponseV v.records v.event) (m : Moment v.event) (trs : List (v.event.den0 × Int)) :
    Bool × List (v.event.den0 × Int) :=
  let late := trs.any fun (_, t) => decide (m.time > t + (resp.withinNat : Int))
  let kept := trs.filter fun (ev, t) => !decide (m.time > t + (resp.withinNat : Int)) && !resp.answers ev m
  let opened := (m.events.filter fun ev => resp.opens ev && !resp.answers ev m).map (·, m.time)
  (late, kept ++ opened)

structure Move (v : ServiceV) where
  result : Result v
  broken : List Nat
  next : Option (Node v)

def watchNext (n : Node v) (r : Result v) : List Nat × List (List (v.event.den0 × Int)) :=
  let steps := (v.responses.zip n.watch).map fun (resp, trs) => watchStep resp r.moment trs
  ((steps.zipIdx.filter (·.1.1)).map (·.2), steps.map (·.2))

def shownNext (n : Node v) (r : Result v) : List IdV :=
  sortIds ((n.shown ++ (r.shownIds T).filter (!IdV.isNamed ·)).filter (stateLeaves idLeaf r.state).contains)

def moveOf (n : Node v) (r : Result v) : Move v :=
  let wn := watchNext n r
  ⟨r, wn.1, match r.outcome with
    | .halted (.fault _) => none
    | _ => if w.state r.state then some ⟨r.state, shownNext T n r, wn.2⟩ else none⟩

def move (n : Node v) (x : Input v) : Move v := moveOf T w n (step T v n.state x)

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

def Node.ctrs (n : Node v) : List Nat :=
  stateLeaves ctrLeaf n.state ++ n.watch.flatMap (fun trs => trs.flatMap fun (ev, _) => leavesIn ctrLeaf v.event ev) ++
    n.shown.flatMap (leavesIn ctrLeaf .id)

def Node.counterRen (n : Node v) : Nat → Nat := renameBelow (belowOf n.ctrs n.state.fresh) n.state.fresh

def Node.wireRen (n : Node v) : Nat → Nat :=
  renameBelow (belowOf (n.state.pending.map (·.id)) n.state.nextId) n.state.nextId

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

structure Hit (v : ServiceV) where
  depth : Nat
  node : Nat
  input : Input v

inductive Stopped where
  | exhausted
  | exploreStates
  | exploreDepth
  deriving DecidableEq

def Stopped.name : Stopped → String
  | exhausted => "exhausted"
  | exploreStates => "exploreStates"
  | exploreDepth => "exploreDepth"

structure Coverage where
  depth : Nat
  stopped : Stopped
  levels : List Nat
  transitions : Nat

structure Found (v : ServiceV) where
  nodes : Array (Node v × Nat × Option (Input v))
  classes : List (BehaviorTarget × Hit v)
  faults : List (Fault × Hit v)
  responses : List (Nat × Hit v)
  commutes : List (Nat × Hit v)
  pairs : Std.HashMap (InputKind × InputKind) (Nat × Input v)
  coverage : Coverage

partial def Found.path (f : Found v) (i : Nat) : List (Input v) :=
  match f.nodes[i]? with
  | some (_, p, some x) => f.path p ++ [x]
  | _ => []

def Found.hitPath (f : Found v) (h : Hit v) : List (Input v) := f.path h.node ++ [h.input]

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

abbrev Hits (κ : Type) (v : ServiceV) := Array (κ × Hit v)

def Hits.has {κ : Type} [BEq κ] (hs : Hits κ v) (c : κ) : Bool := hs.any (·.1 == c)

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

def addHit {κ : Type} [BEq κ] (hit : Hit v) (hs : Hits κ v) (c : κ) : Hits κ v :=
  if hs.has c then hs else hs.push (c, hit)

def keep (cap i : Nat) (x : Input v) (st : BfsState v) :
    Option (Node v × ErlangTerm) → Array (Node v × Nat × Option (Input v)) × Std.HashSet ErlangTerm × Bool
  | some (n', key) =>
    if st.full || st.seen.contains key then (st.nodes, st.seen, st.full)
    else if st.nodes.size ≥ cap then (st.nodes, st.seen, true)
    else (st.nodes.push (n', i, some x), st.seen.insert key, false)
  | none => (st.nodes, st.seen, st.full)

-- A key or node with no entry has seen no kind yet: the empty list is the meaning.
set_option linter.tazuna.silentDefault false in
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

def level (T : List TypeDecl) (w : Written) (checks : List (Ir.OwnKey × Ir.OwnKey)) (sc : Tries) (cap k : Nat) (st : BfsState v) (lo hi : Nat) : BfsState v :=
  (List.range' lo (hi - lo)).foldl (fun st i => match st.nodes[i]? with
    | some (n, _, _) =>
      let nk := n.key
      (inputsOf sc n).foldl (visit T w checks cap k i n nk) st
    | none => st) st

structure Levels (v : ServiceV) where
  st : BfsState v
  sizes : Array Nat
  covered : Nat
  stopped : Stopped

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

def BfsState.init (v : ServiceV) (w : Written) : BfsState v :=
  let within := w.state (State.init v)
  { nodes := if within then #[(Node.init v, 0, none)] else #[],
    seen := if within then ({} : Std.HashSet ErlangTerm).insert (Node.init v).key else {}, classes := #[],
    faults := #[], responses := #[], commutes := #[], full := false, transitions := 0, pairIn := {},
    pairOut := {} }

-- A node's key with no entry was reached by no accepted input yet: the empty list is the meaning.
set_option linter.tazuna.silentDefault false in
def kindPairs (st : BfsState v) : Std.HashMap (InputKind × InputKind) (Nat × Input v) :=
  (List.range st.nodes.size).foldl (fun acc j => match st.nodes[j]? with
    | some (n, _, _) =>
      let nk := n.key
      (st.pairIn.getD nk []).foldl (fun acc (a, i, x) => (st.pairOut.getD nk []).foldl (fun acc b => match acc.get? (a, b) with
        | some (i', _) => if i' ≤ i then acc else acc.insert (a, b) (i, x)
        | none => acc.insert (a, b) (i, x)) acc) acc
    | none => acc) {}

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
