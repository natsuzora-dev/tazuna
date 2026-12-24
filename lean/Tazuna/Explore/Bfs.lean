import Tazuna.Explore.Key
import Tazuna.Semantics.Bounded
import Tazuna.Explore.Boundary
import Tazuna.Explore.Times
import Tazuna.Ir.Literal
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

def sortIds (xs : List IdV) : List IdV := (xs.mergeSort IdV.le).eraseDups

structure Tries (T : Signatures) where
  scope : ScopeV T Nat
  named : List Str
  spans : List Int
  limits : List (DeclKind × String × List (Place × Limit))

def valuesOf (v : ServiceV T) (sc : ScopeV T Nat) (kind : DeclKind) (owner : Option String) (name : String) : ValuesV Nat :=
  match sc.valuesExcept.find? fun vs => vs.input.kind == kind && vs.owner v == owner && vs.input.name == name with
  | some vs => vs.values
  | none => sc.values

def IdV.isNamed : IdV → Bool
  | .named _ => true
  | .fresh .. => false

def anonNames (named : List Str) (count : Nat) : List Str :=
  let rec go : Nat → Nat → Nat → List Str
    | 0, _, _ | _, 0, _ => []
    | fuel + 1, n + 1, k =>
      if named.contains (Ir.nameStr k) then go fuel (n + 1) (k + 1) else Ir.nameStr k :: go fuel n (k + 1)
  go (count + named.length) count 0

/-- What the values tried at a node are drawn from, but for the model's: the ids shown so far, the named ids its state
holds, and the instants. -/
structure Drawn where
  shown : List IdV
  named : List IdV
  instants : List Int
deriving DecidableEq, Hashable

def Drawn.ids (sc : Tries T) (d : Drawn) (count : Nat) : List IdV :=
  d.shown ++ sortIds (d.named ++ (sc.named ++ anonNames sc.named count).map .named)

def Node.held (n : Node v) : List Int :=
  let s := n.state
  let timers := s.machines.toSigma.flatMap fun ⟨_, insts⟩ => insts.1.filterMap fun i =>
    (timerOf s.data i).map (·.1)
  let bounds := s.machines.toSigma.flatMap fun ⟨m, insts⟩ => match m.bound with
    | some b => insts.1.filterMap fun i => (timerOf s.data i).map (·.1 + b)
    | none => []
  let dues := (v.deadlines.zip n.watch).flatMap fun (deadline, trs) => trs.map fun (_, t) => t + (deadline.within : Int)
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

def Tries.lengths (sc : Tries T) : List Int := sc.spans ++ sc.scope.advances

def Node.times (sc : Tries T) (n : Node v) : List Int := around (spread sc.lengths (n.state.now :: n.held))

def Node.clockTimes (sc : Tries T) (n : Node v) : List Int :=
  let now := n.state.now
  (((around (now :: sc.scope.advances.map (now + ·) ++ spread sc.lengths n.held)).map (max now)).mergeSort
    (· ≤ ·)).eraseDups

def Node.drawn (sc : Tries T) (n : Node v) : Drawn :=
  ⟨n.shown, sortIds ((stateLeaves idLeaf n.state).filter IdV.isNamed), n.times sc⟩

theorem times_cover (sc : Tries T) (n : Node v) (x : Int) :
    ∃ c ∈ n.times sc, ∀ q ∈ spread sc.lengths (n.state.now :: n.held), (x < q ↔ c < q) ∧ (q < x ↔ q < c) :=
  around_cover (by simp [spread]) x

theorem clockTimes_cover (sc : Tries T) (n : Node v) {x : Int} (hx : n.state.now ≤ x) :
    ∃ c ∈ n.clockTimes sc, ∀ q ∈ n.state.now :: sc.scope.advances.map (n.state.now + ·) ++ spread sc.lengths n.held,
      (x < q ↔ c < q) ∧ (q < x ↔ q < c) := by
  obtain ⟨c, hc, h⟩ := around_cover (List.cons_ne_nil _ _) x
    (points := n.state.now :: sc.scope.advances.map (n.state.now + ·) ++ spread sc.lengths n.held)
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

structure ValuePool (α : Type) where
  boundaries : List α
  model : List α

def ValuePool.all {α : Type} [BEq α] (le : α → α → Bool) (s : ValuePool α) : List α :=
  ((s.boundaries ++ s.model).mergeSort le).eraseDups

def ValuePool.of {α : Type} [BEq α] (le : α → α → Bool) (b m : List α) : ValuePool α :=
  ⟨(b.mergeSort le).eraseDups, (m.mergeSort le).eraseDups⟩

def strLe (a b : Str) : Bool := decide (a.1 ≤ b.1)

def Tries.limitsOf (sc : Tries T) (kind : DeclKind) (name : String) : List (Place × Limit) :=
  match sc.limits.find? fun (k, n, _) => k == kind && n == name with
  | some (_, _, ls) => ls
  | none => []

def intPool (vs : ValuesV Nat) (ls : List (Place × Limit)) (p : Place) : ValuePool Int :=
  ValuePool.of (· ≤ ·) ((ls.filter (·.1 == p)).flatMap (·.2.ints)) vs.ints

def strPool (vs : ValuesV Nat) (ls : List (Place × Limit)) (p : Place) : ValuePool Str :=
  ValuePool.of strLe ((ls.filter (·.1 == p)).flatMap (·.2.strs)) vs.strings

def datePool (vs : ValuesV Nat) : ValuePool Int := ValuePool.of (· ≤ ·) [] vs.dates

def domainOf (v : ServiceV T) (sc : Tries T) (d : Drawn) (kind : DeclKind) (owner : Option String) (name : String) :
    Domain :=
  let vs := valuesOf v sc.scope kind owner name
  let ls := sc.limitsOf kind name
  { ints := fun p => (intPool vs ls p).all (· ≤ ·), strs := fun p => (strPool vs ls p).all strLe,
    dates := fun _ => (datePool vs).all (· ≤ ·),
    ids := d.ids sc vs.outsideIds, instants := d.instants, items := sc.scope.maxItems }

def requestKindOf : Option Ty → DeclKind
  | some _ => .externalCommand
  | none => .externalQuery

def Place.root : Place → String
  | .caller => "caller"
  | .payload | .field .. => "payload"

/-- The leaf paths of the types `ts` in turn, the `k`-th (counting from `k`) under `path` extended by the head of
`names` (each later type takes the rest), at the place `p.item decl k`, each type's paths by `f`. -/
def leafPathsIn (path : List String) (p : Place) (decl : Option TypeName) : (names : List String) → (k : Nat) →
    (ts : List Ty) → ((t : Ty) → t ∈ ts → List String → Place → List (List String × Place × Leaf)) →
    List (List String × Place × Leaf)
  | _, _, [], _ => []
  | names, k, t :: ts, f => f t List.mem_cons_self (path ++ names.take 1) (p.item decl k) ++
    leafPathsIn path p decl names.tail (k + 1) ts fun t' h => f t' (List.mem_cons_of_mem _ h)

def leafPaths (T : TypeTable) (path : List String) (p : Place) : Ty → List (List String × Place × Leaf)
  | .int | .span => [(path, p, .int)]
  | .str => [(path, p, .string)]
  | .point .day => [(path, p, .date)]
  | .id => [(path, p, .id)]
  | .list t | .bag t => leafPaths T path p t
  | .table k w => leafPaths T path p k ++ leafPaths T path p w
  | .tuple ts => leafPathsIn path p none [] 0 ts fun t _ path q => leafPaths T path q t
  | .adt i args => (TypeDecl.altsAt T i args).attach.flatMap fun ⟨a, _⟩ =>
    let names := match i with
      | .prelude _ => []
      | .declared _ => (wireKeys a.labels).map fun key =>
        if (TypeDecl.altsAt T i args).length > 1 then a.name ++ "." ++ key else key
    leafPathsIn path p (some i) names 0 a.tys fun t _ path q => leafPaths T path q t
  | .point .ms | .bool | .fn .. | .param _ | .dsl .. => []
termination_by t => t.size T

def fieldsOf (T : TypeTable) (roots : List (Place × Ty)) : List (String × Place × Leaf) :=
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

/-- How many instants a value of the type holds. -/
def instants (T : TypeTable) : Ty → Instants
  | .point .ms => .one
  | .list t | .bag t => if instants T t == .zero then .zero else .many
  | .table k w => if (instants T k).add (instants T w) == .zero then .zero else .many
  | .tuple ts => ts.attach.foldr (fun (⟨t, _⟩ : Subtype (· ∈ ts)) n => (instants T t).add n) Instants.zero
  | .adt i args => (TypeDecl.altsAt T i args).attach.foldr (fun (⟨a, _⟩ : Subtype (· ∈ TypeDecl.altsAt T i args)) n =>
      (a.tys.attach.foldr (fun (⟨t, _⟩ : Subtype (· ∈ a.tys)) m => (instants T t).add m) Instants.zero).max n) Instants.zero
  | .int | .span | .str | .point .day | .id | .bool | .fn .. | .param _ | .dsl .. => .zero
termination_by t => t.size T

/-- How many instants values of the types hold together. -/
def instantsSum (T : TypeTable) (ts : List Ty) : Instants := ts.foldr (fun t n => (instants T t).add n) .zero

def inputTys (v : ServiceV T) : List (DeclKind × Option String × String × InputKind × List (Place × Ty)) :=
  v.commands.map (fun x =>
      (.command, none, x.name, .command x.name none, [(.caller, v.caller), (.payload, x.payload)])) ++
    v.queries.map (fun q =>
      (.query, none, q.name, .query q.name none, [(.caller, v.caller), (.payload, q.payload)])) ++
    dedupBy (fun a b => a.1 == b.1 && a.2.1 == b.2.1 && a.2.2.1 == b.2.2.1) ((shapes v).map fun sh =>
      (requestKindOf sh.rejection, some sh.external, sh.name, .response sh.external sh.name none,
        [(.payload, responseTy sh.result sh.rejection)])) ++
    v.subscriptions.map fun sb =>
      (.topic, some sb.declaredBy, sb.name, .event sb.declaredBy sb.name none, [(.payload, sb.event)])

inductive FieldValues where
  | ints (path : String) (s : ValuePool Int)
  | strs (path : String) (s : ValuePool Str)
  | dates (path : String) (s : ValuePool Int)

def fieldValues (vs : ValuesV Nat) (ls : List (Place × Limit)) : String × Place × Leaf →
    Option FieldValues
  | (path, p, .int) => some (.ints path (intPool vs ls p))
  | (path, p, .string) => some (.strs path (strPool vs ls p))
  | (path, _, .date) => some (.dates path (datePool vs))
  | (_, _, .id) => none

def FieldValues.empty : FieldValues → Bool
  | .ints _ s | .dates _ s => (s.all (· ≤ ·)).isEmpty
  | .strs _ s => (s.all strLe).isEmpty

def kindValues (sc : Tries T) (v : ServiceV T) : List (InputKind × List FieldValues × Nat) :=
  let rows : List (String × InputKind × List FieldValues × Nat) := (inputTys v).map fun (kind, owner, name, k, roots) =>
    let vs := valuesOf v sc.scope kind owner name
    let fields := fieldsOf T roots
    let ids := if fields.any (fun f => match f.2.2 with | .id => true | _ => false) then vs.outsideIds else 0
    (kind.named owner name, k, fields.filterMap (fieldValues vs (sc.limitsOf kind name)), ids)
  (rows.mergeSort fun a b => decide (a.1 ≤ b.1)).map (·.2)

def untried (sc : Tries T) (v : ServiceV T) : List (InputKind × List (String × Leaf)) :=
  (inputTys v).filterMap fun (kind, owner, name, k, roots) =>
    let vs := valuesOf v sc.scope kind owner name
    let ls := sc.limitsOf kind name
    let anon := vs.outsideIds > 0
    match (fieldsOf T roots).filterMap fun f => match f, fieldValues vs ls f with
      | (path, _, l), some fv => if fv.empty then some (path, l) else none
      | (path, _, l), none => if anon then none else some (path, l) with
    | [] => none
    | ms => some (k, ms)

def exploreFuns (v : ServiceV T) : List (AnyClosure T) :=
  rootFuns { v with deadlines := [] } ++
    v.deadlines.flatMap fun (⟨_name, after, then_, _within, _at, _place⟩ : DeadlineV T Nat v.data v.event) =>
      [after.any, then_.any]

def keptTys (v : ServiceV T) : List Ty :=
  v.data :: pendingTys v ++ v.machines.flatMap (fun m => [m.key, m.state]) ++
    if v.deadlines.isEmpty then [] else [v.event]

def timeUses (v : ServiceV T) : List Ir.TimeUse :=
  let consts := T.code.consts
  let uses := T.code.reached fun e => e.primUses (·.2.row consts) Prim.computesTime
  TimeUse.ofUses ((exploreFuns v).flatMap (·.2.row uses)) ++
    (if (inputTys v).any (fun (_, _, _, _, tys) => instantsSum T (tys.map (·.2)) == .many) then [.inputTimes] else []) ++
    if instantsSum T (keptTys v) != .zero then [.keptTimes] else []

def requestKind {e : Ty} (r : ExternalRequestV T e) : DeclKind := requestKindOf r.rejection

def timerLines (n : Node v) : List (Input v) :=
  (List.finRange v.machines.length).flatMap fun j =>
    ((n.state.machines.get j).filter (dueAt n.state.data n.state.now)).map fun i => .timer ⟨j, i.key⟩

/-- The commands and queries tried where values are drawn from `d`. -/
def asked (v : ServiceV T) (sc : Tries T) (d : Drawn) : List (Input v) :=
  ((List.finRange v.commands.length).flatMap fun i =>
    let dom := domainOf v sc d .command none (v.commands.get i).name
    (cands dom .caller v.caller).flatMap fun c => (cands dom .payload (v.commands.get i).payload).map (.command i c ·)) ++
  (List.finRange v.queries.length).flatMap fun i =>
    let dom := domainOf v sc d .query none (v.queries.get i).name
    (cands dom .caller v.caller).flatMap fun c => (cands dom .payload (v.queries.get i).payload).map (.query i c ·)

/-- The other inputs tried at the node: responses, events, clock lines and timer lines. -/
def arriving (sc : Tries T) (n : Node v) (d : Drawn) : List (Input v) :=
  let responses := n.state.pending.flatMap fun p =>
    let t := responseTy p.request.result p.request.rejection
    (cands (domainOf v sc d (requestKind p.request) (some p.external) p.request.name) .payload t).map fun x =>
      .response p.id ⟨t, x⟩
  let events := (List.finRange v.subscriptions.length).flatMap fun i =>
    (cands (domainOf v sc d .topic (some (v.subscriptions.get i).declaredBy) (v.subscriptions.get i).name) .payload
      (v.subscriptions.get i).event).map (.event i ·)
  responses ++ events ++ (n.clockTimes sc).map (fun t => .clock (t - n.state.now).toNat) ++ timerLines n

def inputsOf (sc : Tries T) (n : Node v) : List (Input v) := asked v sc (n.drawn sc) ++ arriving sc n (n.drawn sc)

section
variable (w : Written)

def watchStep (deadline : DeadlineV T Nat v.data v.event) (m : Moment T v.event) (trs : List (v.event.den0 T × Int)) :
    Bool × List (v.event.den0 T × Int) :=
  let late := trs.any fun (_, t) => decide (m.time > t + (deadline.within : Int))
  let kept := trs.filter fun (ev, t) => !decide (m.time > t + (deadline.within : Int)) && !deadline.meets ev m
  let opened := (m.events.filter fun ev => deadline.opens ev && !deadline.meets ev m).map (·, m.time)
  (late, kept ++ opened)

structure Move (v : ServiceV T) where
  result : Stepped v
  broken : List Nat
  next : Option (Node v)

def watchNext (n : Node v) (r : Stepped v) : List Nat × List (List (v.event.den0 T × Int)) :=
  let steps := (v.deadlines.zip n.watch).map fun (deadline, trs) => watchStep deadline r.moment trs
  ((steps.zipIdx.filter (·.1.1)).map (·.2), steps.map (·.2))

def shownNext (n : Node v) (x : Input v) (r : Stepped v) : List IdV :=
  sortIds ((n.shown ++ (r.shownIds x).filter (!IdV.isNamed ·)).filter (stateLeaves idLeaf r.state).contains)

def moveOf (n : Node v) (x : Input v) (r : Stepped v) : Move v :=
  let wn := watchNext n r
  ⟨r, wn.1, match r.outcome with
    | .halted (.fault _) => none
    | .halted (.notEnabled _) => some n
    | _ => if w.state r.state then some ⟨r.state, shownNext n x r, wn.2⟩ else none⟩

def move [Runnable v] (n : Node v) (x : Input v) : Move v := moveOf w n x (step v n.state x)

end

def Node.ctrs (n : Node v) : List Nat :=
  stateLeaves ctrLeaf n.state ++ n.watch.flatMap (fun trs => trs.flatMap fun (ev, _) => leavesIn ctrLeaf v.event ev) ++
    n.shown.flatMap (leavesIn (T := T) ctrLeaf .id)

def Node.counterRen (n : Node v) : Nat → Nat := renameBelow (belowOf n.ctrs n.state.fresh) n.state.fresh

def Node.wireRen (n : Node v) : Nat → Nat :=
  renameBelow (belowOf (n.state.pending.map (·.id)) n.state.nextId) n.state.nextId

/-- The node's key. -/
def Node.key (n : Node v) : ErlangTerm :=
  let s := n.state
  let cs := belowOf n.ctrs s.fresh
  let ws := belowOf (s.pending.map (·.id)) s.nextId
  let σ := renameBelow cs s.fresh
  let ω := renameBelow ws s.nextId
  let δ := -s.now
  .tuple [.int cs.size, .int ws.size,
    Ty.canonBy σ δ v.data s.data,
    .list (s.machines.toSigma.map fun ⟨m, insts⟩ =>
      .list (insts.1.map fun i => .tuple [Ty.canonBy σ δ m.key i.key, Ty.canonBy σ δ m.state i.state])),
    .list (s.pending.map (pendingKey σ ω δ)),
    .list (n.shown.map (Ty.canonBy (T := T) σ δ .id)),
    .list (n.watch.map fun trs => .list (trs.map fun (ev, t) => .tuple [Ty.canonBy σ δ v.event ev, .int (t + δ)]))]

/-- The key with the renamings named, as the proofs read it. -/
theorem Node.key_eq (n : Node v) : n.key =
    let s := n.state
    let σ := n.counterRen
    let ω := n.wireRen
    let δ := -s.now
    .tuple [.int (belowOf n.ctrs s.fresh).size, .int (belowOf (s.pending.map (·.id)) s.nextId).size,
      Ty.canonBy σ δ v.data s.data,
      .list (s.machines.toSigma.map fun ⟨m, insts⟩ =>
        .list (insts.1.map fun i => .tuple [Ty.canonBy σ δ m.key i.key, Ty.canonBy σ δ m.state i.state])),
      .list (s.pending.map (pendingKey σ ω δ)),
      .list (n.shown.map (Ty.canonBy (T := T) σ δ .id)),
      .list (n.watch.map fun trs => .list (trs.map fun (ev, t) => .tuple [Ty.canonBy σ δ v.event ev, .int (t + δ)]))] :=
  rfl

def ErlangTerm.hash : ErlangTerm → UInt64
  | .int n => mixHash 1 (Hashable.hash n)
  | .atom s => mixHash 2 (Hashable.hash s)
  | .bin s => mixHash 3 (Hashable.hash s)
  | .tuple xs => xs.foldl (fun h x => mixHash h (ErlangTerm.hash x)) 4
  | .list xs => xs.foldl (fun h x => mixHash h (ErlangTerm.hash x)) 5
  | .map ks vs => vs.foldl (fun h x => mixHash h (ErlangTerm.hash x)) (ks.foldl (fun h x => mixHash h (ErlangTerm.hash x)) 6)

instance : Hashable ErlangTerm := ⟨ErlangTerm.hash⟩

/-- A node the search keeps: the inputs that reach it, last first, and its key, made once. -/
structure KeptNode (v : ServiceV T) where
  node : Node v
  path : List (Input v)
  key : ErlangTerm
  key_eq : key = node.key

def KeptNode.of (n : Node v) (path : List (Input v)) : KeptNode v := ⟨n, path, n.key, rfl⟩

/-- A node with its place among those the search keeps. -/
abbrev NodeAt (v : ServiceV T) := Nat × KeptNode v

structure Hit (v : ServiceV T) where
  depth : Nat
  /-- The inputs reaching the node the input was taken at, last first. -/
  path : List (Input v)
  input : Input v

/-- A step the search ran from the node at index `node`, with `Hit`'s `path` and `input`. -/
structure NodeStep (v : ServiceV T) where
  node : Nat
  path : List (Input v)
  input : Input v

/-- A step of the input kind `kind` that the service accepted into a node of another key. -/
structure KindStep (v : ServiceV T) where
  kind : InputKind
  step : NodeStep v

inductive Stopped where
  | exhausted
  | maxStates
  | maxDepth
  deriving DecidableEq

def Stopped.name : Stopped → String
  | exhausted => "exhausted"
  | maxStates => "maxStates"
  | maxDepth => "maxDepth"

structure Coverage where
  depth : Nat
  stopped : Stopped
  levels : List Nat
  stepsRun : Nat

structure Found (v : ServiceV T) where
  classes : List (BehaviorTarget × Hit v)
  faults : List (Fault × Hit v)
  deadlines : List (Nat × Hit v)
  pairs : Std.HashMap (InputKind × InputKind) (NodeStep v)
  coverage : Coverage

def Hit.run (h : Hit v) : List (Input v) := h.path.reverse ++ [h.input]

abbrev Hits (κ : Type) (v : ServiceV T) := Array (κ × Hit v)

def Hits.has {κ : Type} [BEq κ] (hs : Hits κ v) (c : κ) : Bool := hs.any (·.1 == c)

structure BfsState (v : ServiceV T) where
  nodes : Array (KeptNode v)
  seen : Std.HashSet ErlangTerm
  classes : Hits BehaviorTarget v
  faults : Hits Fault v
  deadlines : Hits Nat v
  full : Bool
  stepsRun : Nat
  pairIn : Std.HashMap ErlangTerm (List (KindStep v))
  pairOut : Std.HashMap ErlangTerm (List InputKind)

def addHit {κ : Type} [BEq κ] (hit : Hit v) (hs : Hits κ v) (c : κ) : Hits κ v :=
  if hs.has c then hs else hs.push (c, hit)

def keep (cap : Nat) (st : BfsState v) : Option (KeptNode v) → Array (KeptNode v) × Std.HashSet ErlangTerm × Bool
  | some n =>
    if st.full || st.seen.contains n.key then (st.nodes, st.seen, st.full)
    else if st.nodes.size ≥ cap then (st.nodes, st.seen, true)
    else (st.nodes.push n, st.seen.insert n.key, false)
  | none => (st.nodes, st.seen, st.full)

-- A key with no entry in a pair map has seen no kind yet.
set_option linter.tazuna.silentDefault false in
def kindsAt {κ α : Type} [BEq κ] [Hashable κ] (m : Std.HashMap κ (List α)) (key : κ) : List α := m.getD key []

/-- What a step did, as the search records it: the node it ran from, its input, its result, the deadlines it breaks, the
node it moves to, if any, and its kind. -/
structure Did (v : ServiceV T) where
  start : NodeAt v
  input : Input v
  result : Stepped v
  broken : List Nat
  next : Option (KeptNode v)
  kind : Option InputKind

def Did.of (start : NodeAt v) (x : Input v) (mv : Move v) : Did v :=
  ⟨start, x, mv.result, mv.broken, mv.next.map (.of · (x :: start.2.path)), inputKind v start.2.node.state x⟩

/-- The search's state with what a step did. A kind is noted at a key the search keeps a node of, as no other is ever run
from: once the search is full, a note at every other key would be a step to record. -/
def record (cap k : Nat) (st : BfsState v) (d : Did v) : BfsState v :=
  let hit : Hit v := ⟨k + 1, d.start.2.path, d.input⟩
  let nk := d.start.2.key
  let kept := keep cap st d.next
  { nodes := kept.1, seen := kept.2.1, classes := (classes v d.input d.result).foldl (addHit hit) st.classes,
    faults := match d.result.outcome with
      | .halted (.fault f) => addHit hit st.faults f
      | _ => st.faults
    deadlines := d.broken.foldl (addHit hit) st.deadlines,
    full := kept.2.2,
    stepsRun := st.stepsRun + 1
    pairIn := match d.kind, d.result.outcome, d.next with
      | some a, .accepted, some n =>
        let es := kindsAt st.pairIn n.key
        if es.any (·.kind == a) || n.key == nk || !kept.2.1.contains n.key then st.pairIn
        else st.pairIn.insert n.key (es ++ [⟨a, d.start.1, d.start.2.path, d.input⟩])
      | _, _, _ => st.pairIn
    pairOut := match d.kind with
      | some b =>
        let ks := kindsAt st.pairOut nk
        if !d.result.outcome.taken || ks.contains b then st.pairOut else st.pairOut.insert nk (ks ++ [b])
      | none => st.pairOut }

def visit [Runnable v] (w : Written) (cap k : Nat) (p : NodeAt v) (st : BfsState v) (x : Input v) : BfsState v :=
  record cap k st (.of p x (move w p.2.node x))

/-- The nodes kept from `lo` to before `hi`, with their places. -/
def nodesAt (st : BfsState v) (lo hi : Nat) : List (NodeAt v) :=
  (List.range' lo (hi - lo)).filterMap fun i => st.nodes[i]?.map (i, ·)

/-- Every input tried at the node, visited in turn. -/
def visits [Runnable v] (w : Written) (sc : Tries T) (cap k : Nat) (st : BfsState v) (p : NodeAt v) : BfsState v :=
  (inputsOf sc p.2.node).foldl (visit w cap k p) st

def level [Runnable v] (w : Written) (sc : Tries T) (cap k : Nat) (st : BfsState v) (lo hi : Nat) : BfsState v :=
  (nodesAt st lo hi).foldl (visits w sc cap k) st

structure Levels (v : ServiceV T) where
  st : BfsState v
  sizes : Array Nat
  covered : Nat
  stopped : Stopped

/-- The levels of the search from `k` on, where `run k st lo hi` runs the level of the nodes from `lo` to before `hi`. -/
def levels (run : Nat → BfsState v → Nat → Nat → BfsState v) (depth k : Nat) (st : BfsState v) (lo hi : Nat)
    (sizes : Array Nat) : Levels v :=
  if k < depth then
    if lo = hi then ⟨st, sizes, k, .exhausted⟩
    else
      let st' := run k st lo hi
      let sizes := sizes.push (st'.nodes.size - hi)
      if st'.full then ⟨st', sizes, k + 1, .maxStates⟩
      else levels run depth (k + 1) st' hi st'.nodes.size sizes
  else ⟨st, sizes, k, if lo = hi then .exhausted else .maxDepth⟩
termination_by depth - k

/-- The search's start: the initial state alone, which check keeps within the written bounds. -/
def BfsState.init (v : ServiceV T) : BfsState v :=
  { nodes := #[.of (Node.init v) []], seen := ({} : Std.HashSet ErlangTerm).insert (Node.init v).key, classes := #[],
    faults := #[], deadlines := #[], full := false, stepsRun := 0, pairIn := {},
    pairOut := {} }

def kindPairs (st : BfsState v) : Std.HashMap (InputKind × InputKind) (NodeStep v) :=
  (List.range st.nodes.size).foldl (fun acc j => match st.nodes[j]? with
    | some n => (kindsAt st.pairIn n.key).foldl (fun acc e => (kindsAt st.pairOut n.key).foldl (fun acc b => match acc.get? (e.kind, b) with
        | some s => if s.node ≤ e.step.node then acc else acc.insert (e.kind, b) e.step
        | none => acc.insert (e.kind, b) e.step) acc) acc
    | none => acc) {}

def foundOf (l : Levels v) : Found v :=
  { classes := l.st.classes.toList
    faults := l.st.faults.toList
    deadlines := l.st.deadlines.toList.mergeSort fun a b => a.1 ≤ b.1
    pairs := kindPairs l.st
    coverage := { depth := l.covered, stopped := l.stopped, levels := l.sizes.toList, stepsRun := l.st.stepsRun } }

/-- The search from the initial state, whose levels `run` runs. -/
def search (v : ServiceV T) (run : Nat → BfsState v → Nat → Nat → BfsState v) (depth : Nat) : Levels v :=
  let st0 := BfsState.init v
  levels run depth 0 st0 0 st0.nodes.size #[st0.nodes.size]

def bfs (v : ServiceV T) [Runnable v] (w : Written) (sc : Tries T) (depth cap : Nat) : Found v :=
  foundOf (search v (level w sc cap) depth)

end Tazuna.Explore
