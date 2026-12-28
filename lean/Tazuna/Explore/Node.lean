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

/-- The calls of command `i` with the callers and payloads tried where `d` is drawn. -/
def commandInputs (v : ServiceV T) (sc : Tries T) (d : Drawn) (i : Fin v.commands.length) : List (Input v) :=
  let dom := domainOf v sc d .command none (v.commands.get i).name
  (cands dom .caller v.caller).flatMap fun c => (cands dom .payload (v.commands.get i).payload).map (.command i c ·)

def queryInputs (v : ServiceV T) (sc : Tries T) (d : Drawn) (i : Fin v.queries.length) : List (Input v) :=
  let dom := domainOf v sc d .query none (v.queries.get i).name
  (cands dom .caller v.caller).flatMap fun c => (cands dom .payload (v.queries.get i).payload).map (.query i c ·)

def asked (v : ServiceV T) (sc : Tries T) (d : Drawn) : List (Input v) :=
  (List.finRange v.commands.length).flatMap (commandInputs v sc d) ++
    (List.finRange v.queries.length).flatMap (queryInputs v sc d)

def responseInputs (sc : Tries T) (d : Drawn) (p : Pending T v.event) : List (Input v) :=
  let t := responseTy p.request.result p.request.rejection
  (cands (domainOf v sc d (requestKind p.request) (some p.external) p.request.name) .payload t).map fun x =>
    .response p.id ⟨t, x⟩

def eventInputs (v : ServiceV T) (sc : Tries T) (d : Drawn) (i : Fin v.subscriptions.length) : List (Input v) :=
  (cands (domainOf v sc d .topic (some (v.subscriptions.get i).declaredBy) (v.subscriptions.get i).name) .payload
    (v.subscriptions.get i).event).map (.event i ·)

def clockLines (sc : Tries T) (n : Node v) : List (Input v) :=
  (n.clockTimes sc).map fun t => .clock (t - n.state.now).toNat

def arriving (sc : Tries T) (n : Node v) (d : Drawn) : List (Input v) :=
  n.state.pending.flatMap (responseInputs sc d) ++ (List.finRange v.subscriptions.length).flatMap (eventInputs v sc d) ++
    clockLines sc n ++ timerLines n

def inputsOf (sc : Tries T) (n : Node v) : List (Input v) := asked v sc (n.drawn sc) ++ arriving sc n (n.drawn sc)

/-- The inputs of `inputsOf` that are of the kind, where `d` is drawn at the node. Only the inputs of the declarations the
kind names are listed. -/
def inputsOfKind (sc : Tries T) (n : Node v) (d : Drawn) (kind : InputKind) : List (Input v) :=
  let inputs := match kind with
    | .command name _ => ((List.finRange _).filter fun i => (v.commands.get i).name == name).flatMap (commandInputs v sc d)
    | .query name _ => ((List.finRange _).filter fun i => (v.queries.get i).name == name).flatMap (queryInputs v sc d)
    | .response external name _ =>
      (n.state.pending.filter fun (p : Pending T v.event) => p.external == external && p.request.name == name).flatMap (responseInputs sc d)
    | .event owner name _ => ((List.finRange _).filter fun i =>
        (v.subscriptions.get i).declaredBy == owner && (v.subscriptions.get i).name == name).flatMap (eventInputs v sc d)
    | .clock => clockLines sc n
    | .timer _ => timerLines n
  inputs.filter (inputKind v n.state · == some kind)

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

end Tazuna.Explore
