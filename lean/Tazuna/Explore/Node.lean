import Tazuna.Explore.Leaves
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

/-- The values in the order `le`, each once. -/
def sortOnce {α : Type} [BEq α] (le : α → α → Bool) (xs : List α) : List α :=
  (xs.mergeSort le).foldr (fun x rest => if rest.head? == some x then rest else x :: rest) []

#guard sortOnce (· ≤ ·) [3, 1, 2, 1, 3, 3] == [1, 2, 3]

def sortIds (xs : List IdV) : List IdV := sortOnce IdV.le xs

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
  /-- Made once, where an input that carries a time is tried. -/
  instants : Thunk (List Int)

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

def around (points : List Int) : List Int := sortOnce (· ≤ ·) (points.flatMap fun t => [t - 1, t, t + 1])

def Tries.lengths (sc : Tries T) : List Int := sc.spans ++ sc.scope.advances

def Node.times (sc : Tries T) (n : Node v) : List Int := around (spread sc.lengths (n.state.now :: n.held))

def Node.clockTimes (sc : Tries T) (n : Node v) : List Int :=
  let now := n.state.now
  sortOnce (· ≤ ·) ((around (now :: sc.scope.advances.map (now + ·) ++ spread sc.lengths n.held)).map (max now))

def Node.drawn (sc : Tries T) (n : Node v) : Drawn :=
  ⟨n.shown, sortIds ((stateLeaves idLeaf n.state).filter IdV.isNamed), .mk fun _ => n.times sc⟩

structure ValuePool (α : Type) where
  boundaries : List α
  model : List α

def ValuePool.all {α : Type} [BEq α] (le : α → α → Bool) (s : ValuePool α) : List α :=
  sortOnce le (s.boundaries ++ s.model)

def ValuePool.of {α : Type} [BEq α] (le : α → α → Bool) (b m : List α) : ValuePool α :=
  ⟨sortOnce le b, sortOnce le m⟩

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

/-- Whether a value of the type with this outermost constructor is of the kind that `variant` names (`kindVariant`). -/
def ofVariant (T : TypeTable) (t : Ty) (variant : Option String) (constructor : Option String) : Bool :=
  (if (variantsOf T t).length ≥ 2 then constructor else none) == variant

/-- The inputs of the kind that a run may take at the node, where `d` is drawn at the node. -/
def inputsOfKind (sc : Tries T) (n : Node v) (d : Drawn) : InputKind → Choices (Input v)
  | .command name variant =>
    let commands := v.commands
    .all <| (List.finRange commands.length).map fun i =>
      let c := commands.get i
      if c.name != name then .empty else
        let dom := domainOf v sc d .command none name
        (cands dom .caller v.caller).times (.command i) (cands dom .payload c.payload (ofVariant T c.payload variant))
  | .query name variant =>
    let queries := v.queries
    .all <| (List.finRange queries.length).map fun i =>
      let q := queries.get i
      if q.name != name then .empty else
        let dom := domainOf v sc d .query none name
        (cands dom .caller v.caller).times (.query i) (cands dom .payload q.payload (ofVariant T q.payload variant))
  | .response external name variant => .all <| n.state.pending.map fun p =>
    if p.external != external || p.request.name != name then .empty else
      let t := responseTy p.request.result p.request.rejection
      let dom := domainOf v sc d (requestKindOf p.request.rejection) (some external) name
      (cands dom .payload t (ofVariant T t variant)).map fun x => .response p.id ⟨t, x⟩
  | .event owner name variant =>
    let subscriptions := v.subscriptions
    .all <| (List.finRange subscriptions.length).map fun i =>
      let sb := subscriptions.get i
      if sb.declaredBy != owner || sb.name != name then .empty else
        (cands (domainOf v sc d .topic (some owner) name) .payload sb.event (ofVariant T sb.event variant)).map (.event i)
  | .clock => .ofList ((n.clockTimes sc).map fun t => .clock (t - n.state.now).toNat)
  | .timer name => .ofList <| (List.finRange v.machines.length).flatMap fun j =>
    if (v.machines.get j).name != name then [] else
      ((n.state.machines.get j).filter (dueAt n.state.data n.state.now)).map fun i => .timer ⟨j, i.key⟩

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
  /-- The deadlines the step leaves an event late for, by name. -/
  late : List String
  next : Option (Node v)

def watchNext (n : Node v) (r : Stepped v) : List String × List (List (v.event.den0 T × Int)) :=
  let steps := (v.deadlines.zip n.watch).map fun (deadline, trs) => (deadline.name, watchStep deadline r.moment trs)
  ((steps.filter (·.2.1)).map (·.1), steps.map (·.2.2))

def shownNext (n : Node v) (x : Input v) (r : Stepped v) : List IdV :=
  sortIds ((n.shown ++ (r.shownIds x).filter (!IdV.isNamed ·)).filter (stateLeaves idLeaf r.state).contains)

def moveOf (n : Node v) (x : Input v) (r : Stepped v) : Move v :=
  let wn := watchNext n r
  ⟨r, wn.1, match r.outcome with
    | .halted (.fault _) => none
    | .halted (.notEnabled _) => some n
    -- Such a step changes no data, machine or request, so only an id it is the first to show is looked for in the state.
    | .halted _ =>
      let known := (r.shownIds x).all fun id => IdV.isNamed id || n.shown.contains id
      some { n with state := r.state, shown := if known then n.shown else shownNext n x r }
    | .accepted => if w.state r.state then some ⟨r.state, shownNext n x r, wn.2⟩ else none⟩

def move [Runnable v] (n : Node v) (x : Input v) : Move v := moveOf w n x (step v n.state x)

end

end Tazuna.Explore
