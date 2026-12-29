import Tazuna.Semantics.Eval
import Tazuna.Semantics.Order
import Tazuna.Semantics.TyPredicates
import Tazuna.Enum

namespace Tazuna.Ir

variable {T : Signatures}

inductive Illegal where
  /-- Two names a line or a file names things by are one within their scope: the spec's services and externals; all
  that one service declares, of any kind (its commands, queries, topics, machines, reactions and deadlines), or one
  external's declarations; one list of rules (a service's or a machine's invariants, a command's or an own command's
  ensures, the validates of a command, a query, an own command or an own query); or the labels of the `fresh` calls
  one command or own command reaches, each written in one call.
  A service's subscriptions name each topic once. A line names what it asks or reports by these names, so each must
  pick one. -/
  | duplicateName
  /-- Two variants of one custom type differ only by ASCII case. A trace's file path holds a variant's name, and a
  file system that folds case, as macOS and Windows do by default, would hold two files as one. -/
  | caseName
  /-- A name the spec gives is not a lower-case ASCII letter followed by lower-case ASCII letters, digits and `_`: a
  service's, an external's or a rule's name, or a `fresh` label; a machine, a reaction and a deadline take their
  function's name, which Gleam holds to these characters. A target's id and its file path hold these names as
  written, parted by `.` and `/`. -/
  | nameCharacters
  /-- An `outside_id` or `fresh` call takes a name that is no string literal: check, prove and explore see which id or
  label a name is without running the spec. -/
  | nameNotLiteral
  /-- A `command`, `query`, `own_command`, `own_query`, `topic`, `external_command`, `external_query`, `machine`,
  `reaction` or `deadline` call is not the whole body of a function without parameters. Such a function is what the call makes: its name is that one's
  name, so the spec names each once, where it defines it. -/
  | notFunctionBody
  /-- Two services or externals list one handle. A handle belongs to the one that lists it, and a request or a
  subscription that names the handle goes to that one. -/
  | duplicateDeclaration
  /-- A subscription names a topic that no service or external lists. -/
  | unknownTopic
  /-- The program makes a request it may not make: an external command or query that no external lists, or a
  service's request of a command or query of its own that the service does not list. -/
  | unknownHandle
  /-- A type that crosses the wire, the data type or a machine's state type holds a function or a `Fresh`:
  each value of it is a plain value, which a line or the durable state writes down. -/
  | notPlain
  /-- A table inside the stored state, a type that crosses the wire, a machine's key, or what a kept function whose
  result holds no structure value captures, has a key that holds a list, bag, table, function or type parameter: an entry is
  found by comparing keys, which the solver does only on keys that hold none of these. -/
  | tableKey
  /-- A machine's instance key type has no order the solver can encode: the order of the keys decides which instance
  reacts, starts and fires first. A key is an Int, String, Date, Id or Bool, an enumeration, or a tuple or one-variant
  record of these. -/
  | machineKey
  /-- A command's or external command's rejection type is neither a custom type nor Never: a rejection names its
  reason in a type of the spec's own, and Never says the command never rejects. -/
  | rejectionType
  /-- A machine's `instances` gives a key at the initial data: an instance starts only when an event is applied. -/
  | initialInstances
  /-- The initial state breaks an invariant of the service. Every run starts there, so the spec contradicts itself
  before any input, and no verdict on a run would mean anything. -/
  | initialInvariant
  /-- A value the spec writes that a run takes as a state or an input holds more items than the bounds the model writes give
  it: the initial data, a machine's `initial`, or a caller a command or a query lists. prove and explore speak only of states
  and inputs within the bounds: of no run that starts from such data, of no step that starts such an instance, and of no
  request such a caller makes. -/
  | pastBounds
  /-- A number the spec or a model writes is below its least value: in the spec, the service's `cascade_limit`, a machine's
  `late_by_at_most` and a deadline's `within` below 0; in a model, the `resource_limit` and `try_limit` below 1, and in a scope `bounds`'
  `max_items`, a `bound`'s `max_items`, and the `outside_ids` of a `values` below 0, and
  each of explore's `advances` below 1. A bound of no slots, a due time before its trigger or an
  advance back in time means nothing, and an advance of no time or a limit of no work
  would read as a verdict. -/
  | minimum
  /-- A model gives a service of the spec no scope or more than one, or gives a scope to a service the spec does not
  have: none of that name, or one of that name with another data type. -/
  | scopePerService
  /-- A setting of a scope names what its service does not have: a `values_for` names no input kind of the service, or
  an `instances_bound` names no machine of it. -/
  | notInService
  /-- One scope holds two `values_for` of one input kind or two bounds of one collection. -/
  | duplicateSetting
  /-- A `bound`'s function is not `fn(d) { d.field }` for a field of the data, or the field is no table, bag or list. -/
  | boundField
  /-- A model leaves an input kind of a service with a field that explore puts no value in. -/
  | valuesMissing
deriving Repr, DecidableEq

namespace Illegal

enum_table Illegal

/-- Whether the rule is a model's: its line names the model. -/
def ofModel : Illegal → Bool
  | .pastBounds | .scopePerService | .notInService | .duplicateSetting | .boundField | .valuesMissing => true
  | _ => false

end Illegal

/-- The least value a number the spec or a model writes may take. -/
inductive Floor where
  | zero
  | one

def Floor.int : Floor → Int
  | .zero => 0
  | .one => 1

/-- A number the spec or a model writes, with the construct that writes it and the name the DSL gives it. -/
structure FlooredNumber where
  ref : NodeRef
  name : String
  value : Int
  floor : Floor

def FlooredNumber.least (r : FlooredNumber) : Int := r.floor.int

/-- What a name is one of within, for `Illegal.duplicateName`. -/
inductive NameScope where
  /-- The spec: its services and externals. -/
  | spec
  /-- One service: all it declares, of any kind, and the topics it subscribes to. -/
  | service
  /-- One external: its declarations. -/
  | external
  /-- One list of rules: a service's or a machine's invariants, a command's or an own command's ensures, or the
  validates of a command, a query, an own command or an own query. -/
  | ruleList
  /-- One command or own command: the labels of the `fresh` calls it reaches. -/
  | command
deriving DecidableEq, Repr

ctor_names NameScope

/-- The call whose name `Illegal.nameNotLiteral` is about. -/
inductive NamedBy where
  | outsideId | fresh
deriving DecidableEq, Repr

ctor_names NamedBy

/-- What a type, or a value past the bounds, is in the spec, for `Illegal.notPlain`, `Illegal.tableKey` and
`Illegal.pastBounds`. -/
inductive TypeRole where
  | data | state | key | event | caller | payload | result | rejection
  /-- What a kept function whose result holds no structure value captures. -/
  | captured
  /-- An external's declaration: its payload, result, rejection or event type. -/
  | declared
deriving DecidableEq, Repr

ctor_names TypeRole

/-- A scope's setting, for `Illegal.notInService` and `Illegal.duplicateSetting`. -/
inductive ScopeSetting where
  | bound | valuesFor | instancesBound
deriving DecidableEq, Repr

ctor_names ScopeSetting

/-- Why `Illegal.scopePerService` refuses a model. -/
inductive ScopeCause where
  | none | several | unknown
deriving DecidableEq, Repr

ctor_names ScopeCause


inductive DeclKind where
  | command | query | ownCommand | ownQuery | externalCommand | externalQuery | topic
deriving DecidableEq, Repr

ctor_names DeclKind

/-- A DSL call that is only the whole body of a function without parameters (`Prim.namedByFunction`): the values of
the line field `call`. A `DeclKind`'s name is one of them. -/
inductive BodyCall where
  | command | query | ownCommand | ownQuery | externalCommand | externalQuery | topic | machine | reaction | deadline
deriving DecidableEq, Repr

ctor_names BodyCall

/-- What the built-in makes that a function names. -/
def _root_.Tazuna.Ir.Prim.bodyCall : (p : Prim) → p.namedByFunction = true → BodyCall
  | .command, _ => .command
  | .query, _ => .query
  | .ownCommand, _ => .ownCommand
  | .ownQuery, _ => .ownQuery
  | .externalCommand, _ => .externalCommand
  | .externalQuery, _ => .externalQuery
  | .topic, _ => .topic
  | .machine, _ => .machine
  | .reaction, _ => .reaction
  | .deadline, _ => .deadline

inductive Broken where
  | duplicateName (within : NameScope) (name : String)
  | caseName (name other : String)
  | nameCharacters (name : String)
  | nameNotLiteral (of : NamedBy)
  | duplicateDeclaration (of : DeclKind) (name declaredBy : String)
  | unknownTopic (service topic : String)
  | unknownHandle (of : DeclKind) (name : String)
  | notPlain (role : TypeRole) (name : String)
  | tableKey (role : TypeRole) (name : String)
  | machineKey (service machine : String)
  | rejectionType (of : DeclKind) (name : String)
  | initialInstances (service machine : String)
  | initialInvariant (service : String) (rules : List String)
  | minimum (number : String) (value : Int) (least : Floor)

inductive ModelBroken where
  | minimum (number : String) (value : Int) (least : Floor)
  | scopePerService (service : String) (cause : ScopeCause)
  | notInService (service : String) (setting : ScopeSetting)
  | duplicateSetting (service : String) (setting : ScopeSetting)
  | boundField (service : String)

structure Finding where
  ref : NodeRef
  broken : Broken

structure ModelFinding where
  ref : NodeRef
  broken : ModelBroken

def laterDups {α : Type} (key : α → String) : List α → List α
  | [] => []
  | x :: xs => xs.filter (key · == key x) ++ laterDups key xs

theorem nodup_of_laterDups {α : Type} {key : α → String} : {xs : List α} → laterDups key xs = [] → (xs.map key).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [laterDups, List.append_eq_nil_iff] at h
    refine List.nodup_cons.2 ⟨fun hm => ?_, nodup_of_laterDups h.2⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
    exact absurd (List.filter_eq_nil_iff.1 h.1 y hy) (by simp [he])

theorem Ty.beq_isKeyable : (t : Ty) → t.isKeyable T = true → (x y : t.den0 T) →
    ((Ty.semWith Dsl.base T t).2 x y = true ↔ x = y)
  | .int, _, x, y | .span, _, x, y => beq_iff_eq (α := Int) (a := x) (b := y)
  | .str, _, x, y => beq_iff_eq (α := Str) (a := x) (b := y)
  | .bool, _, x, y => beq_iff_eq (α := Bool) (a := x) (b := y)
  | .point _, _, x, y => beq_iff_eq (α := Int) (a := x) (b := y)
  | .id, _, x, y => ⟨fun h => @of_decide_eq_true _ (instDecidableEqIdV x y) h,
      fun h => @decide_eq_true _ (instDecidableEqIdV x y) h⟩
  | .tuple ts, h, x, y => by
    simp only [Ty.isKeyable_tuple, List.all_eq_true] at h
    exact Dens.beq_iff_eq ts (fun t ht => Ty.beq_isKeyable t (h t ht)) x y
  | .adt i args, h, x, y => by
    simp only [Ty.isKeyable_adt, List.all_eq_true] at h
    exact Adt.beq_iff_eq (fun a ha => Dens.beq_iff_eq _ fun t ht => Ty.beq_isKeyable t (h a ha t ht)) x y
  | .list _, h, _, _ | .bag _, h, _, _ | .table .., h, _, _ | .fn .., h, _, _ | .param _, h, _, _
  | .dsl .., h, _, _ => by simp at h
termination_by t => t.size T

section
variable {d e c : Ty}


def DeclKind.text : DeclKind → String
  | .command => "command"
  | .query => "query"
  | .ownCommand => "own command"
  | .ownQuery => "own query"
  | .externalCommand => "external command"
  | .externalQuery => "external query"
  | .topic => "topic"

def DeclaredV.kind : DeclaredV T d e c → DeclKind
  | .command .. => .command
  | .query .. => .query
  | .ownCommand .. => .ownCommand
  | .ownQuery .. => .ownQuery
  | .externalCommand .. => .externalCommand
  | .externalQuery .. => .externalQuery
  | .topic .. => .topic

def DeclaredV.types : DeclaredV T d e c → List Ty
  | .command x => [d, e, c, x.payload, x.rejection]
  | .query x => [d, c, x.payload, x.result]
  | .ownCommand x => [d, e, x.payload, x.rejection]
  | .ownQuery x => [d, x.payload, x.result]
  | .externalCommand _ i o j _ => [i, o, j]
  | .externalQuery _ i o _ _ => [i, o]
  | .topic _ t _ => [t]

def DeclaredV.wireTypes : DeclaredV T d e c → List Ty
  | .command x | .ownCommand x => [x.payload, x.rejection]
  | .query x | .ownQuery x => [x.payload, x.result]
  | decl => decl.types

theorem DeclaredV.wireTypes_of_externalHandle {x : ExternalHandle} : {decl : DeclaredV T d e c} → decl.externalHandle? = some x →
    decl.wireTypes = x.types
  | .externalCommand .., h | .externalQuery .., h => by cases h; rfl
  | .command _, h | .query _, h | .ownCommand _, h | .ownQuery _, h | .topic .., h => nomatch h

structure HandleKey where
  kind : DeclKind
  name : HandleName
  types : List Ty

def HandleKey.same (a b : HandleKey) : Bool :=
  a.kind == b.kind && a.name == b.name && (Ty.sames a.types b.types).isSome

theorem HandleKey.same_iff {a b : HandleKey} :
    a.same b = true ↔ a.kind = b.kind ∧ a.name = b.name ∧ a.types = b.types := by
  simp only [HandleKey.same, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hk, hn⟩, ht⟩
    obtain ⟨⟨h⟩, -⟩ := Option.isSome_iff_exists.1 ht
    exact ⟨hk, hn, h⟩
  · rintro ⟨hk, hn, ht⟩
    exact ⟨⟨hk, hn⟩, ht ▸ Ty_sames_self _⟩

def DeclaredV.key (decl : DeclaredV T d e c) : HandleKey := ⟨decl.kind, decl.handle, decl.types⟩

/-- What a sent handle is found by (`HandleSite.names`): its kind, name and wire types. -/
def DeclaredV.wireKey (decl : DeclaredV T d e c) : HandleKey := ⟨decl.kind, decl.handle, decl.wireTypes⟩

end

def Ty.rejectable : Ty → Bool
  | .adt (.prelude .never) _ | .adt (.declared _) _ => true
  | _ => false

def collectionFields (T : TypeTable) : Ty → List String
  | .adt i args => (TypeDecl.altsAt T i args).flatMap fun a => ((wireKeys a.labels).zip a.tys).filterMap fun (key, f) => match f with
    | .table .. | .bag _ | .list _ => some key
    | _ => none
  | .int | .str | .bool | .list _ | .tuple _ | .fn .. | .param _ | .bag _ | .table .. | .point _ | .span | .id
  | .dsl .. => []

def Var.isHere {Γ : List Ty} {t : Ty} : Var Γ t → Bool
  | .here => true
  | .there _ => false

theorem Var.head_of_isHere {Γ : List Ty} {t : Ty} : (x : Var Γ t) → x.isHere = true → Γ.head? = some t
  | .here, _ => rfl

section
variable {T : Signatures} {k : Nat}

def ExprAt.fieldOfHere? {Γ : List Ty} {t : Ty} : Expr T k Γ t → Option (String × Nat)
  | .field label j _ (.var x) _ => if x.isHere then some (label, j) else none
  | _ => none

def ExprAt.projection? (look : {t : Ty} → T.GlobalBelow k t → Option (String × Nat)) {Γ : List Ty} {t : Ty} :
    Expr T k Γ t → Option (String × Nat)
  | .lam body => body.fieldOfHere?
  | .global g => look g
  | _ => none

end

def Code.projections {T : Signatures} (D : Code T) : Vector (Option (String × Nat)) T.size := D.table fun e tbl =>
    e.projection? (·.row tbl)

/-- `c` is the type of the field at the place `j` in each variant of `d`. -/
def HasFieldAt (T : TypeTable) (d : Ty) (j : Nat) (c : Ty) : Prop :=
  ∃ i args, d = .adt i args ∧ ∀ a ∈ TypeDecl.altsAt T i args, a.tys[j]? = some c

section
variable {T : Program}

theorem ExprAt.projection_field {k : Nat} {look : {t : Ty} → T.GlobalBelow k t → Option (String × Nat)} {d c : Ty} {p : String × Nat}
    (hl : ∀ (g : T.GlobalBelow k (.fn [d] c)), look g = some p → HasFieldAt T d p.2 c) {Γ : List Ty} (e : Expr T k Γ (.fn [d] c))
    (h : e.projection? look = some p) : HasFieldAt T d p.2 c := by
  generalize ht : Ty.fn [d] c = t at e
  unfold ExprAt.projection? at h
  split at h
  · cases ht
    unfold ExprAt.fieldOfHere? at h
    split at h
    · split at h <;> cases h
      rename_i hx
      exact ⟨_, _, Option.some.inj (Var.head_of_isHere _ hx), ‹_›⟩
    · cases h
  · cases ht; exact hl _ h
  · cases h

theorem Program.projections_field {d c : Ty} {p : String × Nat} {k : Nat} (g : T.GlobalBelow k (.fn [d] c))
    (h : g.found.row T.code.projections = some p) : HasFieldAt T d p.2 c := by
  unfold Code.projections at h
  rw [Code.row_table] at h
  exact ExprAt.projection_field (fun g' h' => Program.projections_field g' h') _ h
termination_by g.found.place
decreasing_by exact g'.found.place_lt

def CollectionV.projects {d : Ty} : CollectionV T d → Option (String × Nat)
  | .table _ _ f | .bag _ f | .list _ f => (T.code.site f.site).body.projection? (·.2.row T.code.projections)
  | .instances .. => none

def CollectionV.reads {d : Ty} (c : CollectionV T d) : Option String := c.projects.map (·.1)

def CollectionV.field? {d : Ty} (c : CollectionV T d) : Option Nat := c.projects.map (·.2)

theorem CollectionV.field_hasTy {d : Ty} {c : CollectionV T d} {j : Nat} (h : c.field? = some j) : HasFieldAt T d j c.ty := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  cases c with
  | instances => cases hp
  | table | bag | list => exact ExprAt.projection_field (fun g h => Program.projections_field g h) _ hp

def CollectionV.text {d : Ty} : CollectionV T d → Option String
  | .instances m _ _ => some s!"the instances of {m}"
  | c => c.reads.map (s!"the field {·}")

end

inductive HandleSite where
  | command (handle : HandleName) (data event caller payload rejection : Ty)
  | query (handle : HandleName) (data caller payload result : Ty)
  | ownCommand (handle : HandleName) (data event payload rejection : Ty)
  | ownQuery (handle : HandleName) (data payload result : Ty)
  | external (x : ExternalHandle)

namespace HandleSite

def kind : HandleSite → DeclKind
  | .command .. => .command
  | .query .. => .query
  | .ownCommand .. => .ownCommand
  | .ownQuery .. => .ownQuery
  | .external x => if x.rejection.isSome then .externalCommand else .externalQuery

def handle : HandleSite → HandleName
  | .command n .. | .query n .. | .ownCommand n .. | .ownQuery n .. => n
  | .external x => x.handle

abbrev name (h : HandleSite) : String := h.handle.name

def types : HandleSite → List Ty
  | .command _ r e c i j => [r, e, c, i, j]
  | .query _ r c i o => [r, c, i, o]
  | .ownCommand _ r e i j => [r, e, i, j]
  | .ownQuery _ r i o => [r, i, o]
  | .external x => x.types

def wireTypes : HandleSite → List Ty
  | .command _ _ _ _ i j | .ownCommand _ _ _ i j => [i, j]
  | .query _ _ _ i o | .ownQuery _ _ i o => [i, o]
  | h => h.types

def declaredIn (ds : List (String × ExternalHandle)) : HandleSite → Bool
  | .external x => ds.any (·.2 == x)
  | _ => true

def names {d e c : Ty} (h : HandleSite) (decl : DeclaredV T d e c) : Bool :=
  decl.wireKey.same ⟨h.kind, h.handle, h.wireTypes⟩

theorem names_ownCommand {n : HandleName} {d e i j d' e' c' : Ty} {x : OwnCommandV T d' e'} :
    (HandleSite.ownCommand n d e i j).names (.ownCommand (c := c') x) = true ↔
      x.handle = n ∧ x.payload = i ∧ x.rejection = j := by
  simp [names, HandleSite.handle, DeclaredV.wireKey, HandleKey.same_iff, DeclaredV.kind, HandleSite.kind,
    DeclaredV.handle, HandleSite.wireTypes, DeclaredV.wireTypes]

theorem names_ownQuery {n : HandleName} {d i o d' e' c' : Ty} {x : OwnQueryV T d'} :
    (HandleSite.ownQuery n d i o).names (.ownQuery (e := e') (c := c') x) = true ↔
      x.handle = n ∧ x.payload = i ∧ x.result = o := by
  simp [names, HandleSite.handle, DeclaredV.wireKey, HandleKey.same_iff, DeclaredV.kind, HandleSite.kind,
    DeclaredV.handle, HandleSite.wireTypes, DeclaredV.wireTypes]

end HandleSite

/-- The handle a built-in makes, named by the function it is the body of. -/
def handleOf : (p : Prim) → List Ty → p.Lit → Option HandleSite
  | .externalCommand, [i, o, j], n => some (.external ⟨n, i, o, some j⟩)
  | .externalQuery, [i, o], n => some (.external ⟨n, i, o, none⟩)
  | .command, [r, e, c, i, j], n => some (.command n r e c i j)
  | .query, [r, c, i, o], n => some (.query n r c i o)
  | .ownCommand, [r, e, i, j], n => some (.ownCommand n r e i j)
  | .ownQuery, [r, i, o], n => some (.ownQuery n r i o)
  | _, _, _ => none

def handleAt {T : Signatures} {k : Nat} {Γ : List Ty} {ps : List Ty} {r : Ty} (f : Expr T k Γ (.fn ps r)) :
    Option HandleSite :=
  match f with
  | .prim p ts _ pl => handleOf p ts pl.lit
  | _ => none

def handleAtPlaced {T : Signatures} {k : Nat} {Γ : List Ty} {ps : List Ty} {r : Ty} (f : Expr T k Γ (.fn ps r)) :
    Option (NodeRef × HandleSite) :=
  match f with
  | .prim p ts _ pl => (handleOf p ts pl.lit).map (pl.ref, ·)
  | _ => none

theorem handleAtPlaced_snd {T : Signatures} {k : Nat} {Γ : List Ty} {ps : List Ty} {r : Ty}
    (f : Expr T k Γ (.fn ps r)) : (handleAtPlaced f).map (·.2) = handleAt f := by
  unfold handleAtPlaced handleAt
  split <;> simp [Function.comp_def]

section
variable {T : Signatures} {k : Nat}

def Prim.spanUnit : Prim → Option Int
  | .durationMilliseconds => some 1
  | .durationSeconds => some 1000
  | .durationMinutes => some 60000
  | .durationHours => some 3600000
  | _ => none

inductive Lit where
  | int (n : Int)
  | str (s : Str)

inductive Arg where
  | lit (l : Lit)
  | now
  | span (ms : Int)
  | other

def constCall? {Γ ps : List Ty} {r : Ty} (f : Expr T k Γ (.fn ps r)) (args : Exprs T k Γ ps) : Option ((t : Ty) × T.GlobalBelow k t) :=
  match f with
  | .global v => match args with
    | .nil => some ⟨_, v⟩
    | .cons .. => none
  | _ => none

def constOf (look : {t : Ty} → T.GlobalBelow k t → Arg) {Γ ps : List Ty} {r : Ty} (f : Expr T k Γ (.fn ps r))
    (args : Exprs T k Γ ps) : Option Arg :=
  (constCall? f args).map (look ·.2)

def globalConst? (look : {t : Ty} → T.GlobalBelow k t → Arg) {t : Ty} (v : T.GlobalBelow k t) : Option Arg :=
  match t with
  | .fn _ _ => none
  | _ => some (look v)

def ExprAt.intConst (look : {t : Ty} → T.GlobalBelow k t → Arg) {Γ : List Ty} {t : Ty} : Expr T k Γ t → Option Int
  | .int n => some n
  | .neg e => (e.intConst look).map (- ·)
  | .bin .add l r _ => return (← l.intConst look) + (← r.intConst look)
  | .bin .sub l r _ => return (← l.intConst look) - (← r.intConst look)
  | .bin .mul l r _ => return (← l.intConst look) * (← r.intConst look)
  | .call f args => match constOf look f args with
    | some (.lit (.int n)) => some n
    | _ => none
  | .global v => match globalConst? look v with
    | some (.lit (.int n)) => some n
    | _ => none
  | _ => none

def ExprAt.litArg? (look : {t : Ty} → T.GlobalBelow k t → Arg) {Γ : List Ty} {t : Ty} : Expr T k Γ t → Option Lit
  | .str s => some (.str s)
  | e@(.call f args) => match constOf look f args with
    | some (.lit l) => some l
    | _ => (e.intConst look).map .int
  | .global v => match globalConst? look v with
    | some (.lit l) => some l
    | _ => none
  | e => (e.intConst look).map .int

mutual
def ExprAt.spanConst (look : {t : Ty} → T.GlobalBelow k t → Arg) {Γ : List Ty} {t : Ty} : Expr T k Γ t → Option Int
  | .call f args => match constOf look f args with
    | some (.span ms) => some ms
    | _ => match f, args with
      | .prim p _ _ _, args => ExprsAt.primSpan look p args
      | _, _ => none
  | _ => none
def ExprsAt.primSpan (look : {t : Ty} → T.GlobalBelow k t → Arg) (p : Prim) {Γ ps : List Ty} : Exprs T k Γ ps → Option Int
  | .cons n .nil => return (← p.spanUnit) * (← n.intConst look)
  | .cons l (.cons r .nil) => if p == .durationAdd then return (← l.spanConst look) + (← r.spanConst look) else none
  | _ => none
end

def ExprAt.arg (look : {t : Ty} → T.GlobalBelow k t → Arg) {Γ : List Ty} {t : Ty} (e : Expr T k Γ t) : Arg :=
  match e.litArg? look, e.spanConst look with
  | some l, _ => .lit l
  | none, some ms => .span ms
  | none, none => match e with
    | .field (i := .prelude p) _ k _ _ _ => if p.nowField == some k then .now else .other
    | _ => .other

def ExprsAt.args (look : {t : Ty} → T.GlobalBelow k t → Arg) {Γ ps : List Ty} : Exprs T k Γ ps → List Arg
  | .cons e es => e.arg look :: es.args look
  | .nil => []

def ExprAt.constArg (look : {t : Ty} → T.GlobalBelow k t → Arg) {Γ : List Ty} {t : Ty} : Expr T k Γ t → Arg
  | .lam body => match body.arg look with
    | .now => .other
    | a => a
  | e => e.arg look

def Code.consts {T : Signatures} (D : Code T) : Vector Arg T.size := D.table fun e tbl => e.constArg (·.row tbl)

inductive PrimUse where
  | call (p : Prim) (args : List Arg) (ref : NodeRef)
  | value (p : Prim) (ref : NodeRef)

def PrimUse.prim : PrimUse → Prim
  | .call p .. | .value p _ => p

def PrimUse.ref : PrimUse → NodeRef
  | .call _ _ pl | .value _ pl => pl

def primUseAt (look : {t : Ty} → T.GlobalBelow k t → Arg) (want : Prim → Bool) {Γ : List Ty} {ps : List Ty} {r : Ty}
    (f : Expr T k Γ (.fn ps r))
    (args : Exprs T k Γ ps) : Option PrimUse :=
  match f with
  | .prim p _ _ pl => if want p then some (.call p (args.args look) pl.ref) else none
  | _ => none

mutual
def ExprAt.primUses (look : {t : Ty} → T.GlobalBelow k t → Arg) (want : Prim → Bool) {Γ : List Ty} {t : Ty} : Expr T k Γ t → List PrimUse
  | .int _ | .str _ | .bool _ | .var _ | .global _ => []
  | .prim p _ _ pl => if want p then [.value p pl.ref] else []
  | .ctor _ es _ | .tuple es _ => ExprsAt.primUses look want es
  | .field _ _ _ e _ | .index e _ _ | .not e | .neg e | .lam e => ExprAt.primUses look want e
  | .update _ e p _ => ExprAt.primUses look want e ++ PatchAt.primUses look want p
  | .call f args => match primUseAt look want f args with
    | some u => u :: ExprsAt.primUses look want args
    | none => ExprAt.primUses look want f ++ ExprsAt.primUses look want args
  | .let_ e body | .bin _ e body _ => ExprAt.primUses look want e ++ ExprAt.primUses look want body
  | .case e cs _ _ => ExprAt.primUses look want e ++ ClausesAt.primUses look want cs
  | .list items _ => ItemsAt.primUses look want items
  | .close _ env _ | .closeRequest _ env _ _ => ExprsAt.primUses look want env
def ExprsAt.primUses (look : {t : Ty} → T.GlobalBelow k t → Arg) (want : Prim → Bool) {Γ ts : List Ty} : Exprs T k Γ ts → List PrimUse
  | .nil => []
  | .cons e es => ExprAt.primUses look want e ++ ExprsAt.primUses look want es
def ItemsAt.primUses (look : {t : Ty} → T.GlobalBelow k t → Arg) (want : Prim → Bool) {Γ : List Ty} {t : Ty} : Items T k Γ t → List PrimUse
  | .nil => []
  | .cons e es => ExprAt.primUses look want e ++ ItemsAt.primUses look want es
def PatchAt.primUses (look : {t : Ty} → T.GlobalBelow k t → Arg) (want : Prim → Bool) {Γ ts : List Ty} : Patch T k Γ ts → List PrimUse
  | .nil => []
  | .keep rest => PatchAt.primUses look want rest
  | .set e rest => ExprAt.primUses look want e ++ PatchAt.primUses look want rest
def ClausesAt.primUses (look : {t : Ty} → T.GlobalBelow k t → Arg) (want : Prim → Bool) {Γ : List Ty} {t r : Ty}
    {sh : List Shape} {ne : Bool} :
    Clauses T k Γ t r sh ne → List PrimUse
  | .nil => []
  | .cons _ body rest => ExprAt.primUses look want body ++ ClausesAt.primUses look want rest
  | .guarded _ g body rest => ExprAt.primUses look want g ++ ExprAt.primUses look want body ++ ClausesAt.primUses look want rest
end

end

/-- A definition names only earlier ones, so one pass from the last to the first marks them all. -/
def Program.reachedFrom (T : Program) {s : Signature} (root : T.At T.size s) : Vector Bool T.size :=
  (List.finRange T.size).foldr (fun k marks =>
      if marks[k.1]'k.2 then
        let e := T.code.body k k.2
        let marks := e.globals.foldl (fun m g => m.set g.2.found.place true (Nat.lt_trans g.2.found.place_lt k.2)) marks
        e.sites.foldl (fun m r => m.set r.site.found.place true (Nat.lt_trans r.site.found.place_lt k.2)) marks
      else marks)
    ((Vector.replicate T.size false).set root.place true root.place_lt)

def Program.primUses (T : Program) (want : Prim → Bool) (among : Fin T.size → Bool) : List PrimUse :=
  let consts := T.code.consts
  (List.finRange T.size).flatMap fun (k : Fin T.size) =>
    if among k then (T.code.body k k.2).primUses (·.2.row consts) want else []

/-- The built-ins only a model function reaches are not the spec's. -/
def Program.specPrimUses (T : Program) (spec : T.Global (.fn [] Ty.spec)) (want : Prim → Bool) : List PrimUse :=
  let reached := T.reachedFrom spec.2
  T.primUses want (reached[·])

def Program.outsideNames (T : Program) (spec : T.Global (.fn [] Ty.spec)) : List (Option Str) :=
  (T.specPrimUses spec (· == .outsideId)).map fun
    | .call _ (.lit (.str s) :: _) _ => some s
    | _ => none

def Program.outsideNameRules (T : Program) (spec : T.Global (.fn [] Ty.spec)) : List Finding :=
  (T.specPrimUses spec (· == .outsideId)).filterMap fun
    | .call _ (.lit (.str _) :: _) _ => none
    | u => some ⟨u.ref, .nameNotLiteral .outsideId⟩

def Program.freshNames (T : Program) : List (Option String) :=
  (T.primUses (· == .fresh) fun _ => true).map fun
    | .call _ [_, .lit (.str s)] _ => some s.1
    | _ => none

def Program.freshNameRules (T : Program) : List Finding :=
  (T.primUses (· == .fresh) fun _ => true).filterMap fun
    | .call _ [_, .lit (.str _)] _ => none
    | u => some ⟨u.ref, .nameNotLiteral .fresh⟩

/-- A subscription's topic as `<declaring side>.<name>`, which a trace's event line names by its `declaredBy` and `name`. -/
def ServiceV.eventName (v : ServiceV T) (sub : SubscriptionV T String v.event) : String := sub.declaredBy ++ "." ++ sub.name

def ServiceV.eventNames (v : ServiceV T) : List String := v.subscriptions.map v.eventName

/-- `ServiceV.eventName` before check, where a subscription to an undeclared topic keeps its name. -/
def UnresolvedService.eventName (v : UnresolvedService T) (sub : SubscriptionV T (Option String) v.event) : String :=
  match sub.declaredBy with
  | some o => o ++ "." ++ sub.name
  | none => sub.name

def UnresolvedService.eventNames (v : UnresolvedService T) : List String := v.subscriptions.map v.eventName

def ServiceIn.lists {O N : Type} (v : ServiceIn T O N) (h : HandleSite) : Bool :=
  match h with
  | .ownCommand .. => v.ownCommands.any fun x => h.names (.ownCommand (c := v.caller) x)
  | .ownQuery .. => v.ownQueries.any fun x => h.names (.ownQuery (e := v.event) (c := v.caller) x)
  | .command .. | .query .. | .external _ => true

def FlooredNumber.below (rows : List FlooredNumber) : List FlooredNumber :=
  rows.filterMap fun r => if r.value < r.least then some r else none

theorem FlooredNumber.floors_of_below {rows : List FlooredNumber} (h : FlooredNumber.below rows = []) : ∀ r ∈ rows, r.least ≤ r.value := by
  intro r hr
  have := List.filterMap_eq_nil_iff.1 h r hr
  simp only [ite_eq_right_iff, reduceCtorEq, imp_false] at this
  omega

def UnresolvedService.leasts (v : UnresolvedService T) : List FlooredNumber :=
  ⟨v.ref, "cascade_limit", v.cascadeLimit, .zero⟩ ::
    (v.machines.filterMap fun m => match m.timers with
      | some ⟨_, .lateByAtMost b pl⟩ => some ⟨pl, "late_by_at_most", b, .zero⟩
      | _ => none) ++
    v.deadlines.map fun r => ⟨r.ref, "within", r.within, .zero⟩

structure ServiceFindings where
  inits : List Finding
  initialInvariants : List Finding
  names : List Finding
  subscriptionNames : List Finding
  wireTypes : List Finding
  stateTypes : List Finding
  unknown : List Finding
  rejections : List Finding
  keys : List Finding
  minimums : List Finding
  tableKeys : List Finding

def ServiceFindings.rules : List (ServiceFindings → List Finding) :=
  [inits, initialInvariants, names, subscriptionNames, wireTypes, stateTypes, unknown, rejections, keys, minimums, tableKeys]

def ServiceFindings.all (f : ServiceFindings) : List Finding := ServiceFindings.rules.flatMap (· f)

def ServiceIn.lineTypes {O N : Type} (v : ServiceIn T O N) : List (String × Ty) :=
  [("caller", v.caller), ("event", v.event)] ++
    v.commands.flatMap (fun c => [(c.name ++ " payload", c.payload), (c.name ++ " rejection", c.rejection)]) ++
    v.queries.flatMap (fun q => [(q.name ++ " payload", q.payload), (q.name ++ " result", q.result)]) ++
    v.ownCommands.flatMap (fun c => [(c.name ++ " payload", c.payload), (c.name ++ " rejection", c.rejection)]) ++
    v.ownQueries.flatMap (fun q => [(q.name ++ " payload", q.payload), (q.name ++ " result", q.result)])

def finIdx {α : Type} (xs : List α) (p : α → Bool) : Option (Fin xs.length) :=
  (List.finRange xs.length).find? fun i => p (xs.get i)

structure TypeAt where
  ty : Ty
  ref : NodeRef
  role : TypeRole
  name : String

def ServiceIn.lineTypesAt {O N : Type} (v : ServiceIn T O N) : List TypeAt :=
  [⟨v.caller, v.ref, .caller, v.name⟩, ⟨v.event, v.ref, .event, v.name⟩] ++
    v.commands.flatMap (fun c => [⟨c.payload, c.ref, .payload, c.name⟩, ⟨c.rejection, c.ref, .rejection, c.name⟩]) ++
    v.queries.flatMap (fun q => [⟨q.payload, q.ref, .payload, q.name⟩, ⟨q.result, q.ref, .result, q.name⟩]) ++
    v.ownCommands.flatMap (fun c => [⟨c.payload, c.ref, .payload, c.name⟩, ⟨c.rejection, c.ref, .rejection, c.name⟩]) ++
    v.ownQueries.flatMap fun q => [⟨q.payload, q.ref, .payload, q.name⟩, ⟨q.result, q.ref, .result, q.name⟩]

theorem ServiceIn.lineTypesAt_tys {O N : Type} (v : ServiceIn T O N) : v.lineTypesAt.map (·.ty) = v.lineTypes.map (·.2) := by
  simp [ServiceIn.lineTypesAt, ServiceIn.lineTypes, List.map_flatMap]

def DeclaredV.ref {d e c : Ty} : DeclaredV T d e c → NodeRef
  | .command x => x.ref
  | .query x => x.ref
  | .ownCommand x => x.ref
  | .ownQuery x => x.ref
  | .externalCommand _ _ _ _ pl | .externalQuery _ _ _ _ pl | .topic _ _ pl => pl

/-- The event type of each topic the service declares, at its declaration. -/
def ServiceIn.topicsAt {O N : Type} (v : ServiceIn T O N) : List TypeAt :=
  v.declarations.filterMap fun d => d.topic?.map fun (n, t) => ⟨t, d.ref, .event, n.name⟩

theorem ServiceIn.topicsAt_tys {O N : Type} (v : ServiceIn T O N) : v.topicsAt.map (·.ty) = v.topics.map (·.2) := by
  simp only [ServiceIn.topicsAt, ServiceOf.topics, List.map_filterMap]
  congr 1; funext d; cases d <;> rfl

def ServiceIn.stateTypesAt {O N : Type} (v : ServiceIn T O N) : List TypeAt :=
  ⟨v.data, v.ref, .data, v.name⟩ :: v.machines.map fun m => ⟨m.state, m.ref, .state, m.name⟩

/-- The names of a service's commands and queries, each at its declaration. -/
def ServiceIn.requestNames {O N : Type} (v : ServiceIn T O N) : List (String × NodeRef) :=
  v.commands.map (fun c => (c.name, c.ref)) ++ v.queries.map (fun q => (q.name, q.ref)) ++
    v.ownCommands.map (fun c => (c.name, c.ref)) ++ v.ownQueries.map fun q => (q.name, q.ref)

def ServiceIn.declaredNames {O N : Type} (v : ServiceIn T O N) : List (String × NodeRef) :=
  v.requestNames ++ (v.machines.map (fun m => (m.name, m.ref)) ++
    ((v.declarations.filterMap fun d => d.topic?.map fun (n, _) => (n.name, d.ref)) ++
      v.reactions.map (fun x => (x.name, x.ref)) ++ v.deadlines.map fun r => (r.name, r.ref)))

def UnresolvedService.findings {T : Program} (v : UnresolvedService T) : ServiceFindings :=
  let inits := v.machines.filterMap fun m => if (m.instances.fn (v.initial, ())).isEmpty then none else
    some ⟨m.ref, .initialInstances v.name m.name⟩
  let initialInvariants := match Step.broken (rulesAt v.invariants v.initial) with
    | [] => []
    | rules => [⟨v.ref, .initialInvariant v.name rules⟩]
  let names := (laterDups (·.1) v.declaredNames).map fun (n, pl) => ⟨pl, .duplicateName .service n⟩
  let subscriptionNames := (laterDups v.eventName v.subscriptions).map fun sub =>
    ⟨sub.ref, .duplicateName .service (v.eventName sub)⟩
  let wireList := v.lineTypesAt ++ v.topicsAt
  let wireTypes := wireList.filterMap fun x => if x.ty.isPlain T then none else some ⟨x.ref, .notPlain x.role x.name⟩
  let stateTypes := v.stateTypesAt.filterMap fun x =>
    if x.ty.isPlain T then none else some ⟨x.ref, .notPlain x.role x.name⟩
  let unknown := v.subscriptions.filterMap fun sub =>
    if sub.declaredBy.isSome then none else some ⟨sub.ref, .unknownTopic v.name sub.name⟩
  let rejections := (v.commands.filterMap fun c => if c.rejection.rejectable then none else
    some ⟨c.ref, .rejectionType .command c.name⟩) ++ v.ownCommands.filterMap fun c => if c.rejection.rejectable then none else
    some ⟨c.ref, .rejectionType .ownCommand c.name⟩
  let keys := v.machines.filterMap fun m => if m.key.orderable T then none else
    some ⟨m.ref, .machineKey v.name m.name⟩
  let minimums := (FlooredNumber.below v.leasts).map fun r => ⟨r.ref, .minimum r.name r.value r.floor⟩
  let tableKeys := (wireList ++ v.stateTypesAt ++ v.machines.map fun m => (⟨m.key, m.ref, .key, m.name⟩ : TypeAt)).filterMap
    fun x => if x.ty.keysKeyable T then none else some ⟨x.ref, .tableKey x.role x.name⟩
  { inits, initialInvariants, names, subscriptionNames, wireTypes, stateTypes, unknown, rejections, keys, minimums, tableKeys }

structure ExternalFindings where
  wireNames : List Finding
  wireTypes : List Finding
  rejections : List Finding
  tableKeys : List Finding

def ExternalFindings.rules : List (ExternalFindings → List Finding) :=
  [wireNames, wireTypes, rejections, tableKeys]

def ExternalFindings.all (f : ExternalFindings) : List Finding := ExternalFindings.rules.flatMap (· f)

def ExternalV.findings (x : ExternalV T) : ExternalFindings :=
  let all := x.declarations
  let wireNames := (laterDups (·.name) all).map fun d => ⟨d.ref, .duplicateName .external d.name⟩
  let wireTypes := (all.filter fun d => !d.wireTypes.all (Ty.isPlain T)).map fun d =>
    ⟨d.ref, .notPlain .declared d.name⟩
  let rejections := all.filterMap fun
    | .externalCommand n _ _ j pl => if j.rejectable then none else some ⟨pl, .rejectionType .externalCommand n.name⟩
    | _ => none
  let tableKeys := (all.filter fun d => !d.wireTypes.all (Ty.keysKeyable T)).map fun d =>
    ⟨d.ref, .tableKey .declared d.name⟩
  { wireNames, wireTypes, rejections, tableKeys }

structure SpecFindings where
  topNames : List Finding
  sharedOwners : List Finding
  perService : List Finding
  perExternal : List Finding
  unknownHandles : List Finding
  unlistedSends : List Finding
  capturedKeys : List Finding

def SpecFindings.rules : List (SpecFindings → List Finding) :=
  [topNames, sharedOwners, perService, perExternal, unknownHandles, unlistedSends, capturedKeys]

def SpecFindings.all (f : SpecFindings) : List Finding := SpecFindings.rules.flatMap (· f)

section
variable {T : Program}

def UnresolvedSpec.findings (s : UnresolvedSpec T) (handles : List (NodeRef × HandleSite))
    (sent : UnresolvedService T → List HandleSite) : SpecFindings :=
  let tops := s.services.map (fun v => (v.name, v.ref)) ++ s.externals.map fun x => (x.name, x.ref)
  let topNames := (laterDups (·.1) tops).map fun (n, pl) => ⟨pl, .duplicateName .spec n⟩
  let entries : List (String × HandleKey × NodeRef) :=
    s.services.flatMap (fun v => v.declarations.map fun d => (v.name, d.key, d.ref)) ++
      s.externals.flatMap fun x => x.declarations.map fun d => (x.name, d.key, d.ref)
  let sharedOwners := entries.zipIdx.filterMap fun ((o, key, pl), k) =>
    ((entries.take k).find? fun (o', key', _) => o' != o && key.same key').map fun (o', _) =>
      ⟨pl, .duplicateDeclaration key.kind key.name.name o'⟩
  let perService := s.services.flatMap fun v => v.findings.all
  let perExternal := s.externals.flatMap (·.findings.all)
  let unknownHandles := handles.attach.filterMap fun ⟨(pl, h), _⟩ =>
    if s.services.all (h.declaredIn ·.declared) then none
    else some ⟨pl, .unknownHandle h.kind h.name⟩
  let unlistedSends := s.services.flatMap fun v => (sent v).filterMap fun h =>
    if v.lists h then none else some ⟨v.ref, .unknownHandle h.kind h.name⟩
  let capturedKeys := (structureFreeSites T.sites).filterMap fun ⟨Γ, _, site⟩ => if (Ty.tuple Γ).keysKeyable T then none else
    some ⟨(T.code.site site.site).ref, .tableKey .captured site.site.name.global.text⟩
  { topNames, sharedOwners, perService, perExternal, unknownHandles, unlistedSends, capturedKeys }

def UnresolvedSpec.illegal (s : UnresolvedSpec T) (handles : List (NodeRef × HandleSite))
    (sent : UnresolvedService T → List HandleSite) : List Finding :=
  (s.findings handles sent).all

end

theorem nil_of_rules {F β : Type} {rules : List (F → List β)} {f : F} (h : rules.flatMap (· f) = []) {r : F → List β}
    (hr : r ∈ rules) : r f = [] :=
  List.flatMap_eq_nil_iff.1 h r hr

def UnresolvedService.inputKind {d e c : Ty} (v : UnresolvedService T) : DeclaredV T d e c → Bool
  | .topic n t _ => v.subscriptions.any fun sub => sub.handle == n && (Ty.same sub.event t).isSome
  | decl@(.command _) | decl@(.query _) => v.declarations.any (·.key.same decl.key)
  | decl => decl.externalHandle?.any fun x => v.declared.any (·.2 == x)

def DeclKind.named (k : DeclKind) : Option String → String → String
  | some o, n => s!"{k.text} {o}.{n}"
  | none, n => s!"{k.text} {n}"

/-- The owner of the input kind a `values_for` names, read from the service's subscriptions (each owner by `own`) or
what it may request of the externals; none for a command or query of the service's own, or a kind it does not
take. -/
def ValuesForV.ownerBy {O M N : Type} (v : ServiceIn T O M) (own : O → Option String) (vs : ValuesForV T N) : Option String :=
  match vs.input with
  | .topic n t _ => (v.subscriptions.find? fun sub => sub.handle == n && (Ty.same sub.event t).isSome).bind (own ·.declaredBy)
  | d => d.externalHandle?.bind fun x => (v.declared.find? (·.2 == x)).map (·.1)

def ValuesForV.owner {N : Type} (v : ServiceV T) (vs : ValuesForV T N) : Option String := vs.ownerBy v some

def ValuesForV.text {N : Type} (v : UnresolvedService T) (vs : ValuesForV T N) : String :=
  vs.input.kind.named (vs.ownerBy v id) vs.input.name

def ModelV.leasts (m : ModelV T Int) : List FlooredNumber :=
  ⟨m.ref, "resource_limit", m.resourceLimit, .one⟩ :: ⟨m.ref, "try_limit", m.tryLimit, .one⟩ ::
    m.scopes.flatMap fun sc =>
    [⟨sc.boundsRef, "max_items", sc.maxItems, .zero⟩] ++
      sc.except.map (fun c => ⟨c.ref, "max_items", c.maxItems, .zero⟩) ++
      sc.advances.zipIdx.map (fun (w, k) => ⟨sc.exploreRef, s!"advances[{k + 1}]", w, .one⟩) ++
      (sc.values :: sc.valuesExcept.map (·.values)).map (fun vs => ⟨vs.ref, "outside_ids", vs.outsideIds, .zero⟩)

/-- The one scope the model gives the service named `service`, of its data type `data`, or why there is none. -/
def ModelV.scopeFor (m : ModelV T Int) (service : String) (data : Ty) : Except ModelFinding { sc : ScopeV T Int // sc.data = data } :=
  match m.scopes.filter (·.service == service) with
  | [] => .error ⟨m.ref, .scopePerService service .none⟩
  | [sc] => match Ty.same sc.data data with
    | some ⟨h⟩ => .ok ⟨sc, h⟩
    | none => .error ⟨sc.ref, .scopePerService service .unknown⟩
  | _ :: sc :: _ => .error ⟨sc.ref, .scopePerService service .several⟩

theorem ModelV.scopeFor_mem {m : ModelV T Int} {service : String} {data : Ty} {sc : { sc : ScopeV T Int // sc.data = data }}
    (h : m.scopeFor service data = .ok sc) : sc.1 ∈ m.scopes := by
  unfold ModelV.scopeFor at h
  split at h
  · cases h
  · rename_i sc' hf
    split at h
    · cases h
      exact (List.mem_filter.1 (hf ▸ List.mem_singleton_self sc')).1
    · cases h
  · cases h

section
variable {T : Program}

def ModelV.illegal (spec : UnresolvedSpec T) (m : ModelV T Int) : List ModelFinding :=
  let services := spec.services.map (·.name)
  let limit := (FlooredNumber.below m.leasts).map fun r => ⟨r.ref, .minimum r.name r.value r.floor⟩
  let unknown := (m.scopes.filter fun sc => !services.contains sc.service).map fun sc =>
    ⟨sc.ref, .scopePerService sc.service .unknown⟩
  let perService := spec.services.flatMap fun (v : UnresolvedService T) =>
    match m.scopeFor v.name v.data with
    | .error f => [f]
    | .ok ⟨sc, hd⟩ =>
      let values := (sc.valuesExcept.filter fun vs => !v.inputKind vs.input).map (fun vs =>
          ⟨vs.ref, .notInService v.name .valuesFor⟩) ++
        (laterDups (·.text v) sc.valuesExcept).map fun vs => ⟨vs.ref, .duplicateSetting v.name .valuesFor⟩
      let b := sc.boundsAt hd
      let fields := collectionFields T v.data
      let named := b.except.map fun c => match c.of with
        | .instances m _ _ => if v.machines.any (·.name == m) then c.of.text else none
        | _ => if (c.of.reads.filter fields.contains).isSome then c.of.text else none
      let boundFindings := (laterDups (·.1) ((b.except.zip named).filterMap fun (c, n) => n.map (·, c.ref))).map
          (fun (_, pl) => ⟨pl, .duplicateSetting v.name .bound⟩) ++
        ((b.except.zip named).filterMap fun (c, n) => if n.isSome then none else some (match c.of with
          | .instances .. => ⟨c.ref, .notInService v.name .instancesBound⟩
          | _ => ⟨c.ref, .boundField v.name⟩)) ++
        sc.notCollections.map fun pl => ⟨pl, .boundField v.name⟩
      values ++ boundFindings
  limit ++ unknown ++ perService

theorem ModelV.floors_of_illegal {spec : UnresolvedSpec T} {m : ModelV T Int} (h : m.illegal spec = []) :
    ∀ r ∈ m.leasts, r.least ≤ r.value := by
  simp only [ModelV.illegal] at h
  exact FlooredNumber.floors_of_below (List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1).1)

end

theorem ModelV.resourceLimit_pos {m : ModelV T Int} (hf : ∀ r ∈ m.leasts, r.least ≤ r.value) :
    0 < m.toNat.resourceLimit := by
  have := hf _ List.mem_cons_self
  simp only [FlooredNumber.least, Floor.int] at this
  simp only [ModelV.toNat]
  omega

theorem ModelV.scopeFor_ok {T : Program} {spec : UnresolvedSpec T} {m : ModelV T Int} (h : m.illegal spec = []) {v : UnresolvedService T}
    (hv : v ∈ spec.services) {f : ModelFinding} (hf : m.scopeFor v.name v.data = .error f) : False := by
  simp only [ModelV.illegal] at h
  have hv' := List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).2 v hv
  rw [hf] at hv'
  cases hv'

def RuleV.names {t : Ty} (rs : List (RuleV T t)) : List String := rs.map (·.name.1)

def UnresolvedService.ruleNameRules (v : UnresolvedService T) : List Finding :=
  let check {t : Ty} (rs : List (RuleV T t)) : List Finding :=
    (laterDups (·.name.1) rs).map fun r => ⟨r.ref, .duplicateName .ruleList r.name.1⟩
  check v.invariants ++ v.machines.flatMap (fun m => check m.invariants) ++
    v.commands.flatMap (fun c => check c.validates ++ check c.ensures) ++ v.queries.flatMap (fun q => check q.validates) ++
    v.ownCommands.flatMap (fun c => check c.validates ++ check c.ensures) ++ v.ownQueries.flatMap fun q => check q.validates

/-- Each item whose name differs only by ASCII case from an earlier item's, with that earlier item; an item whose name
an earlier item has exactly is a duplicate, not a twin. -/
def caseTwins {α : Type} (name : α → String) (xs : List α) : List (α × α) :=
  xs.zipIdx.filterMap fun (x, k) =>
    if (xs.take k).any (name · == name x) then none
    else ((xs.take k).find? fun y => (name y).toLower == (name x).toLower).map (·, x)

def caseNameRules (declared : List (Declaration × NodeRef)) : List Finding :=
  declared.flatMap fun (d, pl) => (caseTwins (·.name) d.decl.variants).map fun (y, x) =>
    ⟨pl, .caseName x.name y.name⟩

/-- Whether a name is one an id holds as written: a lower-case ASCII letter, then lower-case ASCII letters, digits
and `_`. -/
def nameOk (s : String) : Bool :=
  match s.toList with
  | c :: cs => c.isLower && cs.all fun c => c.isLower || c.isDigit || c == '_'
  | [] => false

/-- Handles are left out: a handle's name is its function's. -/
def UnresolvedSpec.givenNames (s : UnresolvedSpec T) : List (String × NodeRef) :=
  let rules {t : Ty} (rs : List (RuleV T t)) : List (String × NodeRef) := rs.map fun r => (r.name.1, r.ref)
  s.services.flatMap (fun v =>
    (v.name, v.ref) :: v.machines.map (fun m => (m.name, m.ref)) ++ v.reactions.map (fun x => (x.name, x.ref)) ++
      v.deadlines.map (fun r => (r.name, r.ref)) ++
      rules v.invariants ++ v.machines.flatMap (fun m => rules m.invariants) ++
      v.commands.flatMap (fun c => rules c.validates ++ rules c.ensures) ++ v.queries.flatMap fun q => rules q.validates) ++
    s.externals.map fun x => (x.name, x.ref)

def nameCharacterRules (names : List (String × NodeRef)) : List Finding :=
  names.filterMap fun (n, pl) => if nameOk n then none else some ⟨pl, .nameCharacters n⟩

def PrimUse.freshLabel? : PrimUse → Option (String × NodeRef)
  | .call _ [_, .lit (.str s)] pl => some (s.1, pl)
  | _ => none

def Program.freshLabels (T : Program) : List (String × NodeRef) :=
  (T.primUses (· == .fresh) fun _ => true).filterMap (·.freshLabel?)

end Tazuna.Ir
