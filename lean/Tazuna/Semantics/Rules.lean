import Tazuna.Semantics.Eval
import Tazuna.Semantics.Order
import Tazuna.Semantics.TyPredicates
import Tazuna.Enum

/-! The structure rules: what a spec's structure must satisfy before any step runs. Each broken rule is one finding,
named after the definition that breaks it. -/

namespace Tazuna.Ir

inductive Illegal where
  /-- Two services or externals share a name, or two commands or queries of one service, or two machines or two
  reactions of one service, or two entries of one external, or two of a service's subscriptions have one event line
  name (`ServiceV.eventName`): a line names what it asks or reports by these names, so each must pick one. -/
  | wireName
  /-- A service declares an external's command or query, or an external a service's; or two owners declare the same
  handle (same kind, name and types). -/
  | owner
  /-- A subscription names a source that no service or external lists with that name and event type. -/
  | unknownSource
  /-- In a model's scope, two `bound`s name one collection, a `table_field`'s, `bag_field`'s or `list_field`'s function
  is not written `fn(r) { r.field }` for a field of the service's records, or `machine_instances` names a machine the
  service does not have. -/
  | bounds
  /-- A type that crosses the wire holds a function or a fresh-id source. -/
  | wireType
  /-- The records type or a machine's state type holds a function or a fresh-id source: the state is durable data, so
  every value of it can be written down, as a wire value can. -/
  | stateType
  /-- A number the spec or a model writes is below its least value: the service's `cascade`, a machine's
  `late_by_at_most` and a response's `within` below 0; in a model, the `resource_limit` below 1 and a budget below 0, and in a scope
  `bounds`' `at_most`, a `bound`'s `at_most` and explore's `depth` and `items_at_most` below 0, `steps`, explore's `states`, each
  of its `waits` and a value set's `outside_ids` below 1. A bound of no slots or a deadline before its trigger means nothing, and a search of
  no depth, a cap of no state, a wait of no time or a limit of no work would read as a verdict. -/
  | minimum
  /-- A scenario step sends a request its service does not declare, two scenarios of a service share a name, a
  scenario's name is no file name, or a scenario has no step, which would pass while comparing nothing. -/
  | scenario
  /-- A command's rejection type is neither a custom type, Nil nor Never: a rejection names its reason in a type of
  the spec's own, and Never says the command never rejects. -/
  | rejection
  /-- A machine's instance key type has no order the solver can encode: the order of the keys decides which instance
  reacts, starts and fires first. A key is an Int, String, Date, Id or Bool, an enumeration, or a tuple or one-variant
  record of these. -/
  | machineKey
  /-- The program makes an external command or query handle that no external declares with its name and types: an
  effect may request only what an external declares. -/
  | unknownHandle
  /-- The program makes a command, query, external command or external query handle whose name is no string literal:
  a wire name is written once where it is defined, so check and prove see which request a handle names. -/
  | handleName
  /-- A table inside the stored state, a type that crosses the wire, or what a kept function that returns data
  (such as an `on_answer`) captures, has a key that holds a list, bag, table, function or type parameter: an entry is
  found by comparing keys, which the solver does only on plain values. -/
  | tableKey
  /-- Two responses of a service share a name: a response line names its target by the response's name. -/
  | response
  /-- Two rules of one owner share a name: two of the service's invariants, of a machine's, of a command's ensures,
  or of a command's or query's accepts. A fault, a refusal and a target name a rule by its owner and its name, so
  each name must pick one rule. -/
  | ruleName
  /-- A rule's name is no string literal: `#(name, holds)` with a name the code computes. A fault, a refusal, a
  target and a trace file name a rule by its name, so the name is written once where the rule is, and check, prove and
  the trace files see every name before the spec runs. -/
  | computedRuleName
  /-- A field of a custom type is labelled `tag`: on the wire a variant's name sits under the key `tag`, beside its
  fields under their labels, so a field labelled so has no place. -/
  | tagLabel
  /-- Two names that a trace's or a snapshot's file path holds differ only by ASCII case: services and externals, a
  service's requests, machines, responses or scenarios, one owner's rules, an external's entries, or the variants of
  a custom type; or a name is `event`, `then` or `and` once case is folded but not as written, so it is not escaped
  as those words are. A file system that folds case, as macOS and Windows do by default, would hold two files as one. -/
  | caseName
  /-- A command's or query's `callers` is empty, lists `Own` while nothing in its service can send it, or lacks `Own`
  while a send names it for certain: the list says who may run the request, and every send of the service's own is in
  its source. A send whose handle check cannot pin down (a handle passed as a value, or a function that makes more
  than one) is not checked here; running it without `Own` listed is `Fault.invalidEffect`. -/
  | callers
  /-- A machine's `instances` gives a key at the initial records: the initial state holds no instance, and an instance
  starts only when an event is applied, so the key would have no instance until the first event. Starting instances
  at time 0 would need effects at time 0, before any input. -/
  | initialInstances
  /-- A spec's `outside_id` takes a name that is no string literal. `explore` tries every outside id the spec names in
  every Id field, so check must see each name without running the spec; a scenario's steps, which only `test` runs,
  may compute theirs. -/
  | outsideIdName
  /-- A model gives a service no scope or more than one, or a scope to a service its spec does not have; a scope's
  bounds read records of another type than its service's; a value set names no input kind of its service, or
  one input kind twice, or one leaf type twice; the model's budgets list one measure twice. The scope is what prove,
  explore and search check a service in, so each service has exactly one, and every value set names what it tries; a
  measure has one budget, so no line's verdict hangs on which of two applies. -/
  | model
deriving Repr, DecidableEq

namespace Illegal

enum_table Illegal

end Illegal

/-- A number the spec or a model writes, with where (`place`, empty for the model's own) and the name the DSL gives
it, and its least legal value: every such number is one row of one table, checked by one rule (`Illegal.minimum`), as
JSON Schema gives every number one `minimum` keyword. A duration (`ms`) is in milliseconds. -/
structure Least where
  place : String
  name : String
  value : Int
  least : Int
  ms : Bool
deriving BEq

/-- A broken structure rule as check prints it: its kind and message, and for `Illegal.minimum` the row below its
least value, whose parts the line also carries as fields, as ajv's error carries its keyword's params. -/
structure Finding where
  kind : Illegal
  message : String
  least : Option Least
deriving BEq

def Finding.of (kind : Illegal) (message : String) : Finding := ⟨kind, message, none⟩

def Least.finding (r : Least) : Finding :=
  let unit := if r.ms then " ms" else ""
  let at_ := if r.place.isEmpty then "" else r.place ++ ": "
  ⟨.minimum, s!"{at_}{r.name} is {r.value}{unit}, below its least value {r.least}{unit}", some r⟩

mutual
theorem Ty.beq_plain : (t : Ty) → t.plain = true → (x y : t.den0) → ((Ty.semWith Dsl.base t).2 x y = true ↔ x = y)
  | .int, _, x, y | .span, _, x, y => beq_iff_eq (α := Int) (a := x) (b := y)
  | .str, _, x, y => beq_iff_eq (α := Str) (a := x) (b := y)
  | .bool, _, x, y => beq_iff_eq (α := Bool) (a := x) (b := y)
  | .point _, _, x, y => beq_iff_eq (α := Int) (a := x) (b := y)
  | .id, _, x, y => ⟨fun h => @of_decide_eq_true _ (instDecidableEqIdV x y) h,
      fun h => @decide_eq_true _ (instDecidableEqIdV x y) h⟩
  | .tuple ts, h, x, y => Ty.beq_plains ts h x y
  | .adt _ _ vs, h, x, y => Ty.beq_plainss vs h x y
theorem Ty.beq_plains : (ts : List Ty) → Ty.plains ts = true → (x y : (Ty.semsWith Dsl.base ts).1) →
    ((Ty.semsWith Dsl.base ts).2 x y = true ↔ x = y)
  | [], _, (), () => by simp [Ty.semsWith]
  | t :: ts, h, (a, as), (b, bs) => by
    simp only [Ty.plains, Bool.and_eq_true] at h
    have e1 := Ty.beq_plain t h.1 a b
    have e2 := Ty.beq_plains ts h.2 as bs
    show ((Ty.semWith Dsl.base t).2 a b && (Ty.semsWith Dsl.base ts).2 as bs) = true ↔ _
    constructor
    · intro hh
      simp only [Bool.and_eq_true] at hh
      obtain rfl := e1.1 hh.1
      obtain rfl := e2.1 hh.2
      rfl
    · intro hh
      cases hh
      simp [e1.2 rfl, e2.2 rfl]
theorem Ty.beq_plainss : (vs : List (List Ty)) → Ty.plainss vs = true → (x y : (Ty.semAltsWith Dsl.base vs).1) →
    ((Ty.semAltsWith Dsl.base vs).2 x y = true ↔ x = y)
  | [], _, x, _ => nomatch x
  | ts :: vs, h, x, y => by
    simp only [Ty.plainss, Bool.and_eq_true] at h
    rcases x with a | a <;> rcases y with b | b
    · refine (Ty.beq_plains ts h.1 a b).trans ⟨fun e => e ▸ rfl, fun e => ?_⟩
      cases e; rfl
    · exact ⟨fun e => (nomatch e), fun e => by cases e⟩
    · exact ⟨fun e => (nomatch e), fun e => by cases e⟩
    · refine (Ty.beq_plainss vs h.2 a b).trans ⟨fun e => e ▸ rfl, fun e => ?_⟩
      cases e; rfl
end

def duplicates (names : List String) : List String :=
  (names.filter fun n => names.count n > 1).eraseDups

section
variable {r e c : Ty}

/-- What a declaration entry or a handle is. -/
inductive DeclKind where
  | command | query | externalCommand | externalQuery | source
deriving DecidableEq, Repr

/-- The kind as messages and lines name it. -/
def DeclKind.text : DeclKind → String
  | .command => "command"
  | .query => "query"
  | .externalCommand => "external command"
  | .externalQuery => "external query"
  | .source => "source"

/-- Whether an external owns entries of the kind. -/
def DeclKind.isExternal : DeclKind → Bool
  | .externalCommand | .externalQuery => true
  | .command | .query | .source => false

def DeclaredV.kind : DeclaredV r e c → DeclKind
  | .command .. => .command
  | .query .. => .query
  | .externalCommand .. => .externalCommand
  | .externalQuery .. => .externalQuery
  | .source .. => .source

/-- The types that, with the kind and name, make an entry the handle it is. -/
def DeclaredV.types : DeclaredV r e c → List Ty
  | .command x => [r, e, c, x.input, x.rejection]
  | .query x => [r, c, x.input, x.output]
  | .externalCommand _ i o j => [i, o, j]
  | .externalQuery _ i o _ => [i, o]
  | .source _ t => [t]

/-- The types that cross the wire when the handle is used. -/
def DeclaredV.wireTypes : DeclaredV r e c → List Ty
  | .command x => [x.input, x.rejection]
  | .query x => [x.input, x.output]
  | d => d.types

/-- What names a handle: its kind, its name, and the types that make it that handle. -/
structure HandleKey where
  kind : DeclKind
  name : String
  types : List Ty

/-- Whether two keys name one handle. -/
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

/-- The entry's key among the entries of owners of any types. -/
def DeclaredV.key (d : DeclaredV r e c) : HandleKey := ⟨d.kind, d.name, d.types⟩

/-- The entry's key as an own effect or a scenario step names it within its service: by the types that cross the
wire. -/
def DeclaredV.wireKey (d : DeclaredV r e c) : HandleKey := ⟨d.kind, d.name, d.wireTypes⟩

end

/-- What a rejection may be: a custom type of the spec's own, Nil, or Never for a command that never rejects. -/
def Ty.rejectable : Ty → Bool
  | .adt i _ _ => i == PreludeTy.nil.index || i == PreludeTy.never.index || decide (UserDecl i)
  | _ => false

mutual
/-- Some value of a data type, when the type has one. -/
def Ty.default? : (t : Ty) → Option t.den0
  | .int | .span => Option.some (0 : Int)
  | .bool => Option.some true
  | .str => Option.some (default : Str)
  | .list _ | .bag _ => Option.some []
  | .tuple ts => Ty.defaults? ts
  | .fn _ r => (Ty.default? r).map fun d _ => d
  | .adt _ _ vs => Ty.defaultAlt? vs
  | .param _ => Option.some ()
  | .table _ _ => Option.some ⟨[], .nil⟩
  | .point _ => Option.some (0 : Int)
  | .id => Option.some (IdV.fresh 0 default)
  | .dsl k _ => by cases k <;> first | exact Option.some (0 : Nat) | exact Option.some ()
def Ty.defaults? : (ts : List Ty) → Option (Ty.semsWith Dsl.base ts).1
  | [] => Option.some ()
  | t :: ts => do pure (← Ty.default? t, ← Ty.defaults? ts)
def Ty.defaultAlt? : (vs : List (List Ty)) → Option (Ty.semAltsWith Dsl.base vs).1
  | [] => Option.none
  | fs :: vs => match Ty.defaults? fs with
    | Option.some x => Option.some (.inl x)
    | Option.none => (Ty.defaultAlt? vs).map .inr
end

-- Table labels for messages: a field without a label is named by its position.
set_option linter.tazuna.silentDefault false in
/-- The labels of a records type's table, bag and list fields, per variant in order. -/
def collectionFields (T : List TypeDecl) : Ty → List String
  | .adt i _ vs =>
    let decl := variantsAt T i
    vs.zipIdx.flatMap fun (fs, vi) => fs.zipIdx.filterMap fun (f, fi) => match f with
      | .table .. | .bag _ | .list _ => some (((decl[vi]?.bind (·.fields[fi]?)).bind (·.label)).getD s!"{fi}")
      | _ => none
  | _ => []

def Var.isHere {Γ : List Ty} {t : Ty} : Var Γ t → Bool
  | .here => true
  | .there _ => false

section
variable {G : List Ty}

/-- The label and index of the field the expression reads off the innermost variable, where it is written
`x.label`. -/
def ExprAt.fieldOfHere? {Γ : List Ty} {t : Ty} : Expr G Γ t → Option (String × Nat)
  | .field label k _ (.var x) => if x.isHere then some (label, k) else none
  | _ => none

/-- The label and index of the field a function returns of its argument, where it is written `fn(r) { r.label }`, or
names a global so written, by the table `tbl` of each global's field (innermost first). -/
def ExprAt.projection? (tbl : List (Option (String × Nat))) {Γ : List Ty} {t : Ty} : Expr G Γ t → Option (String × Nat)
  | .lam body => body.fieldOfHere?
  | .global v => (tbl[v.idx]?).join
  | _ => none

end

/-- The field each global returns of its argument, innermost first (`ExprAt.projection?`). -/
def Defs.projections {G : List Ty} (defs : Defs G) : List (Option (String × Nat)) := defs.table (·.projection? ·)

/-- The field of the records a bound's collection is, by label and index: its function's source, which must be a
field projection, as a handle's name must be a literal (`Illegal.handleName`), so the field is known without running
the function. -/
def CollectionV.projects {r : Ty} : CollectionV r → Option (String × Nat)
  | .table _ _ f | .bag _ f | .list _ f => f.source.body.projection? f.source.defs.projections
  | .instances .. => none

/-- The label of the field of the records a bound's collection is (`CollectionV.projects`). -/
def CollectionV.reads {r : Ty} (c : CollectionV r) : Option String := c.projects.map (·.1)

/-- The index of the field of the records a bound's collection is, in every variant (`CollectionV.projects`). -/
def CollectionV.field? {r : Ty} (c : CollectionV r) : Option Nat := c.projects.map (·.2)

/-- The collection as messages name it: its field, where its function reads one, or its machine. -/
def CollectionV.text {r : Ty} : CollectionV r → Option String
  | .instances m _ _ => some s!"the instances of {m}"
  | c => c.reads.map (s!"the field {·}")

/-- A command, query, external command or external query handle the program makes: its name when the program writes it
as a string literal, and its types. -/
inductive HandleSite where
  | command (name : Option String) (records event caller input rejection : Ty)
  | query (name : Option String) (records caller input output : Ty)
  | externalCommand (name : Option String) (input output rejection : Ty)
  | externalQuery (name : Option String) (input output : Ty)

namespace HandleSite

def kind : HandleSite → DeclKind
  | .command .. => .command
  | .query .. => .query
  | .externalCommand .. => .externalCommand
  | .externalQuery .. => .externalQuery

def name : HandleSite → Option String
  | .command n .. | .query n .. | .externalCommand n .. | .externalQuery n .. => n

/-- The types that, with the kind and name, make it the handle it is, as `DeclaredV.types` lists them. -/
def types : HandleSite → List Ty
  | .command _ r e c i j => [r, e, c, i, j]
  | .query _ r c i o => [r, c, i, o]
  | .externalCommand _ i o j => [i, o, j]
  | .externalQuery _ i o => [i, o]

/-- The types that cross the wire when the handle is used, as `DeclaredV.wireTypes` lists them. -/
def wireTypes : HandleSite → List Ty
  | .command _ _ _ _ i j => [i, j]
  | .query _ _ _ i o => [i, o]
  | h => h.types

/-- Whether the entry declares the handle named `n`: the same kind, name and types. -/
def declaredBy {r e c : Ty} (h : HandleSite) (n : String) (d : DeclaredV r e c) : Bool :=
  d.key.same ⟨h.kind, n, h.types⟩

/-- Whether the handle names the entry, by the name and the types an own effect of it carries. -/
def names {r e c : Ty} (h : HandleSite) (d : DeclaredV r e c) : Bool :=
  match h.name with
  | some n => d.wireKey.same ⟨h.kind, n, h.wireTypes⟩
  | none => false

theorem names_command {n : String} {r e c i j r' e' c' : Ty} {x : CommandV r' e' c'} :
    (HandleSite.command (some n) r e c i j).names (.command x) = true ↔
      x.name = n ∧ x.input = i ∧ x.rejection = j := by
  simp [names, HandleSite.name, DeclaredV.wireKey, HandleKey.same_iff, DeclaredV.kind, HandleSite.kind,
    DeclaredV.name, DeclaredV.wireTypes, HandleSite.wireTypes]

theorem names_query {n : String} {r c i o r' e' c' : Ty} {x : QueryV r' c'} :
    (HandleSite.query (some n) r c i o).names (.query (e := e') x) = true ↔ x.name = n ∧ x.input = i ∧ x.output = o := by
  simp [names, HandleSite.name, DeclaredV.wireKey, HandleKey.same_iff, DeclaredV.kind, HandleSite.kind,
    DeclaredV.name, DeclaredV.wireTypes, HandleSite.wireTypes]

end HandleSite

def _root_.Tazuna.Ir.ExprAt.lit? {G Γ : List Ty} {t : Ty} : Expr G Γ t → Option String
  | .str s => some s
  | _ => none

/-- The handle `command`, `query`, `external_command` or `external_query` makes with the name `name`. -/
def handleOf (p : Prim) (ts : List Ty) (name : Option String) : Option HandleSite :=
  match p, ts with
  | .externalCommand, [i, o, j] => some (.externalCommand name i o j)
  | .externalQuery, [i, o] => some (.externalQuery name i o)
  | .command, [r, e, c, i, j] => some (.command name r e c i j)
  | .query, [r, c, i, o] => some (.query name r c i o)
  | _, _ => none

/-- The handle a call makes, when it calls `command`, `query`, `external_command` or `external_query`. -/
def handleAt {G Γ : List Ty} {ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps) : Option HandleSite :=
  let name : Option String := match args with
    | .cons e _ => e.lit?
    | .nil => none
  match f with
  | .prim p ts _ => handleOf p ts name
  | _ => none


section
variable {G : List Ty}

def Prim.spanUnit : Prim → Option Int
  | .durationMilliseconds => some 1
  | .durationSeconds => some 1000
  | .durationMinutes => some 60000
  | .durationHours => some 3600000
  | _ => none

/-- A literal a built-in call takes as its first argument. -/
inductive Lit where
  | int (n : Int)
  | str (s : Str)

/-- How a reading sees an argument: a literal, a context's `now`, a duration of a literal amount with its length in
milliseconds, or something else. -/
inductive Arg where
  | lit (l : Lit)
  | now
  | span (ms : Int)
  | other

/-! Each reading below takes the table `tbl` of what each global gives (`Defs.consts`), innermost first, so a constant
named by a `const` or by a function of no arguments reads as the constant written in place. -/

/-- The position of the global a call of no arguments calls. -/
def constCall? {Γ ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps) : Option Nat :=
  match f with
  | .global v => match args with
    | .nil => some v.idx
    | .cons .. => none
  | _ => none

/-- What the table gives for a call of no arguments of a global. -/
def constOf (tbl : List Arg) {Γ ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps) : Option Arg :=
  (constCall? f args).bind (tbl[·]?)

/-- What the table gives for a global named as a value: a `const`'s value. A function named as a value is no constant,
though the table holds what a call of it gives. -/
def globalConst? (tbl : List Arg) {t : Ty} (v : Var G t) : Option Arg :=
  match t with
  | .fn _ _ => none
  | _ => tbl[v.idx]?

/-- The Int an expression of literals, negation, addition, subtraction and multiplication gives. -/
def ExprAt.intConst (tbl : List Arg) {Γ : List Ty} {t : Ty} : Expr G Γ t → Option Int
  | .int n => some n
  | .neg e => (e.intConst tbl).map (- ·)
  | .bin .add l r => return (← l.intConst tbl) + (← r.intConst tbl)
  | .bin .sub l r => return (← l.intConst tbl) - (← r.intConst tbl)
  | .bin .mul l r => return (← l.intConst tbl) * (← r.intConst tbl)
  | .call f args => match constOf tbl f args with
    | some (.lit (.int n)) => some n
    | _ => none
  | .global v => match globalConst? tbl v with
    | some (.lit (.int n)) => some n
    | _ => none
  | _ => none

def ExprAt.litArg? (tbl : List Arg) {Γ : List Ty} {t : Ty} : Expr G Γ t → Option Lit
  | .str s => some (.str s)
  | e@(.call f args) => match constOf tbl f args with
    | some (.lit l) => some l
    | _ => (e.intConst tbl).map .int
  | .global v => match globalConst? tbl v with
    | some (.lit l) => some l
    | _ => none
  | e => (e.intConst tbl).map .int

mutual
/-- The length in milliseconds of a duration of a literal amount: a duration built-in of a literal Int, a
`duration.add` of two such, or a call of a function of no arguments that returns one. An amount may be a `const`. -/
def ExprAt.spanConst (tbl : List Arg) {Γ : List Ty} {t : Ty} : Expr G Γ t → Option Int
  | .call f args => match constOf tbl f args with
    | some (.span ms) => some ms
    | _ => match f, args with
      | .prim p _ _, args => ExprsAt.primSpan tbl p args
      | _, _ => none
  | _ => none
def ExprsAt.primSpan (tbl : List Arg) (p : Prim) {Γ ps : List Ty} : Exprs G Γ ps → Option Int
  | .cons n .nil => return (← p.spanUnit) * (← n.intConst tbl)
  | .cons l (.cons r .nil) => if p == .durationAdd then return (← l.spanConst tbl) + (← r.spanConst tbl) else none
  | _ => none
end

def ExprAt.arg (tbl : List Arg) {Γ : List Ty} {t : Ty} (e : Expr G Γ t) : Arg :=
  match e.litArg? tbl, e.spanConst tbl with
  | some l, _ => .lit l
  | none, some ms => .span ms
  | none, none => match e with
    | .field (i := i) _ k _ _ => if (PreludeTy.all[i]?.bind (·.nowField)) == some k then .now else .other
    | _ => .other

def ExprsAt.args (tbl : List Arg) {Γ ps : List Ty} : Exprs G Γ ps → List Arg
  | .cons e es => e.arg tbl :: es.args tbl
  | .nil => []

/-- What a global defined as `body` gives: a function's, what a call of it with no arguments returns, and a `const`'s,
its value; each a literal or a literal duration. A function's own `now` is no constant. -/
def ExprAt.constArg (tbl : List Arg) {Γ : List Ty} {t : Ty} : Expr G Γ t → Arg
  | .lam body => match body.arg tbl with
    | .now => .other
    | a => a
  | e => e.arg tbl

/-- What each global gives (`ExprAt.constArg`), innermost first. -/
def Defs.consts {G : List Ty} (defs : Defs G) : List Arg := defs.table (·.constArg ·)

inductive PrimUse where
  | call (p : Prim) (args : List Arg)
  | value (p : Prim)

def PrimUse.prim : PrimUse → Prim
  | .call p _ | .value p => p

def primUseAt (tbl : List Arg) (want : Prim → Bool) {Γ : List Ty} {ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r))
    (args : Exprs G Γ ps) : Option PrimUse :=
  match f with
  | .prim p _ _ => if want p then some (.call p (args.args tbl)) else none
  | _ => none

mutual
def ExprAt.primUses (tbl : List Arg) (want : Prim → Bool) {Γ : List Ty} {t : Ty} : Expr G Γ t → List PrimUse
  | .int _ | .str _ | .bool _ | .var _ | .global _ => []
  | .prim p _ _ => if want p then [.value p] else []
  | .ctor _ es | .tuple es => ExprsAt.primUses tbl want es
  | .field _ _ _ e | .index e _ | .not e | .neg e | .lam e => ExprAt.primUses tbl want e
  | .update e p => ExprAt.primUses tbl want e ++ PatchAt.primUses tbl want p
  | .call f args => match primUseAt tbl want f args with
    | some u => u :: ExprsAt.primUses tbl want args
    | none => ExprAt.primUses tbl want f ++ ExprsAt.primUses tbl want args
  | .let_ e body | .bin _ e body => ExprAt.primUses tbl want e ++ ExprAt.primUses tbl want body
  | .case e cs _ => ExprAt.primUses tbl want e ++ ClausesAt.primUses tbl want cs
  | .list items => ItemsAt.primUses tbl want items
  | .close _ env _ _ _ body | .closeEffect _ env _ _ _ _ body => ExprsAt.primUses tbl want env ++ ExprAt.primUses tbl want body
def ExprsAt.primUses (tbl : List Arg) (want : Prim → Bool) {Γ ts : List Ty} : Exprs G Γ ts → List PrimUse
  | .nil => []
  | .cons e es => ExprAt.primUses tbl want e ++ ExprsAt.primUses tbl want es
def ItemsAt.primUses (tbl : List Arg) (want : Prim → Bool) {Γ : List Ty} {t : Ty} : Items G Γ t → List PrimUse
  | .nil => []
  | .cons e es => ExprAt.primUses tbl want e ++ ItemsAt.primUses tbl want es
def PatchAt.primUses (tbl : List Arg) (want : Prim → Bool) {Γ ts : List Ty} : Patch G Γ ts → List PrimUse
  | .nil => []
  | .keep rest => PatchAt.primUses tbl want rest
  | .set e rest => ExprAt.primUses tbl want e ++ PatchAt.primUses tbl want rest
def ClausesAt.primUses (tbl : List Arg) (want : Prim → Bool) {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    Clauses G Γ t r sh ne → List PrimUse
  | .nil => []
  | .cons _ body rest => ExprAt.primUses tbl want body ++ ClausesAt.primUses tbl want rest
  | .guarded _ g body rest => ExprAt.primUses tbl want g ++ ExprAt.primUses tbl want body ++ ClausesAt.primUses tbl want rest
end

end

/-- The uses of the built-ins `want` picks in the spec, outside its model's and scenarios' definitions, which only
`test` runs (`Ty.outsideSteps`). -/
def Defs.primUses (want : Prim → Bool) : {G : List Ty} → Defs G → List PrimUse
  | [], .nil => []
  | _ :: _, .snoc defs t body => defs.primUses want ++ if t.outsideSteps then [] else body.primUses defs.consts want

/-- The outside ids the spec names with `outside_id`: each call's literal name, none where it computes the name. -/
def Defs.outsideNames {G : List Ty} (defs : Defs G) : List (Option Str) :=
  (defs.primUses (· == .outsideId)).map fun
    | .call _ (.lit (.str s) :: _) => some s
    | _ => none

/-- An `outside_id` call of the spec whose name is no string literal (`Illegal.outsideIdName`). -/
def Defs.outsideNameRules {G : List Ty} (defs : Defs G) : List Finding :=
  if defs.outsideNames.any (·.isNone) then
    [(Finding.of .outsideIdName "an outside_id's name is not a string literal; write the id as tazuna.outside_id(\"name\")")]
  else []

def tableKeyAdvice : String :=
  "the solver finds an entry by comparing keys, so make the key Int, String, Date, Id, or a custom type or tuple of these"

/-- The name a trace's event line gives the subscription: its source's name, or `owner.name` where the service
subscribes to another source of that name, as two owners may list sources of one name with other event types. -/
def ServiceV.eventName (v : ServiceV) (sub : SubscriptionV v.event) : String :=
  if (v.subscriptions.filter (·.name == sub.name)).length ≤ 1 then sub.name
  else match sub.source with
    | some o => o ++ "." ++ sub.name
    | none => sub.name

/-- The names the service's event lines give its subscriptions, in their order. -/
def ServiceV.eventNames (v : ServiceV) : List String := v.subscriptions.map v.eventName

/-- Whether a service lists the command or query an own handle names, by the name and the types an own effect of it
carries, as `Step.runOwn` looks it up. Other handles name nothing of the service. -/
def ServiceV.lists (v : ServiceV) (h : HandleSite) : Bool :=
  match h with
  | .command (some _) _ _ c _ _ => (Ty.same c v.caller).isSome && v.commands.any fun x => h.names (.command x)
  | .query (some _) _ c _ _ => (Ty.same c v.caller).isSome && v.queries.any fun x => h.names (.query (e := v.event) x)
  | _ => true

def Least.findings (rows : List Least) : List Finding :=
  rows.filterMap fun r => if r.value < r.least then some r.finding else none

def ServiceV.leasts (v : ServiceV) : List Least :=
  ⟨v.name, "cascade", v.cascade, 0, false⟩ ::
    (v.machines.filterMap fun m => m.bound.map (⟨s!"{v.name}.{m.name}", "late_by_at_most", ·, 0, true⟩)) ++
    v.responses.map fun r => ⟨s!"{v.name}, response {r.name}", "within", r.within, 0, true⟩

/-- The structure rules a service breaks, each rule's findings under its name. -/
structure ServiceFindings where
  inits : List Finding
  wireNames : List Finding
  subscriptionNames : List Finding
  machineNames : List Finding
  reactionNames : List Finding
  owners : List Finding
  wireTypes : List Finding
  stateTypes : List Finding
  unknown : List Finding
  rejections : List Finding
  keys : List Finding
  minimums : List Finding
  scenarioNames : List Finding
  perScenario : List Finding
  tableKeys : List Finding
  responses : List Finding

/-- The rules in the order check reports their findings. -/
def ServiceFindings.rules : List (ServiceFindings → List Finding) :=
  [inits, wireNames, subscriptionNames, machineNames, reactionNames, owners, wireTypes, stateTypes, unknown, rejections,
    keys, minimums, scenarioNames, perScenario, tableKeys, responses]

def ServiceFindings.all (f : ServiceFindings) : List Finding := ServiceFindings.rules.flatMap (· f)

/-- The types the service's own lines carry, each with the words check's findings name it by: its caller, its event,
its commands' inputs and rejections and its queries' inputs and outputs. -/
def ServiceV.lineTypes (v : ServiceV) : List (String × Ty) :=
  [("caller", v.caller), ("event", v.event)] ++
    v.commands.flatMap (fun c => [(c.name ++ " input", c.input), (c.name ++ " rejection", c.rejection)]) ++
    v.queries.flatMap (fun q => [(q.name ++ " input", q.input), (q.name ++ " output", q.output)])

/-- The structure rules the service `v` breaks, whose user types are `T`. -/
def ServiceV.findings (T : List TypeDecl) (v : ServiceV) : ServiceFindings :=
  let requests := v.commands.map (·.name) ++ v.queries.map (·.name)
  let inits := v.machines.filterMap fun m => if (m.instances.fn (v.initial, ())).isEmpty then none else
    some (Finding.of .initialInstances s!"{v.name}.{m.name}: instances gives keys at the initial records, but no instance runs before the first event; make the initial records give none")
  let wireNames := (duplicates requests ++ duplicates (v.sources.map (·.1))).map (fun n =>
    (Finding.of .wireName s!"{v.name}.{n} names more than one request or source"))
  let subscriptionNames := (duplicates v.eventNames).map (fun n =>
    (Finding.of .wireName s!"{v.name}.{n} names more than one subscription, so an event line could not name its source"))
  let machineNames := (duplicates (v.machines.map (·.name))).map (fun n =>
    (Finding.of .wireName s!"{v.name}.{n} names more than one machine, so a clock line could not name its timer"))
  let reactionNames := (duplicates (v.reactions.map (·.name))).map (fun n =>
    (Finding.of .wireName s!"{v.name}.{n} names more than one reaction, so a line could not name the one a request waits for"))
  let owners := v.declarations.filterMap fun
    | .externalCommand n .. | .externalQuery n .. =>
      some (Finding.of .owner s!"{v.name} declares {n}, an external's command or query")
    | _ => none
  let wireList := v.lineTypes ++ v.sources.map (fun (n, t) => (n ++ " event", t))
  let wireTypes := wireList.filterMap
    fun (what, t) => if t.wire then none else some (Finding.of .wireType s!"{v.name}: the {what} type crosses the wire, so it holds no functions")
  let stateList := ("records", v.records) :: v.machines.map fun m => (m.name ++ " state", m.state)
  let stateTypes := stateList.filterMap
    fun (what, t) => if t.wire then none else some (Finding.of .stateType s!"{v.name}: the {what} type is stored state, so it holds no functions")
  let unknown := v.subscriptions.filterMap fun sub =>
    if sub.source.isSome then none
    else some (Finding.of .unknownSource s!"{v.name} subscribes to the source {sub.name}, which no service or external declares with its event type")
  let rejections := v.commands.filterMap fun c => if c.rejection.rejectable then none else
    some (Finding.of .rejection s!"{v.name}.{c.name}: the rejection type is no custom type, Nil or Never")
  let keys := v.machines.filterMap fun m => if m.key.orderable && m.key.ordered T then none else
    some (Finding.of .machineKey s!"{v.name}.{m.name}: the instance key type has no canonical order the solver can compare; use Int, String, Date, Id, Bool, an enumeration, or a tuple or one-variant record of these")
  let minimums := Least.findings v.leasts
  let scenarioNames := (duplicates (v.scenarios.map (·.name))).map fun n =>
    (Finding.of .scenario s!"{v.name}/{n} names more than one scenario")
  let perScenario := v.scenarios.flatMap fun sc =>
    let here := s!"the scenario {v.name}/{sc.name}"
    let fileName := if sc.name.isEmpty || sc.name.contains '/' || sc.name.startsWith "." then
        [(Finding.of .scenario s!"{here} has a name that is no file name")] else []
    let empty := if sc.steps.isEmpty then [(Finding.of .scenario s!"{here} has no step, so test compares nothing")]
      else []
    let steps := sc.steps.zipIdx.filterMap fun (st, k) =>
      let unlisted (kind n : String) := some (Finding.of .scenario s!"{here}: step {k + 1} sends the {kind} {n}, which {v.name} does not declare")
      match st with
      | .command x _ _ _ =>
        if v.commands.any fun c => (DeclaredV.command c).wireKey.same (DeclaredV.command x).wireKey then none
        else unlisted "command" x.name
      | .query x _ _ =>
        if v.queries.any fun q => (DeclaredV.query (e := v.event) q).wireKey.same (DeclaredV.query (e := v.event) x).wireKey then
          none
        else unlisted "query" x.name
      | _ => none
    fileName ++ empty ++ steps
  let tableKeys := (wireList ++ stateList ++ v.machines.map fun m => (m.name ++ " key", m.key)).filterMap
    fun (what, t) => if t.plainKeys then none else
      some (Finding.of .tableKey s!"{v.name}: the {what} type holds a table whose key is no plain value; {tableKeyAdvice}")
  let responses := (duplicates (v.responses.map (·.name))).map fun n =>
    (Finding.of .response s!"{v.name}, response {n}: more than one response has this name")
  { inits, wireNames, subscriptionNames, machineNames, reactionNames, owners, wireTypes, stateTypes, unknown, rejections, keys, minimums, scenarioNames, perScenario,
    tableKeys, responses }

/-- The structure rules an external breaks, each rule's findings under its name. -/
structure ExternalFindings where
  wireNames : List Finding
  owners : List Finding
  wireTypes : List Finding
  rejections : List Finding
  tableKeys : List Finding

/-- The rules in the order check reports their findings. -/
def ExternalFindings.rules : List (ExternalFindings → List Finding) :=
  [wireNames, owners, wireTypes, rejections, tableKeys]

def ExternalFindings.all (f : ExternalFindings) : List Finding := ExternalFindings.rules.flatMap (· f)

/-- The structure rules the external `x` breaks. -/
def ExternalV.findings (x : ExternalV) : ExternalFindings :=
  let all := x.declarations
  let wireNames := (duplicates (all.map (·.name))).map fun n =>
    (Finding.of .wireName s!"{x.name}.{n} is declared more than once")
  let owners := all.filterMap fun
    | .command c => some (Finding.of .owner s!"{x.name} declares {c.name}, a service's command")
    | .query q => some (Finding.of .owner s!"{x.name} declares {q.name}, a service's query")
    | _ => none
  let wireTypes := (all.filter fun d => !d.wireTypes.all Ty.wire).map fun d =>
    (Finding.of .wireType s!"{x.name}.{d.name}: its types cross the wire, so they hold no functions")
  let rejections := all.filterMap fun
    | .externalCommand n _ _ j => if j.rejectable then none else
      some (Finding.of .rejection s!"{x.name}.{n}: the rejection type is no custom type, Nil or Never")
    | _ => none
  let tableKeys := (all.filter fun d => !d.wireTypes.all Ty.plainKeys).map fun d =>
    (Finding.of .tableKey s!"{x.name}.{d.name}: its types hold a table whose key is no plain value; {tableKeyAdvice}")
  { wireNames, owners, wireTypes, rejections, tableKeys }

/-- The structure rules a spec breaks, each rule's findings under its name. -/
structure SpecFindings where
  tagLabels : List Finding
  topNames : List Finding
  sharedOwners : List Finding
  perService : List Finding
  perExternal : List Finding
  unknownHandles : List Finding
  unlistedSends : List Finding
  capturedKeys : List Finding

/-- The rules in the order check reports their findings. -/
def SpecFindings.rules : List (SpecFindings → List Finding) :=
  [tagLabels, topNames, sharedOwners, perService, perExternal, unknownHandles, unlistedSends, capturedKeys]

def SpecFindings.all (f : SpecFindings) : List Finding := SpecFindings.rules.flatMap (· f)

/-- The structure rules `s` breaks, by rule, whose user types are `T` and whose program makes `handles` and keeps
functions at the sites `P`, and whose service `v`'s own sends can name the handles `sent v`, with a message naming
the definition. -/
def SpecV.findings (T : List TypeDecl) (s : SpecV) (handles : List HandleSite) (P : List AnySite)
    (sent : ServiceV → List HandleSite) : SpecFindings :=
  let tagLabels := T.flatMap fun d => d.variants.filterMap fun var =>
    if var.fields.any (·.label == some "tag") then
      some (Finding.of .tagLabel s!"{d.name}.{var.name} has a field labelled tag, the key its variant's name sits under on the wire; rename the field")
    else none
  let names := s.services.map (·.name) ++ s.externals.map (·.name)
  let topNames := (duplicates names).map fun n => (Finding.of .wireName s!"{n} names more than one service or external")
  -- Each entry as its owner, kind, name and types: the entries of services and externals are typed apart.
  let entries : List (String × HandleKey) :=
    s.services.flatMap (fun v => v.declarations.map fun d => (v.name, d.key)) ++
      s.externals.flatMap fun x => x.declarations.map fun d => (x.name, d.key)
  let sharedOwners := (entries.zipIdx.filterMap fun ((o, key), k) =>
    match (entries.take k).find? fun (o', key') => o' != o && key.same key' with
    | some (o', _) => some (Finding.of .owner s!"{o'} and {o} both declare the {key.kind.text} {key.name}")
    | none => none)
  let perService := s.services.flatMap fun v => (v.findings T).all
  let perExternal := s.externals.flatMap (·.findings.all)
  -- Each service's `declared` lists every external's declarations; reading it, not `s.externals`, checks the list the
  -- step encodes requests from.
  let unknownHandles := handles.filterMap fun h => match h.name with
    | none => some (Finding.of .handleName s!"one {h.kind.text} handle's name is no string literal; write it as one, so check can see which request it names")
    | some n =>
      if !h.kind.isExternal || s.services.all fun v => v.declared.any fun (_, d) => h.declaredBy n d then none
      else some (Finding.of .unknownHandle s!"no external declares the {h.kind.text} {n} with these types; add it to an external's declares")
  -- An own effect runs the command or query its service lists by the effect's name and types, so a service sends only
  -- what it lists; another service's command would run on records it does not own.
  let unlistedSends := s.services.flatMap fun v => (sent v).filterMap fun h => match h.name with
    | some n => if v.lists h then none else
      some (Finding.of .unknownHandle s!"{v.name} sends the {h.kind.text} {n}, which it does not declare with these types; add it to {v.name}'s declares")
    | none => none
  let capturedKeys := (dataSites P).filterMap fun ⟨Γ, _, site⟩ => if (Ty.tuple Γ).plainKeys then none else
    some (Finding.of .tableKey s!"{site.site.global}: a function a structure value keeps captures a table whose key is no plain value; {tableKeyAdvice}")
  { tagLabels, topNames, sharedOwners, perService, perExternal, unknownHandles, unlistedSends, capturedKeys }

/-- Every broken structure rule of `s`, whose user types are `T` and whose program makes `handles` and keeps functions
at the sites `P`, and whose service `v`'s own sends can name the handles `sent v`, with a message naming the
definition. -/
def SpecV.illegal (T : List TypeDecl) (s : SpecV) (handles : List HandleSite) (P : List AnySite)
    (sent : ServiceV → List HandleSite) : List Finding :=
  (s.findings T handles P sent).all.eraseDups

/-- Findings of no rule leave none of each rule. -/
theorem nil_of_rules {F β : Type} {rules : List (F → List β)} {f : F} (h : rules.flatMap (· f) = []) {r : F → List β}
    (hr : r ∈ rules) : r f = [] :=
  List.flatMap_eq_nil_iff.1 h r hr

/-- Whether the entry is an input kind of the service: a command or query it declares, a source it subscribes to, or an
external command or query whose answers it may receive. A command or query compares by its key, types included, so
another service's command or query of the same name is none of the service's. -/
def ServiceV.inputKind {r e c : Ty} (v : ServiceV) : DeclaredV r e c → Bool
  | .source n t => v.subscriptions.any fun sub => sub.name == n && (Ty.same sub.event t).isSome
  | d@(.command _) | d@(.query _) => v.declarations.any (·.key.same d.key)
  | d => v.declared.any fun (_, d') => d'.key.same d.key

/-- A declaration an input kind comes from as lines and messages name it: its kind, and its name after its owner's
where a service or external other than the one checked declares it, as `event orders.Placed` names a source. -/
def DeclKind.named (k : DeclKind) : Option String → String → String
  | some o, n => s!"{k.text} {o}.{n}"
  | none, n => s!"{k.text} {n}"

/-- The owner of what the value set is of, for the service `v`: a source's owner as `v`'s subscription to it names it,
by the source's name and event type as `spec` resolves it, or the external that declares the command or query with its
types; none for `v`'s own command or query. Two owners may declare entries of one kind and name with other types, so
the types tell the owner. -/
def ValuesV.owner (v : ServiceV) (vs : ValuesV) : Option String :=
  match vs.input with
  | .source n t => (v.subscriptions.find? fun sub => sub.name == n && (Ty.same sub.event t).isSome).bind (·.source)
  | d => (v.declared.find? fun (_, d') => d'.key.same d.key).map (·.1)

/-- The input kind the value set is of, as lines and messages name it (`DeclKind.named`). -/
def ValuesV.text (v : ServiceV) (vs : ValuesV) : String := vs.input.kind.named (vs.owner v) vs.input.name

def ModelV.leasts (m : ModelV) : List Least :=
  ⟨"", "resource_limit", m.resourceLimit, 1, false⟩ :: m.budgets.map (fun b => ⟨"", b.measure.dslName, b.atMost, 0, false⟩) ++
    m.scopes.flatMap fun sc =>
    let bound (name : String) (value : Int) : Least := ⟨s!"{sc.service}, bounds", name, value, 0, false⟩
    [bound "at_most" sc.atMost] ++
      sc.except.map (fun c => bound (match c.of.text with
        | some t => s!"bound of {t} at_most"
        | none => "bound at_most") c.atMost) ++
      let ex (name : String) (value least : Int) (ms : Bool) : Least := ⟨s!"{sc.service}, explore", name, value, least, ms⟩
      [ex "depth" sc.exploreDepth 0 false, ex "states" sc.exploreStates 1 false,
        ex "items_at_most" sc.itemsAtMost 0 false] ++
      sc.waits.zipIdx.map (fun (w, k) => ex s!"waits[{k + 1}]" w 1 true) ++
      (sc.values.flatMap fun vs => vs.domains.filterMap fun
        | .outsideIds n => some (ex s!"outside_ids of the {vs.input.kind.text} {vs.input.name}" n 1 false)
        | _ => none) ++
      [⟨s!"{sc.service}, search", "steps", sc.steps, 1, false⟩]

/-- Every broken rule of the model's own, whose user types are `T`: its scopes against the services of `spec`, each bound
of a collection field or machine of the service and at most one per collection, and no number below its least value. -/
def ModelV.illegal (T : List TypeDecl) (spec : SpecV) (m : ModelV) : List Finding :=
  let services := spec.services.map (·.name)
  let limit := Least.findings m.leasts ++ (duplicates (m.budgets.map (·.measure.dslName))).map fun n =>
    (Finding.of .model s!"the model's budgets list {n} more than once")
  let unknown := (m.scopes.filter fun sc => !services.contains sc.service).map fun sc =>
    (Finding.of .model s!"a scope names {sc.service}, which the spec does not define")
  let perService := spec.services.flatMap fun v =>
    match m.scopes.filter (·.service == v.name) with
    | [] => [(Finding.of .model s!"{v.name} has no scope; give it one in the model's scopes")]
    | [sc] =>
      let records := if sc.except.isEmpty || (Ty.same sc.records v.records).isSome then [] else
        [(Finding.of .model s!"{v.name}: the scope's bounds read records of another type than the service's")]
      let values := (sc.values.filter fun vs => !v.inputKind vs.input).map (fun vs =>
          (Finding.of .model s!"{v.name}: the values of the {vs.text v} are of no input kind of the service")) ++
        (duplicates (sc.values.map (·.text v))).map (fun n =>
          (Finding.of .model s!"{v.name}: more than one value set is of the {n}")) ++
        (sc.values.flatMap fun vs => (duplicates (vs.domains.map (·.leaf.name))).map fun t =>
          (Finding.of .model s!"{v.name}: the values of the {vs.text v} try {t}s more than once"))
      let b := sc.boundsOf v
      let fields := collectionFields T v.records
      let named := b.except.map fun c => match c.of with
        | .instances m _ _ => if v.machines.any (·.name == m) then c.of.text else none
        | _ => if (c.of.reads.filter fields.contains).isSome then c.of.text else none
      let boundFindings := (duplicates (named.filterMap id)).map (fun t =>
          Finding.of .bounds s!"{v.name}: more than one bound names {t}") ++
        ((b.except.zip named).filterMap fun (c, n) => if n.isSome then none else some (match c.of with
          | .instances m _ _ => Finding.of .bounds s!"{v.name}: machine_instances names {m}, which is no machine of the service"
          | _ => Finding.of .bounds s!"{v.name}: a bound's field function reads no field of the records"))
      records ++ values ++ boundFindings
    | _ => [(Finding.of .model s!"{v.name} has more than one scope")]
  limit ++ unknown ++ perService

/-- A model with no finding gives every service of its spec a scope. -/
theorem ModelV.scopeOf_isSome {T : List TypeDecl} {spec : SpecV} {m : ModelV} (h : m.illegal T spec = []) :
    ∀ v ∈ spec.services, (m.scopeOf v).isSome := by
  intro v hv
  simp only [ModelV.illegal] at h
  have hv' := List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).2 v hv
  unfold ModelV.scopeOf
  cases hf : m.scopes.filter (·.service == v.name) with
  | nil => simp [hf] at hv'
  | cons sc rest =>
    have hsc : sc ∈ m.scopes.filter (·.service == v.name) := by simp [hf]
    rw [List.mem_filter] at hsc
    exact List.find?_isSome.2 ⟨sc, hsc.1, hsc.2⟩

section
variable {G : List Ty}

def ExprAt.strLit? {Γ : List Ty} {t : Ty} : Expr G Γ t → Option String
  | .str s => some s.1
  | _ => none

/-- The first expression's text where it is a string literal. -/
def ExprsAt.headStr? {Γ : List Ty} {ts : List Ty} : Exprs G Γ ts → Option String
  | .cons e _ => e.strLit?
  | .nil => none

/-- A rule's name as written: the literal of a rule written as the tuple `#("name", cond)`. -/
def ExprAt.ruleName? {Γ : List Ty} {t : Ty} : Expr G Γ t → Option String
  | .tuple es => es.headStr?
  | _ => none

/-- The names of a list literal's rules: each one's literal, or none. -/
def ItemsAt.ruleNames {Γ : List Ty} {t : Ty} : Items G Γ t → List (Option String)
  | .nil => []
  | .cons e es => e.ruleName? :: es.ruleNames

/-- The names of the rules a list expression gives: its items' where it is a list literal, after any `let`s, else one
computed name. -/
def ExprAt.ruleNames {Γ : List Ty} {t : Ty} : Expr G Γ t → List (Option String)
  | .list items => items.ruleNames
  | .let_ _ body => body.ruleNames
  | _ => [none]

/-- The names of the rules a function gives, read off its body where it is a lambda, and by the table `tbl` of what
each global gives (innermost first) where it names a module function; else one computed name. -/
def ExprAt.lamRuleNames (tbl : List (List (Option String))) {Γ : List Ty} {t : Ty} : Expr G Γ t → List (Option String)
  | .lam body => body.ruleNames
  | .global v => match tbl[v.idx]? with
    | some ns => ns
    | none => [none]
  | _ => [none]

end

/-- The names of the rules each global gives as a function, innermost first, each read off its body by the entries
before it (`ExprAt.lamRuleNames`): so `invariants: invariants`, naming a module function, gives the rules that
function's body names. -/
def Defs.ruleTable {G : List Ty} (defs : Defs G) : List (List (Option String)) := defs.table (·.lamRuleNames ·)

/-- The names of the rules a kept function gives, read off its source as `Step.broken` reads them: each rule's
literal, none for a rule whose name is no literal. -/
def Fun.written {t : Ty} (f : Fun t) : List (Option String) := f.source.body.lamRuleNames f.source.defs.ruleTable

/-- Whether every rule the kept function gives is named by a string literal (`Illegal.computedRuleName`). -/
def Fun.literal {t : Ty} (f : Fun t) : Bool := f.written.all Option.isSome

/-- The literal names of the rules a kept function gives. -/
def Fun.ruleNames {t : Ty} (f : Fun t) : List String := f.written.filterMap id

/-- Whether every rule of the service, its machines, commands and queries is named by a string literal: check's
computedRuleName rule. -/
def ServiceV.literalRules (v : ServiceV) : Bool :=
  v.invariants.literal && v.machines.all (·.invariants.literal) &&
    v.commands.all (fun c => c.accepts.literal && c.ensures.literal) && v.queries.all (·.accepts.literal)

/-- The service's rules whose name is no string literal (`Illegal.computedRuleName`), and the rules that share a
name with another rule of their owner (`Illegal.ruleName`): two such rules are one name that two conditions break, so
a line naming it cannot tell which. -/
def ServiceV.ruleNameRules (v : ServiceV) : List Finding :=
  let check {t : Ty} (owner what : String) (f : Fun t) : List Finding :=
    (if f.literal then [] else
      [(Finding.of .computedRuleName s!"{owner}: an {what}'s name is not a string literal; write the rule as #(\"name\", holds)")]) ++
    (duplicates f.ruleNames).map fun n => (Finding.of .ruleName s!"{owner}: more than one {what} is named {n}")
  check v.name "invariant" v.invariants ++
    v.machines.flatMap (fun m => check s!"{v.name}.{m.name}" "invariant" m.invariants) ++
    v.commands.flatMap (fun c => check s!"{v.name}.{c.name}" "accepts rule" c.accepts ++
      check s!"{v.name}.{c.name}" "ensures rule" c.ensures) ++
    v.queries.flatMap fun q => check s!"{v.name}.{q.name}" "accepts rule" q.accepts

/-- Pairs of distinct names that are one name once ASCII letters are lowered, each pair once. -/
def caseTwins (names : List String) : List (String × String) :=
  let ns := names.eraseDups
  ns.zipIdx.filterMap fun (n, k) => ((ns.take k).find? (·.toLower == n.toLower)).map (·, n)

/-- The names that differ only by ASCII case where a file path holds them (`Illegal.caseName`): services and externals,
each service's requests, machines, responses, scenarios and each owner's rules, each external's entries, and the
variants of each custom type; and a name that folds to `event`, `then` or `and` without being it. No proof reads the
rule: it keeps two trace or snapshot files apart on a file system that folds case, which `traceFile_inj`, proved for
exact strings, does not cover. -/
def SpecV.caseNameRules (T : List TypeDecl) (s : SpecV) : List Finding :=
  let twins (owner what : String) (names : List String) : List Finding :=
    (caseTwins names).map fun (a, b) => (Finding.of .caseName
      s!"{owner}: the {what} names {a} and {b} differ only by case, so a file system that folds case holds their files as one")
  -- A name spelled exactly as a word a file path parts its names by is escaped (`leadName`, `pairName`, `andName`);
  -- one that is that word only once case is folded is not, so it is refused.
  let names := s.services.map (·.name) ++ s.externals.map (·.name) ++
    s.externals.flatMap (fun x => x.declarations.map (·.name)) ++ T.flatMap (fun d => d.variants.map (·.name)) ++
    s.services.flatMap fun v => v.commands.map (·.name) ++ v.queries.map (·.name) ++ v.machines.map (·.name)
  let words := (names.eraseDups.filter fun n => ["event", "then", "and"].any fun w => n != w && n.toLower == w).map
    fun n => (Finding.of .caseName
      s!"{n} is a word trace files part their names by once case is folded, so a file system that folds case could read it as that word")
  words ++ twins "the spec" "service and external" (s.services.map (·.name) ++ s.externals.map (·.name)) ++
    s.externals.flatMap (fun x => twins x.name "entry" (x.declarations.map (·.name))) ++
    T.flatMap (fun d => twins d.name "variant" (d.variants.map (·.name))) ++
    s.services.flatMap fun v =>
      twins v.name "request" (v.commands.map (·.name) ++ v.queries.map (·.name)) ++
      twins v.name "machine" (v.machines.map (·.name)) ++
      twins v.name "response" (v.responses.map (·.name)) ++
      twins v.name "scenario" (v.scenarios.map (·.name)) ++
      twins v.name "invariant" v.invariants.ruleNames ++
      v.machines.flatMap (fun m => twins s!"{v.name}.{m.name}" "invariant" m.invariants.ruleNames) ++
      v.commands.flatMap (fun c => twins s!"{v.name}.{c.name}" "accepts rule" c.accepts.ruleNames ++
        twins s!"{v.name}.{c.name}" "ensures rule" c.ensures.ruleNames) ++
      v.queries.flatMap fun q => twins s!"{v.name}.{q.name}" "accepts rule" q.accepts.ruleNames

/-- A service with no ruleName or computedRuleName finding names every rule by a literal. -/
theorem ServiceV.literalRules_of_ruleNameRules (v : ServiceV) (h : v.ruleNameRules = []) : v.literalRules = true := by
  simp only [ServiceV.ruleNameRules, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  simp only [ServiceV.literalRules, Bool.and_eq_true, List.all_eq_true]
  have hc {b : Bool} {x : Finding} (e : (if b = true then [] else [x]) = []) : b = true := by
    cases b <;> simp_all
  obtain ⟨⟨⟨hi, hm⟩, hcs⟩, hq⟩ := h
  exact ⟨⟨⟨hc hi.1, fun m hmm => hc (hm m hmm).1⟩, fun c hcc => ⟨hc (hcs c hcc).1.1, hc (hcs c hcc).2.1⟩⟩,
    fun q hqq => hc (hq q hqq).1⟩

end Tazuna.Ir
