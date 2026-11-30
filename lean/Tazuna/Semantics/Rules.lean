import Tazuna.Semantics.Eval
import Tazuna.Semantics.Order

/-! The structure rules: what a spec's structure must satisfy before any step runs. Each broken rule is one finding,
named after the definition that breaks it. -/

namespace Tazuna.Ir

/-- The structure rules. -/
inductive Illegal where
  /-- Two services or externals share a name, or two commands or queries of one service, or two machines of one
  service, or two entries of one external, or a service subscribes to one source's event twice: an in line names what
  it asks or reports by these names, so each must pick one. -/
  | wireName
  /-- A service declares an external's command or query, or an external a service's; or two owners declare the same
  handle (same kind, name and types). -/
  | owner
  /-- A subscription names a source that no service or external lists with that name and event type. -/
  | unknownSource
  /-- In a model's scope, a table field of the service's records has no `create` bound or more than one, or a `create`'s
  function is not written `fn(r) { r.field }` for a table field. -/
  | creates
  /-- A type that crosses the wire holds a function or a fresh-id source. -/
  | wireType
  /-- The records type or a machine's state type holds a function or a fresh-id source: the state is durable data, so
  every value of it can be written down, as a wire value can. -/
  | stateType
  /-- A bound is negative: the service's `cascade` or a machine's `late_by_at_most`, or in a model's scope `others_at_most` or a `create`'s `at_most`;
  or the scope's `steps` is below 1. -/
  | bounds
  /-- A scenario step sends a request its service does not declare, two scenarios of a service share a name, or a
  scenario's name is no file name. -/
  | scenario
  /-- A command's rejection type is neither a custom type, Nil nor Never: a rejection names its reason in a type of
  the spec's own, and Never says the command never rejects. -/
  | rejection
  /-- A machine's instance key type has no order the solver can encode (`Ty.orderable`): the canonical order of the
  keys decides which instance reacts, starts and fires first, so the step encoding must compare keys. -/
  | machineKey
  /-- The program makes an external command or query handle that no external declares with its name and types: an
  effect may request only what an external declares. -/
  | unknownHandle
  /-- The program makes a command, query, external command or external query handle whose name is no string literal:
  a wire name is written once where it is defined, so check and the step encoding see which request a handle names. -/
  | handleName
  /-- A table inside the stored state, a type that crosses the wire or the values a kept function captures has a key
  that is no plain value (`Ty.plain`): an entry is found by comparing keys, which the solver does on plain values. -/
  | tableKey
  /-- Two responses of a service share a name, or a response's `within` is negative: a response line names its
  target by the response's name, and a deadline before the opening event is no deadline. -/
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
  create bounds read records of another type than its service's; a value set names no input kind of its service, or
  one input kind twice, or one leaf type twice; or the resource limit, `explore_states`, a wait or a count of
  `outside_ids` is below 1, or `explore_depth` below 0. The scope is what prove, explore and search check a service in,
  so each service has exactly one, and every value it holds is one they can use. -/
  | model
deriving Repr, DecidableEq

namespace Illegal

def all : List Illegal :=
  [wireName, owner, unknownSource, creates, wireType, stateType, bounds, scenario, rejection, machineKey, unknownHandle,
    handleName, tableKey, response, ruleName, computedRuleName, tagLabel, caseName, callers, initialInstances,
    outsideIdName, model]

theorem mem_all (k : Illegal) : k ∈ all := by cases k <;> simp [all]

def name : Illegal → String
  | wireName => "wireName"
  | owner => "owner"
  | unknownSource => "unknownSource"
  | creates => "creates"
  | wireType => "wireType"
  | stateType => "stateType"
  | bounds => "bounds"
  | scenario => "scenario"
  | rejection => "rejection"
  | machineKey => "machineKey"
  | unknownHandle => "unknownHandle"
  | handleName => "handleName"
  | tableKey => "tableKey"
  | response => "response"
  | ruleName => "ruleName"
  | computedRuleName => "computedRuleName"
  | tagLabel => "tagLabel"
  | caseName => "caseName"
  | callers => "callers"
  | initialInstances => "initialInstances"
  | outsideIdName => "outsideIdName"
  | model => "model"

end Illegal

mutual
/-- Whether values of a type can cross the wire: data without functions or fresh-id sources. -/
def Ty.wire : Ty → Bool
  | .int | .str | .param _ | .point _ | .id | .span | .bool => true
  | .list t | .bag t => Ty.wire t
  | .tuple ts => Ty.wires ts
  | .fn .. | .dsl .. => false
  | .adt _ _ vs => Ty.wiress vs
  | .table k v => Ty.wire k && Ty.wire v
def Ty.wires : List Ty → Bool
  | [] => true
  | t :: ts => Ty.wire t && Ty.wires ts
def Ty.wiress : List (List Ty) → Bool
  | [] => true
  | ts :: vs => Ty.wires ts && Ty.wiress vs
end

-- A field without a label is keyed by its position, as Gleam writes it.
set_option linter.tazuna.silentDefault false in
/-- The keys a variant's fields sit under: their labels, or their positions. -/
def fieldKeys (fs : List Field) : List String :=
  fs.zipIdx.map fun (f, k) => f.label.getD (toString k)

/-- Whether a variant can be written: its name finds it first among the variants, and its keys are distinct and none
is `tag`. -/
def writable (decl : List Variant) (k : Nat) (var : Variant) : Bool :=
  decl.findIdx? (·.name == var.name) == some k && (fieldKeys var.fields).Nodup && !(fieldKeys var.fields).contains "tag"

section
variable (T : List TypeDecl)

-- A type index past the table has no variants, so no variant passes.
set_option linter.tazuna.silentDefault false in
mutual
/-- Whether every value of the type has a wire form once its ids have names: no function, type variable or fresh-id
source, Nil as the prelude declares it, and every variant of a custom type `writable` with a key for each
field. -/
def Ty.encodes : Ty → Bool
  | .int | .str | .point _ | .id | .span | .bool => true
  | .list t | .bag t => Ty.encodes t
  | .tuple ts => Ty.encodess ts
  | .adt 0 _ _ => false
  | .adt 1 _ vs => match vs with
    | [[]] => true
    | _ => false
  | .adt (i + 2) _ vs => Ty.encodesAlts (variantsAt T (i + 2)) 0 vs
  | .table k v => Ty.encodes k && Ty.encodes v
  | .fn .. | .param _ | .dsl .. => false
def Ty.encodess : List Ty → Bool
  | [] => true
  | t :: ts => Ty.encodes t && Ty.encodess ts
/-- The variants `vs`, which are the declaration's variants from index `k` on. -/
def Ty.encodesAlts (decl : List Variant) (k : Nat) : List (List Ty) → Bool
  | [] => true
  | fs :: vs => (match decl[k]? with
      | .some d => Ir.writable decl k d && (fieldKeys d.fields).length == fs.length
      | .none => false) && Ty.encodess fs && Ty.encodesAlts decl (k + 1) vs
end

end

mutual
/-- Whether the solver compares values of a type by terms (`Tazuna.Smt.ordOf?`): Ints, dates, strings and ids, Bool and
enumerations, and tuples and one-variant records of such types. -/
def Ty.orderable : Ty → Bool
  | .int | .point _ | .str | .id | .span | .bool => true
  | .tuple ts => Ty.orderables ts
  | .adt _ _ [fs] => Ty.orderables fs
  | .adt _ _ vs => vs.all (·.isEmpty)
  | _ => false
def Ty.orderables : List Ty → Bool
  | [] => true
  | t :: ts => Ty.orderable t && Ty.orderables ts
end

mutual
/-- Whether `==` on the type is equality of values: no list, bag, table, function or type parameter inside. -/
def Ty.plain : Ty → Bool
  | .int | .str | .point _ | .id | .span | .bool => true
  | .tuple ts => Ty.plains ts
  | .adt _ _ vs => Ty.plainss vs
  | _ => false
def Ty.plains : List Ty → Bool
  | [] => true
  | t :: ts => Ty.plain t && Ty.plains ts
def Ty.plainss : List (List Ty) → Bool
  | [] => true
  | ts :: vs => Ty.plains ts && Ty.plainss vs
end

mutual
/-- Whether every table inside a value of the type has a plain key (`Ty.plain`). -/
def Ty.plainKeys : Ty → Bool
  | .list t | .bag t => Ty.plainKeys t
  | .tuple ts => Ty.plainKeyss ts
  | .adt _ _ vs => Ty.plainKeysss vs
  | .table k v => Ty.plain k && Ty.plainKeys v
  | _ => true
def Ty.plainKeyss : List Ty → Bool
  | [] => true
  | t :: ts => Ty.plainKeys t && Ty.plainKeyss ts
def Ty.plainKeysss : List (List Ty) → Bool
  | [] => true
  | ts :: vs => Ty.plainKeyss ts && Ty.plainKeysss vs
end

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

mutual
theorem Ty.plain_of_orderable : (t : Ty) → t.orderable = true → t.plain = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .tuple ts, h => Ty.plains_of_orderables ts h
  | .adt _ _ vs, h => by
    rcases vs with _ | ⟨fs, _ | ⟨gs, ws⟩⟩
    · rfl
    · simp only [Ty.orderable] at h
      simp [Ty.plain, Ty.plainss, Ty.plains_of_orderables fs h]
    · simp only [Ty.orderable, List.all_cons, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
      obtain ⟨rfl, rfl, hw⟩ := h
      simp only [Ty.plain, Ty.plainss, Ty.plains, Bool.true_and]
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        rw [hw w (by simp)]
        exact ih fun x hx => hw x (by simp [hx])
  | .list _, h | .bag _, h | .table .., h | .fn .., h | .param _, h | .dsl .., h => by simp [Ty.orderable] at h
theorem Ty.plains_of_orderables : (ts : List Ty) → Ty.orderables ts = true → Ty.plains ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.orderables, Bool.and_eq_true] at h
    simp [Ty.plains, Ty.plain_of_orderable t h.1, Ty.plains_of_orderables ts h.2]
end

/-- The names that occur more than once. -/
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

/-- Whether two entries, of owners of any types, are one handle. -/
def DeclaredV.same {r' e' c' : Ty} (a : DeclaredV r e c) (b : DeclaredV r' e' c') : Bool :=
  a.kind == b.kind && a.name == b.name && (Ty.sames a.types b.types).isSome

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
  | .id => Option.some (IdV.fresh 0 0)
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
/-- The labels of a records type's table fields, per variant in order. A table whose key or value type has no value
never holds an entry, so it is left out. -/
def tableFields (T : List TypeDecl) : Ty → List String
  | .adt i _ vs =>
    let decl := variantsAt T i
    vs.zipIdx.flatMap fun (fs, vi) => fs.zipIdx.filterMap fun (f, fi) => match f with
      | .table kt vt => if (Ty.default? kt).isSome && (Ty.default? vt).isSome then
          some (((decl[vi]?.bind (·.fields[fi]?)).bind (·.label)).getD s!"{fi}") else none
      | _ => none
  | _ => []

/-- Whether the variable is the innermost one. -/
def Var.isHere {Γ : List Ty} {t : Ty} : Var Γ t → Bool
  | .here => true
  | .there _ => false

section
variable {G : List Ty}

/-- The label of the field the expression reads off the innermost variable, where it is written `x.label`. -/
def Expr.fieldOfHere? {Γ : List Ty} {t : Ty} : Expr G Γ t → Option String
  | .field label _ _ (.var x) => if x.isHere then some label else none
  | _ => none

/-- The label of the field a function returns of its argument, where it is written `fn(r) { r.label }`. -/
def Expr.projection? {Γ : List Ty} {t : Ty} : Expr G Γ t → Option String
  | .lam body => body.fieldOfHere?
  | _ => none

end

/-- The table field of the records a create reads: its function's source, which must be a field projection, as a
handle's name must be a literal (`Illegal.handleName`), so the field is known without running the function. -/
def CreateV.reads {r : Ty} (c : CreateV r) : Option String := c.table.body.projection?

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

/-- Whether the entry declares the handle named `n`: the same kind, name and types. -/
def declaredBy {r e c : Ty} (h : HandleSite) (n : String) (d : DeclaredV r e c) : Bool :=
  d.kind == h.kind && d.name == n && (Ty.sames d.types h.types).isSome

end HandleSite

def _root_.Tazuna.Ir.Expr.lit? {G Γ : List Ty} {t : Ty} : Expr G Γ t → Option String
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

mutual
/-- The handles an expression makes, nested functions included. -/
def Expr.handles {Γ : List Ty} {t : Ty} : Expr G Γ t → List HandleSite
  | .int _ | .str _ | .bool _ | .var _ | .global _ => []
  -- A handle built-in passed as a value names whatever its caller gives it, which check cannot see.
  | .prim p ts _ => (handleOf p ts none).toList
  | .ctor _ es | .tuple es => Exprs.handles es
  | .field _ _ _ e | .index e _ | .not e | .neg e | .lam e => Expr.handles e
  | .update e p => Expr.handles e ++ Patch.handles p
  | .call f args => match handleAt f args with
    | some h => h :: Exprs.handles args
    | none => Expr.handles f ++ Exprs.handles args
  | .let_ e body | .bin _ e body => Expr.handles e ++ Expr.handles body
  | .case e cs _ => Expr.handles e ++ Clauses.handles cs
  | .list items => Items.handles items
  | .close _ env _ _ body | .closeEffect _ env _ _ body => Exprs.handles env ++ Expr.handles body
def Exprs.handles {Γ ts : List Ty} : Exprs G Γ ts → List HandleSite
  | .nil => []
  | .cons e es => Expr.handles e ++ Exprs.handles es
def Items.handles {Γ : List Ty} {t : Ty} : Items G Γ t → List HandleSite
  | .nil => []
  | .cons e es => Expr.handles e ++ Items.handles es
def Patch.handles {Γ ts : List Ty} : Patch G Γ ts → List HandleSite
  | .nil => []
  | .keep rest => Patch.handles rest
  | .set e rest => Expr.handles e ++ Patch.handles rest
def Clauses.handles {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses G Γ t r sh ne → List HandleSite
  | .nil => []
  | .cons _ body rest => Expr.handles body ++ Clauses.handles rest
  | .guarded _ g body rest => Expr.handles g ++ Expr.handles body ++ Clauses.handles rest
end

end

/-- Every handle a program makes. -/
def Defs.handles : {G : List Ty} → Defs G → List HandleSite
  | [], .nil => []
  | _ :: _, .snoc defs _ body => defs.handles ++ body.handles

section
variable {G : List Ty}

/-- A literal a built-in call takes as its first argument. -/
inductive Lit where
  | int (n : Int)
  | str (s : Str)

/-- The Int an expression of literals, negation, addition, subtraction and multiplication gives. -/
def Expr.intConst {Γ : List Ty} {t : Ty} : Expr G Γ t → Option Int
  | .int n => some n
  | .neg e => e.intConst.map (- ·)
  | .bin .add l r => return (← l.intConst) + (← r.intConst)
  | .bin .sub l r => return (← l.intConst) - (← r.intConst)
  | .bin .mul l r => return (← l.intConst) * (← r.intConst)
  | _ => none

/-- The first argument where it is a literal, an Int one written as arithmetic on literals included. -/
def Exprs.firstLit {Γ ps : List Ty} : Exprs G Γ ps → Option Lit
  | .cons (.str s) _ => some (.str s)
  | .cons e _ => e.intConst.map .int
  | .nil => none

/-- The call's built-in where `want` picks it, with its first argument where that is a literal. -/
def primUseAt (want : Prim → Bool) {Γ : List Ty} {ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r))
    (args : Exprs G Γ ps) : Option (Prim × Option Lit) :=
  match f with
  | .prim p _ _ => if want p then some (p, args.firstLit) else none
  | _ => none

mutual
/-- Each use of a built-in `want` picks, nested functions included: the built-in with its first argument where a call
writes it as a literal, none where the call computes it or the built-in is passed as a value. -/
def Expr.primUses (want : Prim → Bool) {Γ : List Ty} {t : Ty} : Expr G Γ t → List (Prim × Option Lit)
  | .int _ | .str _ | .bool _ | .var _ | .global _ => []
  | .prim p _ _ => if want p then [(p, none)] else []
  | .ctor _ es | .tuple es => Exprs.primUses want es
  | .field _ _ _ e | .index e _ | .not e | .neg e | .lam e => Expr.primUses want e
  | .update e p => Expr.primUses want e ++ Patch.primUses want p
  | .call f args => match primUseAt want f args with
    | some u => u :: Exprs.primUses want args
    | none => Expr.primUses want f ++ Exprs.primUses want args
  | .let_ e body | .bin _ e body => Expr.primUses want e ++ Expr.primUses want body
  | .case e cs _ => Expr.primUses want e ++ Clauses.primUses want cs
  | .list items => Items.primUses want items
  | .close _ env _ _ body | .closeEffect _ env _ _ body => Exprs.primUses want env ++ Expr.primUses want body
def Exprs.primUses (want : Prim → Bool) {Γ ts : List Ty} : Exprs G Γ ts → List (Prim × Option Lit)
  | .nil => []
  | .cons e es => Expr.primUses want e ++ Exprs.primUses want es
def Items.primUses (want : Prim → Bool) {Γ : List Ty} {t : Ty} : Items G Γ t → List (Prim × Option Lit)
  | .nil => []
  | .cons e es => Expr.primUses want e ++ Items.primUses want es
def Patch.primUses (want : Prim → Bool) {Γ ts : List Ty} : Patch G Γ ts → List (Prim × Option Lit)
  | .nil => []
  | .keep rest => Patch.primUses want rest
  | .set e rest => Expr.primUses want e ++ Patch.primUses want rest
def Clauses.primUses (want : Prim → Bool) {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    Clauses G Γ t r sh ne → List (Prim × Option Lit)
  | .nil => []
  | .cons _ body rest => Expr.primUses want body ++ Clauses.primUses want rest
  | .guarded _ g body rest => Expr.primUses want g ++ Expr.primUses want body ++ Clauses.primUses want rest
end

end

/-- The uses of the built-ins `want` picks in the spec, outside its model's and scenarios' definitions, which only
`test` runs (`Ty.outsideSteps`). -/
def Defs.primUses (want : Prim → Bool) : {G : List Ty} → Defs G → List (Prim × Option Lit)
  | [], .nil => []
  | _ :: _, .snoc defs t body => defs.primUses want ++ if t.outsideSteps then [] else body.primUses want

/-- The outside ids the spec names with `outside_id`: each call's literal name, none where it computes the name. -/
def Defs.outsideNames {G : List Ty} (defs : Defs G) : List (Option Str) :=
  (defs.primUses (· == .outsideId)).map fun
    | (_, some (.str s)) => some s
    | _ => none

/-- The outside ids the spec names, sorted and each once: `explore` tries every one in every Id field. -/
def Defs.namedIds {G : List Ty} (defs : Defs G) : List Str :=
  ((defs.outsideNames.filterMap id).mergeSort (·.1 ≤ ·.1)).eraseDups

/-- The milliseconds in one of the unit a duration built-in counts, for the built-ins that make a duration. -/
def Prim.spanUnit : Prim → Option Int
  | .durationMilliseconds => some 1
  | .durationSeconds => some 1000
  | .durationMinutes => some 60000
  | .durationHours => some 3600000
  | _ => none

/-- The lengths of time the spec writes as a duration of a literal amount, in milliseconds, sorted and each once:
`explore` spreads each instant a step can meet by each of them. An amount written as arithmetic on literals
(`hours(5 * 24)`) is literal; one read from a value gives none. -/
def Defs.spans {G : List Ty} (defs : Defs G) : List Int :=
  (((defs.primUses (·.spanUnit.isSome)).filterMap fun
    | (p, some (.int n)) => p.spanUnit.map (n * ·)
    | _ => none).mergeSort (· ≤ ·)).eraseDups

/-- An `outside_id` call of the spec whose name is no string literal (`Illegal.outsideIdName`). -/
def Defs.outsideNameRules {G : List Ty} (defs : Defs G) : List (Illegal × String) :=
  if defs.outsideNames.any (·.isNone) then
    [(Illegal.outsideIdName, "an outside_id's name is not a string literal; write the id as tazuna.outside_id(\"name\")")]
  else []

def tableKeyAdvice : String :=
  "the solver finds an entry by comparing keys, so make the key Int, String, Date, Id, or a custom type or tuple of these"

/-- Whether a service lists the command or query an own handle names, by the name and the types an own effect of it
carries, as `Step.runOwn` looks it up. Other handles name nothing of the service. -/
def ServiceV.lists (v : ServiceV) (h : HandleSite) : Bool :=
  let same (a b : Ty) := (Ty.same a b).isSome
  match h with
  | .command (some n) _ _ c i j =>
    same c v.caller && v.commands.any fun x => x.name == n && same i x.input && same j x.rejection
  | .query (some n) _ c i o => same c v.caller && v.queries.any fun x => x.name == n && same i x.input && same o x.output
  | _ => true

/-- Every broken structure rule of `s`, whose user types are `T` and whose program makes `handles` and kept functions
capturing values of the types `captures`, and whose service `v`'s own sends can name the handles `sent v`, with a
message naming the definition. -/
def SpecV.illegal (T : List TypeDecl) (s : SpecV) (handles : List HandleSite) (captures : List (SiteId × List Ty))
    (sent : ServiceV → List HandleSite) : List (Illegal × String) :=
  let tagLabels := T.flatMap fun d => d.variants.filterMap fun var =>
    if var.fields.any (·.label == some "tag") then
      some (Illegal.tagLabel, s!"{d.name}.{var.name} has a field labelled tag, the key its variant's name sits under on the wire; rename the field")
    else none
  let names := s.services.map (·.name) ++ s.externals.map (·.name)
  let topNames := (duplicates names).map fun n => (.wireName, s!"{n} names more than one service or external")
  -- Each entry as its owner, kind, name and types: the entries of services and externals are typed apart.
  let entries : List (String × DeclKind × String × List Ty) :=
    s.services.flatMap (fun v => v.declares.map fun d => (v.name, d.kind, d.name, d.types)) ++
      s.externals.flatMap fun x => x.declares.map fun d => (x.name, d.kind, d.name, d.types)
  let sharedOwners := (entries.zipIdx.filterMap fun ((o, kd, n, ts), k) =>
    match (entries.take k).find? fun (o', kd', n', ts') =>
      o' != o && kd == kd' && n == n' && (Ty.sames ts ts').isSome with
    | some (o', _) => some (Illegal.owner, s!"{o'} and {o} both declare the {kd.text} {n}")
    | none => none)
  let perService := s.services.flatMap fun v =>
    let requests := v.commands.map (·.name) ++ v.queries.map (·.name)
    let inits := v.machines.filterMap fun m => if (m.instances.fn (v.init, ())).isEmpty then none else
      some (Illegal.initialInstances, s!"{v.name}.{m.name}: instances gives keys at the initial records, but no instance runs before the first event; make the initial records give none")
    let wireNames := (duplicates requests ++ duplicates (v.sources.map (·.1))).map (fun n =>
      (Illegal.wireName, s!"{v.name}.{n} names more than one request or source")) ++
      (if (v.subscribes.map fun sub => (sub.source, sub.name)).Nodup then [] else
        [(Illegal.wireName, s!"{v.name} subscribes to one source's event more than once")]) ++
      (duplicates (v.machines.map (·.name))).map (fun n =>
        (Illegal.wireName, s!"{v.name}.{n} names more than one machine, so a clock line could not name its timer"))
    let owners := v.declares.filterMap fun
      | .externalCommand n .. | .externalQuery n .. =>
        some (Illegal.owner, s!"{v.name} declares {n}, an external's command or query")
      | _ => none
    let wireList := [("caller", v.caller), ("event", v.event)] ++
        v.commands.flatMap (fun c => [(c.name ++ " input", c.input), (c.name ++ " rejection", c.rejection)]) ++
        v.queries.flatMap (fun q => [(q.name ++ " input", q.input), (q.name ++ " output", q.output)]) ++
        v.sources.map (fun (n, t) => (n ++ " event", t))
    let wireTypes := wireList.filterMap
      fun (what, t) => if t.wire then none else some (Illegal.wireType, s!"{v.name}: the {what} type crosses the wire, so it holds no functions")
    let stateList := ("records", v.records) :: v.machines.map fun m => (m.name ++ " state", m.state)
    let stateTypes := stateList.filterMap
      fun (what, t) => if t.wire then none else some (Illegal.stateType, s!"{v.name}: the {what} type is stored state, so it holds no functions")
    let unknown := v.subscribes.filterMap fun sub =>
      if sub.source.isSome then none
      else some (Illegal.unknownSource, s!"{v.name} subscribes to the source {sub.name}, which no service or external declares with its event type")
    let rejections := v.commands.filterMap fun c => if c.rejection.rejectable then none else
      some (Illegal.rejection, s!"{v.name}.{c.name}: the rejection type is no custom type, Nil or Never")
    let keys := v.machines.filterMap fun m => if m.key.orderable && m.key.ordered T then none else
      some (Illegal.machineKey, s!"{v.name}.{m.name}: the instance key type has no canonical order the solver can compare; use Int, String, Date, Id, Bool, an enumeration, or a tuple or one-variant record of these")
    let negative := (if v.cascade < 0 then [(Illegal.bounds, s!"{v.name}: the cascade bound is negative")] else []) ++
      v.machines.filterMap fun m => match m.bound with
        | some b => if b < 0 then some (Illegal.bounds, s!"{v.name}.{m.name}: the firing bound is negative") else none
        | none => none
    let scenarioNames := (duplicates (v.scenarios.map (·.name))).map fun n =>
      (Illegal.scenario, s!"{v.name}/{n} names more than one scenario")
    let perScenario := v.scenarios.flatMap fun sc =>
      let here := s!"the scenario {v.name}/{sc.name}"
      let fileName := if sc.name.isEmpty || sc.name.contains '/' || sc.name.startsWith "." then
          [(Illegal.scenario, s!"{here} has a name that is no file name")] else []
      let steps := sc.steps.zipIdx.filterMap fun (st, k) =>
        let unlisted (kind n : String) := some (Illegal.scenario, s!"{here}: step {k + 1} sends the {kind} {n}, which {v.name} does not declare")
        match st with
        | .command x _ _ _ =>
          if v.commands.any fun c => c.name == x.name && (Ty.same c.input x.input).isSome &&
            (Ty.same c.rejection x.rejection).isSome then none else unlisted "command" x.name
        | .query x _ _ =>
          if v.queries.any fun q => q.name == x.name && (Ty.same q.input x.input).isSome &&
            (Ty.same q.output x.output).isSome then none else unlisted "query" x.name
        | _ => none
      fileName ++ steps
    let tableKeys := (wireList ++ stateList ++ v.machines.map fun m => (m.name ++ " key", m.key)).filterMap
      fun (what, t) => if t.plainKeys then none else
        some (Illegal.tableKey, s!"{v.name}: the {what} type holds a table whose key is no plain value; {tableKeyAdvice}")
    let responses := (duplicates (v.responses.map (·.name))).map (fun n =>
        (Illegal.response, s!"{v.name}, response {n}: more than one response has this name")) ++
      v.responses.filterMap fun r => if r.within < 0 then
        some (Illegal.response, s!"{v.name}, response {r.name}: the within is negative") else none
    inits ++ wireNames ++ owners ++ wireTypes ++ stateTypes ++ unknown ++ rejections ++ keys ++ negative ++ scenarioNames ++ perScenario ++
      tableKeys ++ responses
  let perExternal := s.externals.flatMap fun x =>
    let all := x.declares
    let wireNames := (duplicates (all.map (·.name))).map fun n =>
      (Illegal.wireName, s!"{x.name}.{n} is declared more than once")
    let owners := all.filterMap fun
      | .command c => some (Illegal.owner, s!"{x.name} declares {c.name}, a service's command")
      | .query q => some (Illegal.owner, s!"{x.name} declares {q.name}, a service's query")
      | _ => none
    let wireTypes := (all.filter fun d => !d.wireTypes.all Ty.wire).map fun d =>
      (Illegal.wireType, s!"{x.name}.{d.name}: its types cross the wire, so they hold no functions")
    let rejections := all.filterMap fun
      | .externalCommand n _ _ j => if j.rejectable then none else
        some (Illegal.rejection, s!"{x.name}.{n}: the rejection type is no custom type, Nil or Never")
      | _ => none
    let tableKeys := (all.filter fun d => !d.wireTypes.all Ty.plainKeys).map fun d =>
      (Illegal.tableKey, s!"{x.name}.{d.name}: its types hold a table whose key is no plain value; {tableKeyAdvice}")
    wireNames ++ owners ++ wireTypes ++ rejections ++ tableKeys
  -- Each service's `declared` lists every external's declarations; reading it, not `s.externals`, checks the list the
  -- step encodes requests from.
  let unknownHandles := handles.filterMap fun h => match h.name with
    | none => some (Illegal.handleName, s!"one {h.kind.text} handle's name is no string literal; write it as one, so check can see which request it names")
    | some n =>
      if !h.kind.isExternal || s.services.all fun v => v.declared.any fun (_, d) => h.declaredBy n d then none
      else some (Illegal.unknownHandle, s!"no external declares the {h.kind.text} {n} with these types; add it to an external's declares")
  -- An own effect runs the command or query its service lists by the effect's name and types, so a service sends only
  -- what it lists; another service's command would run on records it does not own.
  let unlistedSends := s.services.flatMap fun v => (sent v).filterMap fun h => match h.name with
    | some n => if v.lists h then none else
      some (Illegal.unknownHandle, s!"{v.name} sends the {h.kind.text} {n}, which it does not declare with these types; add it to {v.name}'s declares")
    | none => none
  let capturedKeys := captures.filterMap fun (site, Γ) => if (Ty.tuple Γ).plainKeys then none else
    some (Illegal.tableKey, s!"{site.global}: a function a structure value keeps captures a table whose key is no plain value; {tableKeyAdvice}")
  -- Each service's `declared` is checked as its wire types read it (`ServiceV.wireTys`); what an external's own entry
  -- reports already is dropped as a duplicate.
  let declaredTypes := s.services.flatMap fun v => (v.declared.filter fun (_, d) => !d.wireTypes.all Ty.wire).map
    fun (x, d) => (Illegal.wireType, s!"{x}.{d.name}: its types cross the wire, so they hold no functions")
  (tagLabels ++ topNames ++ sharedOwners ++ perService ++ perExternal ++ unknownHandles ++ unlistedSends ++ capturedKeys ++
    declaredTypes).eraseDups

/-- Whether the entry is an input kind of the service: a command or query it declares, a source it subscribes to, or an
external command or query whose answers it may receive. -/
def ServiceV.inputKind {r e c : Ty} (v : ServiceV) : DeclaredV r e c → Bool
  | .command x => v.commands.any (·.name == x.name)
  | .query x => v.queries.any (·.name == x.name)
  | .source n t => v.subscribes.any fun sub => sub.name == n && (Ty.same sub.event t).isSome
  | d => v.declared.any fun (_, d') => d'.same d

/-- Every broken rule of the model's own, whose user types are `T`: its scopes against the services of `spec`, each table
of a service's records with one create bound, and no bound below its least value. -/
def ModelV.illegal (T : List TypeDecl) (spec : SpecV) (m : ModelV) : List (Illegal × String) :=
  let services := spec.services.map (·.name)
  let limit := if m.rlimit < 1 then [(Illegal.model, s!"the resource limit {m.rlimit} is below 1")] else []
  let unknown := (m.scopes.filter fun sc => !services.contains sc.service).map fun sc =>
    (Illegal.model, s!"a scope names {sc.service}, which the spec does not define")
  let perService := spec.services.flatMap fun v =>
    match m.scopes.filter (·.service == v.name) with
    | [] => [(Illegal.model, s!"{v.name} has no scope; give it one in the model's scopes")]
    | [sc] =>
      let records := if sc.creates.isEmpty || (Ty.same sc.records v.records).isSome then [] else
        [(Illegal.model, s!"{v.name}: the scope's create bounds read records of another type than the service's")]
      let caps := (if sc.exploreDepth < 0 then [(Illegal.model, s!"{v.name}: explore_depth is below 0")] else []) ++
        (if sc.exploreStates < 1 then [(Illegal.model, s!"{v.name}: explore_states is below 1")] else []) ++
        (sc.waits.filter (· < 1)).map fun w => (Illegal.model, s!"{v.name}: the wait {w} is below 1")
      let values := (sc.values.filter fun vs => !v.inputKind vs.input).map (fun vs =>
          (Illegal.model, s!"{v.name}: the values of the {vs.input.kind.text} {vs.input.name} are of no input kind of the service")) ++
        (duplicates (sc.values.map fun vs => vs.input.kind.text ++ " " ++ vs.input.name)).map (fun n =>
          (Illegal.model, s!"{v.name}: more than one value set is of the {n}")) ++
        (sc.values.flatMap fun vs => (duplicates (vs.domains.map (·.leaf.name))).map fun t =>
          (Illegal.model, s!"{v.name}: the values of the {vs.input.kind.text} {vs.input.name} try {t}s more than once")) ++
        sc.values.flatMap fun vs => vs.domains.filterMap fun
          | .outsideIds n => if n < 1 then some (Illegal.model,
              s!"{v.name}: the values of the {vs.input.kind.text} {vs.input.name} try {n} outside ids, below 1") else none
          | _ => none
      let b := sc.boundsOf v
      let tables := tableFields T v.records
      let reads := b.creates.map fun c => c.reads.filter tables.contains
      let creates := (tables.filterMap fun t => match (reads.filter (· == some t)).length with
          | 0 => some (Illegal.creates, s!"{v.name}: the table {t} needs a create bound")
          | 1 => none
          | _ => some (Illegal.creates, s!"{v.name}: the table {t} has more than one create bound")) ++
        ((reads.filter (·.isNone)).map fun _ =>
          (Illegal.creates, s!"{v.name}: a create bound reads no table field of the records"))
      -- Each bound with its least legal value: `steps` 1, since a search of no depth would read as a verdict.
      let bounds : List (String × Int × Int) := [("others_at_most", b.items, 0), ("steps", b.steps, 1)] ++
        (b.creates.zip reads).map fun (c, t) => (match t with
          | some t => "create " ++ t
          | none => "create ", c.atMost, 0)
      let negative := bounds.filterMap fun (what, n, least) => if n < least then
          some (Illegal.bounds, if least = 0 then s!"{v.name}: the {what} bound is negative"
            else s!"{v.name}: the {what} bound is below {least}") else none
      records ++ caps ++ values ++ creates ++ negative
    | _ => [(Illegal.model, s!"{v.name} has more than one scope")]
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

/-- A string literal's text. -/
def Expr.strLit? {Γ : List Ty} {t : Ty} : Expr G Γ t → Option String
  | .str s => some s.1
  | _ => none

/-- The first expression's text where it is a string literal. -/
def Exprs.headStr? {Γ : List Ty} {ts : List Ty} : Exprs G Γ ts → Option String
  | .cons e _ => e.strLit?
  | .nil => none

/-- A rule's name as written: the literal of a rule written as the tuple `#("name", cond)`. -/
def Expr.ruleName? {Γ : List Ty} {t : Ty} : Expr G Γ t → Option String
  | .tuple es => es.headStr?
  | _ => none

/-- The names of a list literal's rules: each one's literal, or none. -/
def Items.ruleNames {Γ : List Ty} {t : Ty} : Items G Γ t → List (Option String)
  | .nil => []
  | .cons e es => e.ruleName? :: es.ruleNames

/-- The names of the rules a list expression gives: its items' where it is a list literal, after any `let`s, else one
computed name. -/
def Expr.ruleNames {Γ : List Ty} {t : Ty} : Expr G Γ t → List (Option String)
  | .list items => items.ruleNames
  | .let_ _ body => body.ruleNames
  | _ => [none]

/-- The names of the rules a function gives, read off its body where it is a lambda, else one computed name. -/
def Expr.lamRuleNames {Γ : List Ty} {t : Ty} : Expr G Γ t → List (Option String)
  | .lam body => body.ruleNames
  | _ => [none]

end

/-- The names of the rules a kept function gives, read off its source as `Step.broken` reads them: each rule's
literal, none for a rule whose name is no literal. -/
def Fun.written {t : Ty} (f : Fun t) : List (Option String) := f.body.lamRuleNames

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
def ServiceV.ruleNameRules (v : ServiceV) : List (Illegal × String) :=
  let check {t : Ty} (owner what : String) (f : Fun t) : List (Illegal × String) :=
    (if f.literal then [] else
      [(Illegal.computedRuleName, s!"{owner}: an {what}'s name is not a string literal; write the rule as #(\"name\", holds)")]) ++
    (duplicates f.ruleNames).map fun n => (Illegal.ruleName, s!"{owner}: more than one {what} is named {n}")
  check v.name "invariant" v.invariants ++
    v.machines.flatMap (fun m => check s!"{v.name}.{m.name}" "invariant" m.invariants) ++
    v.commands.flatMap (fun c => check s!"{v.name}.{c.name}" "accepts rule" c.accepts ++
      check s!"{v.name}.{c.name}" "ensures rule" c.ensures) ++
    v.queries.flatMap fun q => check s!"{v.name}.{q.name}" "accepts rule" q.accepts

/-- A service with no ruleName or computedRuleName finding names every rule by a literal. -/
theorem ServiceV.literalRules_of_ruleNameRules (v : ServiceV) (h : v.ruleNameRules = []) : v.literalRules = true := by
  simp only [ServiceV.ruleNameRules, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  simp only [ServiceV.literalRules, Bool.and_eq_true, List.all_eq_true]
  have hc {b : Bool} {x : Illegal × String} (e : (if b = true then [] else [x]) = []) : b = true := by
    cases b <;> simp_all
  obtain ⟨⟨⟨hi, hm⟩, hcs⟩, hq⟩ := h
  exact ⟨⟨⟨hc hi.1, fun m hmm => hc (hm m hmm).1⟩, fun c hcc => ⟨hc (hcs c hcc).1.1, hc (hcs c hcc).2.1⟩⟩,
    fun q hqq => hc (hq q hqq).1⟩

end Tazuna.Ir
