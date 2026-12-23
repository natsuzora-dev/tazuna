import Tazuna.Ir.TyAlg
import Tazuna.Ir.TypeKey
import Std.Data.HashMap

/-! The table of the types a spec declares, and what the engine reads of a declared type at its arguments. -/

namespace Tazuna.Ir

/-- A declaration as the table keeps it, with whether its variants are the same at every argument, decided once. -/
structure TableEntry where
  decl : TypeDecl
  noParam : Bool
  noParam_eq : noParam = decl.noParam

def TableEntry.of (d : TypeDecl) : TableEntry := ⟨d, d.noParam, rfl⟩

def TableEntry.alts (e : TableEntry) (args : List Ty) : List (Alt Ty) :=
  if e.noParam then e.decl.variants else e.decl.alts args

theorem TableEntry.alts_eq (e : TableEntry) (args : List Ty) : e.alts args = e.decl.alts args := by
  unfold TableEntry.alts
  split
  · rename_i h
    rw [e.noParam_eq] at h
    exact (TypeDecl.instss_noParam args (by simpa [TypeDecl.noParam] using h)).symm
  · rfl

/-- The declaration table, checked once: each declaration has a name of its own and its fields name only types declared
before it (`ordered`), it has distinct variant names, atoms and labels (`distinct`) and names only its own parameters
(`params`). The order is the evidence that no type contains itself; nothing else reads it, and the prelude's types are
in no table. What the engine reads of a declaration is kept by name with its defining equation: the declaration, its
fingerprint, and its meaning in each fold the engine evaluates (`TyAlg.Memo`). -/
structure TypeTable where
  declarations : List Declaration
  ordered : Declaration.Ordered (fun _ => false) declarations
  distinct : ∀ d ∈ declarations, d.decl.Distinct
  params : ∀ d ∈ declarations, d.decl.paramsBelow = true
  byName : Std.HashMap DeclaredName TableEntry
  byName_eq : ∀ n, byName[n]?.map (·.decl) = Declaration.find declarations n
  byText : Std.HashMap String DeclaredName
  byText_eq : ∀ (s : String) (n : DeclaredName), byText[s]? = some n ↔ n.text = s ∧ Declaration.names declarations n = true
  fingerprints : Std.HashMap DeclaredName String
  fingerprints_eq : ∀ n, TypeText.orUndeclared fingerprints[n]? = TypeText.fingerprintsOf declarations n
  structureFree : Ty.structureFreeAlg.Memo declarations
  comparable : Ty.comparableAlg.Memo declarations
  holdsFn : Ty.holdsFnAlg.Memo declarations
  plain : Ty.plainAlg.Memo declarations
  encodes : Ty.encodesAlg.Memo declarations
  orderable : Ty.orderableAlg.Memo declarations
  keyable : Ty.keyableAlg.Memo declarations
  sorted : Ty.sortedAlg.Memo declarations
  eqable : Ty.eqableAlg.Memo declarations

namespace TypeTable

/-- Whether the table declares the name. -/
abbrev has (T : TypeTable) : DeclaredName → Bool := Declaration.names T.declarations

/-- The declaration named `n`. -/
def lookup (T : TypeTable) (n : DeclaredName) : Option TypeDecl := T.byName[n]?.map (·.decl)

theorem lookup_eq (T : TypeTable) (n : DeclaredName) : T.lookup n = Declaration.find T.declarations n := T.byName_eq n

theorem mem_of_lookup {T : TypeTable} {n : DeclaredName} {d : TypeDecl} (h : T.lookup n = some d) :
    ⟨n, d⟩ ∈ T.declarations := by
  rw [lookup_eq] at h
  obtain ⟨⟨m, e⟩, he, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain rfl : m = n := by simpa using List.find?_some he
  exact List.mem_of_find?_eq_some he

theorem lookup_isSome {T : TypeTable} {n : DeclaredName} : (T.lookup n).isSome = T.has n := by
  rw [lookup_eq, Declaration.find, Option.isSome_map]; rw [Bool.eq_iff_iff]; simp [Declaration.names]

theorem lookup_of_mem {T : TypeTable} {d : Declaration} (hd : d ∈ T.declarations) : T.lookup d.name = some d.decl := by
  rw [lookup_eq]; exact Declaration.find_of_mem T.ordered hd

theorem has_of_lookup {T : TypeTable} {n : DeclaredName} {d : TypeDecl} (h : T.lookup n = some d) : T.has n = true := by
  rw [← lookup_isSome, h]; rfl

/-- The declaration of a type a table can name: the prelude's, or the table's own. -/
def decl (T : TypeTable) : TypeName → Option TypeDecl
  | .prelude p => some p.decl
  | .declared n => T.lookup n

theorem decl_isSome {T : TypeTable} : {n : TypeName} → (T.decl n).isSome = n.within T.has
  | .prelude _ => rfl
  | .declared _ => lookup_isSome

/-- The type a spec writes as `s`. -/
def named (T : TypeTable) (s : String) : Option TypeName :=
  ((PreludeTy.all.find? (·.name == s)).map .prelude).or (T.byText[s]?.map .declared)

theorem named_iff {T : TypeTable} {s : String} {n : TypeName} : T.named s = some n ↔ n.text = s ∧ n.within T.has = true := by
  unfold named
  cases hp : PreludeTy.all.find? (·.name == s) with
  | some p =>
    have hs : p.name = s := by simpa using List.find?_some hp
    simp only [Option.map_some, Option.some_or, Option.some.injEq]
    exact ⟨fun e => e ▸ ⟨hs, rfl⟩, fun e => TypeName.text_inj (hs.trans e.1.symm)⟩
  | none =>
    simp only [Option.map_none, Option.none_or, Option.map_eq_some_iff, T.byText_eq]
    cases n with
    | prelude p =>
      refine ⟨fun ⟨_, _, e⟩ => (by cases e), fun ⟨e, _⟩ => ?_⟩
      have := List.find?_eq_none.1 hp p p.mem_all
      simp [show p.name = s from e] at this
    | declared n => exact ⟨fun ⟨_, h, e⟩ => by cases e; exact h, fun h => ⟨n, h, rfl⟩⟩

theorem named_text {T : TypeTable} {n : TypeName} {d : TypeDecl} (hd : T.decl n = some d) : T.named n.text = some n :=
  named_iff.2 ⟨rfl, by rw [← decl_isSome, hd]; rfl⟩

/-- The type a spec writes as `s`, with its declaration. -/
def namedDecl (T : TypeTable) (s : String) : Option {x : TypeName × TypeDecl // x.1.text = s ∧ T.decl x.1 = some x.2} :=
  (T.named s).pmap (fun n h => ⟨(n, (T.decl n).get (by rw [decl_isSome]; exact h.2)), h.1, by simp⟩)
    fun _ h => named_iff.1 h

theorem namedDecl_text {T : TypeTable} {n : TypeName} {d : TypeDecl} (hd : T.decl n = some d) :
    T.namedDecl n.text = some ⟨(n, d), rfl, hd⟩ := by
  simp [namedDecl, named_text hd, hd]

/-- The fingerprint of each declaration. -/
def fingerprint (T : TypeTable) : Fingerprints := fun n => TypeText.orUndeclared T.fingerprints[n]?

theorem fingerprint_eq (T : TypeTable) : T.fingerprint = TypeText.fingerprintsOf T.declarations := funext T.fingerprints_eq

/-- The table with no declaration, so with the prelude's types alone. -/
def empty : TypeTable where
  declarations := []
  ordered := trivial
  distinct := nofun
  params := nofun
  byName := {}
  byName_eq := by simp [Declaration.find]
  byText := {}
  byText_eq := by simp [Declaration.names]
  fingerprints := {}
  fingerprints_eq := by simp [TypeText.fingerprintsOf, TypeText.fingerprintsFrom]
  structureFree := .empty _
  comparable := .empty _
  holdsFn := .empty _
  plain := .empty _
  encodes := .empty _
  orderable := .empty _
  keyable := .empty _
  sorted := .empty _
  eqable := .empty _

/-- The table with `d` declared after its declarations. -/
def push (T : TypeTable) (d : CheckedDecl T.has) : TypeTable where
  declarations := T.declarations ++ [d.toDeclaration]
  ordered := Declaration.ordered_append T.ordered d.fresh d.within
  distinct := List.forall_mem_append.2 ⟨T.distinct, List.forall_mem_singleton.2 d.distinct⟩
  params := List.forall_mem_append.2 ⟨T.params, List.forall_mem_singleton.2 d.params⟩
  byName := T.byName.insert d.name (.of d.decl)
  byName_eq := fun n => by
    rw [Std.HashMap.getElem?_insert, Declaration.find_append d.fresh n, ← T.byName_eq]; simp only [beq_iff_eq]; split <;> rfl
  byText := T.byText.insert d.name.text d.name
  byText_eq := fun s n => by
    rw [Std.HashMap.getElem?_insert, Declaration.names_append]
    by_cases h : d.name.text = s
    · subst h
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Declaration.adding, Bool.or_eq_true, beq_iff_eq]
      exact ⟨fun e => e ▸ ⟨rfl, .inr rfl⟩, fun e => (DeclaredName.text_inj e.1).symm⟩
    · simp only [beq_iff_eq, h, ↓reduceIte, T.byText_eq, Declaration.adding, Bool.or_eq_true]
      exact ⟨fun e => ⟨e.1, .inl e.2⟩, fun e => ⟨e.1, e.2.resolve_right fun x => h (x ▸ e.1)⟩⟩
  fingerprints := T.fingerprints.insert d.name (TypeText.fingerprint T.fingerprint d.toDeclaration)
  fingerprints_eq := fun n => by
    rw [Std.HashMap.getElem?_insert, TypeText.fingerprintsOf_push]
    by_cases h : n = d.name
    · subst h; simp [TypeText.orUndeclared, T.fingerprint_eq]
    · simp [h, Ne.symm h, T.fingerprints_eq]
  structureFree := T.structureFree.push _
  comparable := T.comparable.push _
  holdsFn := T.holdsFn.push _
  plain := T.plain.push _
  encodes := T.encodes.push _
  orderable := T.orderable.push _
  keyable := T.keyable.push _
  sorted := T.sorted.push _
  eqable := T.eqable.push _

variable {T : TypeTable} {d : CheckedDecl T.has}

theorem has_push : (T.push d).has = d.adding T.has := Declaration.names_append

theorem lookup_push (n : DeclaredName) : (T.push d).lookup n = if d.name = n then some d.decl else T.lookup n := by
  rw [lookup_eq, lookup_eq]; simpa [push] using Declaration.find_append d.fresh n

theorem lookup_push_of_has {n : DeclaredName} (h : T.has n = true) : (T.push d).lookup n = T.lookup n := by
  rw [lookup_push, ite_eq_right]; rintro rfl; rw [d.fresh] at h; cases h

theorem decl_push {n : TypeName} {e : TypeDecl} (h : T.decl n = some e) : (T.push d).decl n = some e :=
  match n with
  | .prelude _ => h
  | .declared _ => (lookup_push_of_has (has_of_lookup h)).trans h

end TypeTable

/-- The variants of the declared type `n` at the arguments `args`; a name with no declaration has none. A prelude type's
reduce by definition at any table: what evaluation and the relational semantics do with a `Result` or an `Option` value
(`Ty.relWith`, `Pat.match`, `enc`) then unfolds in proofs about an abstract table. -/
def TypeDecl.altsAt (T : TypeTable) (n : TypeName) (args : List Ty) : List (Alt Ty) := match n with
  | .prelude p => p.decl.alts args
  | .declared n => match T.byName[n]? with
    | some e => e.alts args
    | none => []

theorem TypeDecl.altsAt_declared (T : TypeTable) (n : DeclaredName) (args : List Ty) :
    TypeDecl.altsAt T (.declared n) args = match T.lookup n with
      | some d => d.alts args
      | none => [] := by
  simp only [altsAt, TypeTable.lookup]
  cases T.byName[n]? with
  | some e => exact e.alts_eq args
  | none => rfl

/-- A declared type's variants are its declaration's at its arguments. -/
theorem TypeDecl.altsAt_of_decl {T : TypeTable} : {n : TypeName} → {d : TypeDecl} → T.decl n = some d →
    (args : List Ty) → TypeDecl.altsAt T n args = d.alts args
  | .prelude _, _, h, _ => by cases h; rfl
  | .declared n, d, h, args => by simp only [TypeTable.decl] at h; simp only [altsAt_declared, h]

/-- A declared type's variants, by whether the name has a declaration. -/
theorem TypeDecl.altsAt_cases (T : TypeTable) (n : TypeName) (args : List Ty) :
    (∃ d, T.decl n = some d ∧ TypeDecl.altsAt T n args = d.alts args) ∨
      (T.decl n = none ∧ TypeDecl.altsAt T n args = []) := by
  cases hd : T.decl n with
  | some d => exact .inl ⟨d, rfl, altsAt_of_decl hd args⟩
  | none =>
    cases n with
    | prelude p => cases hd
    | declared n => exact .inr ⟨rfl, by simp only [TypeTable.decl] at hd; simp only [altsAt_declared, hd]⟩

theorem PreludeTy.decl_distinct (p : PreludeTy) : p.decl.Distinct := by cases p <;> decide

theorem TypeTable.decl_distinct {T : TypeTable} : {n : TypeName} → {d : TypeDecl} → T.decl n = some d → d.Distinct
  | .prelude p, _, h => by cases h; exact p.decl_distinct
  | .declared _, _, h => T.distinct _ (mem_of_lookup h)

theorem TypeTable.decl_params {T : TypeTable} : {n : TypeName} → {d : TypeDecl} → T.decl n = some d →
    d.paramsBelow = true
  | .prelude p, _, h => by cases h; cases p <;> decide
  | .declared _, _, h => T.params _ (mem_of_lookup h)

/-- The variants of a declared type have distinct atoms: the table holds it of each declaration, and instantiating
renames no variant. -/
theorem TypeTable.atoms_nodup (T : TypeTable) (n : TypeName) (args : List Ty) :
    ((TypeDecl.altsAt T n args).map (atomName ·.name)).Nodup := by
  rcases TypeDecl.altsAt_cases T n args with ⟨d, hd, e⟩ | ⟨-, e⟩ <;> rw [e]
  · have := congrArg (List.map atomName) (Ty.instss_names args d.variants)
    simp only [List.map_map, Function.comp_def] at this
    rw [TypeDecl.alts, this]; exact (decl_distinct hd).2.1
  · exact List.nodup_nil

/-- The variants of a declared type have distinct names. -/
theorem TypeTable.names_nodup (T : TypeTable) (n : TypeName) (args : List Ty) :
    ((TypeDecl.altsAt T n args).map (·.name)).Nodup := by
  rcases TypeDecl.altsAt_cases T n args with ⟨d, hd, e⟩ | ⟨-, e⟩ <;> rw [e]
  · rw [TypeDecl.alts, Ty.instss_names]; exact (decl_distinct hd).1
  · exact List.nodup_nil

/-- Each variant of a declared type has distinct wire keys. -/
theorem TypeTable.labelKeys_nodup (T : TypeTable) (n : TypeName) (args : List Ty) :
    ∀ a ∈ TypeDecl.altsAt T n args, (labelKeys a.labels).Nodup := by
  rcases TypeDecl.altsAt_cases T n args with ⟨d, hd, e⟩ | ⟨-, e⟩ <;> rw [e]
  · intro a ha
    obtain ⟨v, hv, e⟩ := List.mem_map.1 (Ty.instss_labels args _ ▸ List.mem_map_of_mem (f := Alt.labels) ha)
    rw [← e]; exact (decl_distinct hd).2.2 v hv
  · nofun

/-- A pushed declaration changes no earlier declaration's variants. -/
theorem TypeDecl.altsAt_push {T : TypeTable} (d : CheckedDecl T.has) {n : TypeName} (hn : n.within T.has = true)
    (args : List Ty) : TypeDecl.altsAt (T.push d) n args = TypeDecl.altsAt T n args := by
  cases n with
  | prelude p => rfl
  | declared n => simp only [altsAt_declared, TypeTable.lookup_push_of_has (show T.has n = true from hn)]

/-- Restriction: a declared type's variants before a push are those after it, or none (the pushed name has no
declaration before it). -/
theorem TypeDecl.altsAt_pull {T : TypeTable} (d : CheckedDecl T.has) (n : TypeName)
    (args : List Ty) : TypeDecl.altsAt T n args = TypeDecl.altsAt (T.push d) n args ∨ TypeDecl.altsAt T n args = [] := by
  cases hn : n.within T.has with
  | true => exact .inl (altsAt_push d hn args).symm
  | false =>
    rcases altsAt_cases T n args with ⟨e, he, -⟩ | ⟨-, h⟩
    · rw [← TypeTable.decl_isSome, he] at hn; cases hn
    · exact .inr h

theorem TypeDecl.mem_altsAt_pull {T : TypeTable} (d : CheckedDecl T.has) {n : TypeName}
    {args : List Ty} {a : Alt Ty} (h : a ∈ TypeDecl.altsAt T n args) : a ∈ TypeDecl.altsAt (T.push d) n args := by
  rcases altsAt_pull d n args with e | e
  · exact e ▸ h
  · rw [e] at h; cases h

/-- The pushed declaration's variants, read against the table before it. -/
theorem TypeDecl.altsAt_push_self {T : TypeTable} (d : CheckedDecl T.has)
    (args : List Ty) : TypeDecl.altsAt (T.push d) (.declared d.name) args = d.decl.alts args :=
  altsAt_of_decl (by simp [TypeTable.decl, TypeTable.lookup_push]) args

section
variable (T : TypeTable) (a e d c i k : Ty)

@[simp] theorem TypeDecl.altsAt_nil (args : List Ty) : TypeDecl.altsAt T (.prelude .nil) args = [⟨"Nil", []⟩] := rfl
@[simp] theorem TypeDecl.altsAt_result : TypeDecl.altsAt T (.prelude .result) [a, e] = [⟨"Ok", [⟨none, a⟩]⟩, ⟨"Error", [⟨none, e⟩]⟩] := rfl
@[simp] theorem TypeDecl.altsAt_option : TypeDecl.altsAt T (.prelude .option) [a] = [⟨"Some", [⟨none, a⟩]⟩, ⟨"None", []⟩] := rfl
@[simp] theorem TypeDecl.altsAt_pickError : TypeDecl.altsAt T (.prelude .pickError) [] = [⟨"Empty", []⟩, ⟨"Tie", []⟩] := rfl
@[simp] theorem TypeDecl.altsAt_commandContext : TypeDecl.altsAt T (.prelude .commandContext) [d, c, i] = [⟨"CommandContext", [⟨some "data", d⟩, ⟨some "caller", c⟩, ⟨some "payload", i⟩, ⟨some "now", .point .ms⟩, ⟨some "fresh", .dsl .fresh []⟩]⟩] := rfl
@[simp] theorem TypeDecl.altsAt_next : TypeDecl.altsAt T (.prelude .next) [a] = [⟨"Stay", []⟩, ⟨"Enter", [⟨none, a⟩]⟩] := rfl
@[simp] theorem TypeDecl.altsAt_timer : TypeDecl.altsAt T (.prelude .timer) [a] = [⟨"Timer", [⟨some "at", .point .ms⟩, ⟨some "enter", a⟩]⟩] := rfl
@[simp] theorem TypeDecl.altsAt_machineContext : TypeDecl.altsAt T (.prelude .machineContext) [d, k, a] = [⟨"MachineContext", [⟨some "data", d⟩, ⟨some "key", k⟩, ⟨some "state", a⟩, ⟨some "now", .point .ms⟩]⟩] := rfl
@[simp] theorem TypeDecl.altsAt_reactionContext : TypeDecl.altsAt T (.prelude .reactionContext) [d] = [⟨"ReactionContext", [⟨some "data", d⟩, ⟨some "now", .point .ms⟩]⟩] := rfl
@[simp] theorem TypeDecl.altsAt_queryContext : TypeDecl.altsAt T (.prelude .queryContext) [d, c, i] = [⟨"QueryContext", [⟨some "data", d⟩, ⟨some "caller", c⟩, ⟨some "payload", i⟩, ⟨some "now", .point .ms⟩]⟩] := rfl
@[simp] theorem TypeDecl.altsAt_ownCommandContext : TypeDecl.altsAt T (.prelude .ownCommandContext) [d, i] = [⟨"OwnCommandContext", [⟨some "data", d⟩, ⟨some "payload", i⟩, ⟨some "now", .point .ms⟩, ⟨some "fresh", .dsl .fresh []⟩]⟩] := rfl
@[simp] theorem TypeDecl.altsAt_applyContext : TypeDecl.altsAt T (.prelude .applyContext) [d] = [⟨"ApplyContext", [⟨some "data", d⟩, ⟨some "now", .point .ms⟩]⟩] := rfl
@[simp] theorem TypeDecl.altsAt_timerContext : TypeDecl.altsAt T (.prelude .timerContext) [d, k, a] = [⟨"TimerContext", [⟨some "data", d⟩, ⟨some "key", k⟩, ⟨some "state", a⟩]⟩] := rfl
@[simp] theorem TypeDecl.altsAt_ownQueryContext : TypeDecl.altsAt T (.prelude .ownQueryContext) [d, i] = [⟨"OwnQueryContext", [⟨some "data", d⟩, ⟨some "payload", i⟩, ⟨some "now", .point .ms⟩]⟩] := rfl
@[simp] theorem TypeDecl.altsAt_ownAfter : TypeDecl.altsAt T (.prelude .ownAfter) [d, i] = [⟨"OwnAfter", [⟨some "ctx", Ty.ownCommandContext d i⟩, ⟨some "data", d⟩]⟩] := rfl
@[simp] theorem TypeDecl.altsAt_after : TypeDecl.altsAt T (.prelude .after) [d, c, i] = [⟨"After", [⟨some "ctx", Ty.commandContext d c i⟩, ⟨some "data", d⟩]⟩] := rfl

end

end Tazuna.Ir
