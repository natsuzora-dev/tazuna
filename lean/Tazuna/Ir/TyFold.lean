import Tazuna.Ir.TyAlg
import Tazuna.Ir.TypeKey
import Std.Data.HashMap

namespace Tazuna.Ir

universe u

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
  byText_eq : ∀ (s : String) (n : DeclaredName), byText[s]? = some n ↔ n.text = s ∧ Declaration.among declarations n = true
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
abbrev has (T : TypeTable) : DeclaredName → Bool := Declaration.among T.declarations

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
  rw [lookup_eq, Declaration.find, Option.isSome_map]; rw [Bool.eq_iff_iff]; simp [Declaration.among]

theorem lookup_of_mem {T : TypeTable} {d : Declaration} (hd : d ∈ T.declarations) : T.lookup d.name = some d.decl := by
  rw [lookup_eq]; exact Declaration.find_of_mem T.ordered hd

theorem has_of_lookup {T : TypeTable} {n : DeclaredName} {d : TypeDecl} (h : T.lookup n = some d) : T.has n = true := by
  rw [← lookup_isSome, h]; rfl

/-- The declaration of a type a table can name: the prelude's, or the table's own. -/
def decl (T : TypeTable) : TypeName → Option TypeDecl
  | .prelude p => some p.decl
  | .declared n => T.lookup n

theorem decl_isSome {T : TypeTable} : {n : TypeName} → (T.decl n).isSome = n.among T.has
  | .prelude _ => rfl
  | .declared _ => lookup_isSome

/-- The type a spec writes as `s`. -/
def named (T : TypeTable) (s : String) : Option TypeName :=
  ((PreludeTy.all.find? (·.name == s)).map .prelude).or (T.byText[s]?.map .declared)

theorem named_iff {T : TypeTable} {s : String} {n : TypeName} : T.named s = some n ↔ n.text = s ∧ n.among T.has = true := by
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

/-- The declaration of the type a spec writes as `s`. -/
def declNamed (T : TypeTable) (s : String) : Option TypeDecl := (T.named s).bind T.decl

theorem declNamed_eq_some {T : TypeTable} {s : String} {d : TypeDecl} :
    T.declNamed s = some d ↔ ∃ n, n.text = s ∧ T.decl n = some d := by
  rw [declNamed, Option.bind_eq_some_iff]
  refine ⟨fun ⟨n, h, hd⟩ => ⟨n, (named_iff.1 h).1, hd⟩, fun ⟨n, h, hd⟩ => ⟨n, named_iff.2 ⟨h, ?_⟩, hd⟩⟩
  rw [← decl_isSome, hd]; rfl

/-- The fingerprint of each declaration. -/
def fingerprint (T : TypeTable) : Fingerprints := fun n => TypeText.orUndeclared T.fingerprints[n]?

theorem fingerprint_eq (T : TypeTable) : T.fingerprint = TypeText.fingerprintsOf T.declarations := funext T.fingerprints_eq

/-- Each declaration's field types are within the table. -/
theorem field_within (T : TypeTable) {n : DeclaredName} {d : TypeDecl} (hd : T.lookup n = some d) {v : Alt Ty}
    (hv : v ∈ d.variants) {f : Field Ty} (hf : f ∈ v.fields) : f.ty.within T.has = true :=
  TypeDecl.within_iff.1 (Declaration.within_of_ordered T.ordered _ (mem_of_lookup hd)) v hv f hf

/-- The table with no declaration, so with the prelude's types alone. -/
def empty : TypeTable where
  declarations := []
  ordered := trivial
  distinct := nofun
  params := nofun
  byName := {}
  byName_eq := by simp [Declaration.find]
  byText := {}
  byText_eq := by simp [Declaration.among]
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
    rw [Std.HashMap.getElem?_insert, Declaration.among_append]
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

theorem has_push : (T.push d).has = d.adding T.has := Declaration.among_append

theorem lookup_push (n : DeclaredName) : (T.push d).lookup n = if d.name = n then some d.decl else T.lookup n := by
  rw [lookup_eq, lookup_eq]; simpa [push] using Declaration.find_append d.fresh n

theorem decl_push {n : TypeName} {e : TypeDecl} (h : T.decl n = some e) : (T.push d).decl n = some e := by
  cases n with
  | prelude p => exact h
  | declared n =>
    show (T.push d).lookup n = _
    rw [lookup_push, ite_eq_right]
    · exact h
    · rintro rfl; have := has_of_lookup h; rw [d.fresh] at this; cases this

theorem lookup_push_of_has {n : DeclaredName} (h : T.has n = true) : (T.push d).lookup n = T.lookup n := by
  rw [lookup_push, ite_eq_right]; rintro rfl; rw [d.fresh] at h; cases h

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
theorem TypeDecl.altsAt_push {T : TypeTable} (d : CheckedDecl T.has) {n : TypeName} (hn : n.among T.has = true)
    (args : List Ty) : TypeDecl.altsAt (T.push d) n args = TypeDecl.altsAt T n args := by
  cases n with
  | prelude p => rfl
  | declared n => simp only [altsAt_declared, TypeTable.lookup_push_of_has (show T.has n = true from hn)]

/-- Restriction: a declared type's variants before a push are those after it, or none (the pushed name has no
declaration before it). -/
theorem TypeDecl.altsAt_pull {T : TypeTable} (d : CheckedDecl T.has) (n : TypeName)
    (args : List Ty) : TypeDecl.altsAt T n args = TypeDecl.altsAt (T.push d) n args ∨ TypeDecl.altsAt T n args = [] := by
  cases hn : n.among T.has with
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


namespace TyAlg

variable {α : Type u} (A : TyAlg α)

/-- The meaning of each declared type in the table `T`. -/
def meanings (T : TypeTable) : Entries α := A.withPrelude (A.declsOf T.declarations)

/-- The meaning of `t` with the table `T`. -/
abbrev fold (T : TypeTable) (t : Ty) : α := A.interp (A.meanings T) none t
abbrev folds (T : TypeTable) (ts : List Ty) : List α := A.interps (A.meanings T) none ts
abbrev foldAlts (T : TypeTable) (vs : List (Alt Ty)) : α := A.interpAlts (A.meanings T) none vs

variable {A}

/-- A name means its declaration, read in the finished table. -/
theorem meanings_of_decl {T : TypeTable} : {n : TypeName} → {d : TypeDecl} → T.decl n = some d →
    A.meanings T n = A.entry (A.meanings T) d
  | .prelude p, _, h => by cases h; exact prelude_eq _ p
  | .declared _, _, h => declsFrom_mem T.ordered _ (TypeTable.mem_of_lookup h)

/-- A declared type means its variants at its arguments, for every algebra. -/
theorem fold_adt (T : TypeTable) (n : TypeName) (args : List Ty) :
    A.fold T (.adt n args) = A.foldAlts T (TypeDecl.altsAt T n args) := by
  simp only [fold, foldAlts, interp]
  rcases TypeDecl.altsAt_cases T n args with ⟨d, hd, ha⟩ | ⟨hd, ha⟩ <;> rw [ha]
  · rw [meanings_of_decl hd]; exact congrArg A.alts (interpVariants_inst _ args _)
  · cases n with
    | prelude p => cases hd
    | declared n =>
      refine congrFun (declsFrom_of_not_declared (S := fun _ => A.undeclared) fun d hm e => ?_) _
      have := TypeTable.has_of_lookup (e ▸ TypeTable.lookup_of_mem hm)
      rw [← TypeTable.lookup_isSome, show T.lookup n = none from hd] at this; cases this

theorem meanings_push {T : TypeTable} (d : CheckedDecl T.has) :
    ∀ n : TypeName, n.among T.has = true → A.meanings (T.push d) n = A.meanings T n :=
  withPrelude_congr (declsOf_push d.fresh)

/-- The meaning of `t` read from the table's memo `M`: `fold` (`foldBy_eq`). -/
def foldBy {T : TypeTable} (M : A.Memo T.declarations) (t : Ty) : α := A.interpBy M.meaning none t

theorem foldBy_eq {T : TypeTable} (M : A.Memo T.declarations) (t : Ty) : A.foldBy M t = A.fold T t := by
  rw [foldBy, interpBy_eq, M.meaning_eq]; rfl

theorem foldBy_tuple {T : TypeTable} (M : A.Memo T.declarations) (ts : List Ty) :
    A.foldBy M (.tuple ts) = A.tuple (ts.map (A.foldBy M)) := by
  change A.tuple (A.interpsBy _ _ ts) = _; rw [interpsBy_eq_map]; rfl

theorem foldBy_dsl {T : TypeTable} (M : A.Memo T.declarations) (k : Dsl) (ts : List Ty) :
    A.foldBy M (.dsl k ts) = A.dsl k ts (ts.map (A.foldBy M)) := by
  change A.dsl k ts (A.interpsBy _ _ ts) = _; rw [interpsBy_eq_map]; rfl

/-- A declared type means its variants at its arguments, read through the memo. -/
theorem foldBy_adt {T : TypeTable} (M : A.Memo T.declarations) (n : TypeName) (args : List Ty) :
    A.foldBy M (.adt n args) = A.alts ((TypeDecl.altsAt T n args).map fun a => a.tys.map (A.foldBy M)) := by
  rw [foldBy_eq, fold_adt, foldAlts, interpAlts, interpVariants_eq_map]
  congr; funext a; congr; funext t; exact (foldBy_eq M t).symm

/-- A pushed declaration changes the meaning of no type that names only earlier ones. -/
theorem fold_push {T : TypeTable} (d : CheckedDecl T.has) {t : Ty}
    (ht : t.within T.has = true) : A.fold (T.push d) t = A.fold T t := interp_congr (meanings_push d) none t ht

theorem foldAlts_push {T : TypeTable} (d : CheckedDecl T.has) {vs : List (Alt Ty)}
    (h : ∀ v ∈ vs, ∀ f ∈ v.fields, f.ty.within T.has = true) : A.foldAlts (T.push d) vs = A.foldAlts T vs :=
  congrArg A.alts (interpVariants_congr (meanings_push d) none vs h)

/-- Pushing a declaration changes the memo's meaning of no type within the table before it. -/
theorem foldBy_push {T : TypeTable} (d : CheckedDecl T.has) (M : A.Memo T.declarations)
    (M' : A.Memo (T.push d).declarations) {t : Ty} (ht : t.within T.has = true) : A.foldBy M' t = A.foldBy M t := by
  rw [foldBy_eq, foldBy_eq, fold_push d ht]

section
variable (hdsl : ∀ k ts ts' xs, A.dsl k ts xs = A.dsl k ts' xs)
include hdsl

theorem sndOnly_meanings (T : TypeTable) : SndOnly (A.meanings T) :=
  A.sndOnly_withPrelude hdsl (A.sndOnly_declsFrom hdsl (fun _ _ _ _ => rfl) _)

/-- At arguments that all mean `param`, a type means what it means alone. -/
theorem fold_inst (T : TypeTable) {args : List Ty} (h : ∀ a ∈ args, A.fold T a = A.param) (t : Ty) :
    A.fold T (t.inst args) = A.fold T t := by
  simp only [fold]
  rw [← interp_inst]
  refine interp_env hdsl (A.sndOnly_meanings hdsl T) (fun k => ?_) t
  simp only [envAt, interpArgs_eq_map, List.getElem?_map]
  cases hk : args[k]? with
  | none => rfl
  | some a => exact h a (List.mem_of_getElem? hk)


end

end TyAlg

namespace Ty

variable (T : TypeTable)

/-! Each Bool fold reads a declared type from the table's memo (`TypeTable.structureFree` and the others) and equals
the fold (`isStructureFree_eq_fold` and the others); a plural is the predicate of the tuple of its elements. -/
def comparable (t : Ty) : Bool := comparableAlg.foldBy T.comparable t
def comparables (ts : List Ty) : Bool := comparable T (.tuple ts)
def isStructureFree (t : Ty) : Bool := structureFreeAlg.foldBy T.structureFree t
def isStructureFrees (ts : List Ty) : Bool := isStructureFree T (.tuple ts)
def isStructureFreess (vs : List (Alt Ty)) : Bool := vs.all fun a => isStructureFrees T a.tys
def holdsFn (t : Ty) : Bool := holdsFnAlg.foldBy T.holdsFn t
def holdsFns (ts : List Ty) : Bool := holdsFn T (.tuple ts)
def size (t : Ty) : Nat := sizeAlg.fold T t
def sizes (ts : List Ty) : Nat := (sizeAlg.folds T ts).sum

end Ty

namespace Ty

variable {T}

theorem isStructureFree_eq_fold (t : Ty) : isStructureFree T t = structureFreeAlg.fold T t := TyAlg.foldBy_eq _ t

theorem isStructureFreess_eq_foldAlts (vs : List (Alt Ty)) :
    isStructureFreess T vs = structureFreeAlg.foldAlts T vs := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    show (isStructureFree T (.tuple a.tys) && isStructureFreess T vs) = (structureFreeAlg.fold T (.tuple a.tys) && _)
    rw [ih, isStructureFree_eq_fold]; rfl

/-- A pushed declaration changes no variant list's structure-freedom whose fields name only earlier declarations. -/
theorem isStructureFreess_push (d : CheckedDecl T.has) {vs : List (Alt Ty)}
    (h : ∀ v ∈ vs, ∀ f ∈ v.fields, f.ty.within T.has = true) :
    isStructureFreess (T.push d) vs = isStructureFreess T vs := by
  rw [isStructureFreess_eq_foldAlts, isStructureFreess_eq_foldAlts, structureFreeAlg.foldAlts_push d h]
section
variable {t k v r : Ty} {ts ps : List Ty} {i : TypeName} {u : TimeUnit} {d : Dsl}

@[simp] theorem comparable_int : comparable T .int = true := rfl
@[simp] theorem comparable_str : comparable T .str = true := rfl
@[simp] theorem comparable_bool : comparable T .bool = true := rfl
@[simp] theorem comparable_param {n : Nat} : comparable T (.param n) = true := rfl
@[simp] theorem comparable_point : comparable T (.point u) = true := rfl
@[simp] theorem comparable_span : comparable T .span = true := rfl
@[simp] theorem comparable_id : comparable T .id = true := rfl
@[simp] theorem comparable_list : comparable T (.list t) = comparable T t := rfl
@[simp] theorem comparable_bag : comparable T (.bag t) = comparable T t := rfl
@[simp] theorem comparable_table : comparable T (.table k v) = (comparable T k && comparable T v) := rfl
@[simp] theorem comparable_tuple : comparable T (.tuple ts) = comparables T ts := rfl
@[simp] theorem comparable_fn : comparable T (.fn ps r) = false := rfl
@[simp] theorem comparable_dsl : comparable T (.dsl d ts) = (d == .fresh) := rfl
@[simp] theorem comparables_nil : comparables T [] = true := rfl
@[simp] theorem comparables_cons : comparables T (t :: ts) = (comparable T t && comparables T ts) := rfl
@[simp] theorem comparable_adt :
    comparable T (.adt i ts) = (TypeDecl.altsAt T i ts).all fun a => a.tys.all (comparable T) := by
  simp only [comparable]; rw [TyAlg.foldBy_adt T.comparable i ts]; simp [comparableAlg, Function.comp_def, comparable]

@[simp] theorem isStructureFree_int : isStructureFree T .int = true := rfl
@[simp] theorem isStructureFree_str : isStructureFree T .str = true := rfl
@[simp] theorem isStructureFree_bool : isStructureFree T .bool = true := rfl
@[simp] theorem isStructureFree_param {n : Nat} : isStructureFree T (.param n) = true := rfl
@[simp] theorem isStructureFree_point : isStructureFree T (.point u) = true := rfl
@[simp] theorem isStructureFree_span : isStructureFree T .span = true := rfl
@[simp] theorem isStructureFree_id : isStructureFree T .id = true := rfl
@[simp] theorem isStructureFree_list : isStructureFree T (.list t) = isStructureFree T t := rfl
@[simp] theorem isStructureFree_bag : isStructureFree T (.bag t) = isStructureFree T t := rfl
@[simp] theorem isStructureFree_table : isStructureFree T (.table k v) = (isStructureFree T k && isStructureFree T v) := rfl
@[simp] theorem isStructureFree_tuple : isStructureFree T (.tuple ts) = isStructureFrees T ts := rfl
@[simp] theorem isStructureFree_fn : isStructureFree T (.fn ps r) = (isStructureFrees T ps && isStructureFree T r) := rfl
@[simp] theorem isStructureFree_dsl : isStructureFree T (.dsl d ts) = (d == .fresh) := rfl
@[simp] theorem isStructureFrees_nil : isStructureFrees T [] = true := rfl
@[simp] theorem isStructureFrees_cons : isStructureFrees T (t :: ts) = (isStructureFree T t && isStructureFrees T ts) := rfl
@[simp] theorem isStructureFree_adt : isStructureFree T (.adt i ts) = isStructureFreess T (TypeDecl.altsAt T i ts) := by
  rw [isStructureFree_eq_fold, isStructureFreess_eq_foldAlts]; exact TyAlg.fold_adt T i ts
@[simp] theorem isStructureFreess_nil : isStructureFreess T [] = true := rfl
@[simp] theorem isStructureFreess_cons {a : Alt Ty} {vs : List (Alt Ty)} :
    isStructureFreess T (a :: vs) = (isStructureFrees T a.tys && isStructureFreess T vs) := rfl

@[simp] theorem holdsFn_int : holdsFn T .int = false := rfl
@[simp] theorem holdsFn_str : holdsFn T .str = false := rfl
@[simp] theorem holdsFn_bool : holdsFn T .bool = false := rfl
@[simp] theorem holdsFn_param {n : Nat} : holdsFn T (.param n) = false := rfl
@[simp] theorem holdsFn_point : holdsFn T (.point u) = false := rfl
@[simp] theorem holdsFn_span : holdsFn T .span = false := rfl
@[simp] theorem holdsFn_id : holdsFn T .id = false := rfl
@[simp] theorem holdsFn_list : holdsFn T (.list t) = holdsFn T t := rfl
@[simp] theorem holdsFn_bag : holdsFn T (.bag t) = holdsFn T t := rfl
@[simp] theorem holdsFn_table : holdsFn T (.table k v) = (holdsFn T k || holdsFn T v) := rfl
@[simp] theorem holdsFn_tuple : holdsFn T (.tuple ts) = holdsFns T ts := rfl
@[simp] theorem holdsFn_fn : holdsFn T (.fn ps r) = true := rfl
@[simp] theorem holdsFn_dsl : holdsFn T (.dsl d ts) = false := rfl
@[simp] theorem holdsFns_nil : holdsFns T [] = false := rfl
@[simp] theorem holdsFns_cons : holdsFns T (t :: ts) = (holdsFn T t || holdsFns T ts) := rfl
@[simp] theorem holdsFn_adt :
    holdsFn T (.adt i ts) = (TypeDecl.altsAt T i ts).any fun a => a.tys.any (holdsFn T) := by
  simp only [holdsFn]; rw [TyAlg.foldBy_adt T.holdsFn i ts]; simp [holdsFnAlg, Function.comp_def, holdsFn]

@[simp] theorem sizes_nil : sizes T [] = 0 := rfl
@[simp] theorem sizes_cons : sizes T (t :: ts) = size T t + sizes T ts := rfl
theorem sizes_append (a b : List Ty) : sizes T (a ++ b) = sizes T a + sizes T b := by
  simp [sizes, TyAlg.interps_eq_map]
@[simp] theorem size_int : size T .int = 1 := rfl
@[simp] theorem size_str : size T .str = 1 := rfl
@[simp] theorem size_bool : size T .bool = 1 := rfl
@[simp] theorem size_list : size T (.list t) = 1 + size T t := rfl
@[simp] theorem size_bag : size T (.bag t) = 1 + size T t := rfl
@[simp] theorem size_table : size T (.table k v) = 1 + size T k + size T v := rfl
@[simp] theorem size_fn : size T (.fn ps r) = 1 + sizes T ps + size T r := by
  simp [size, sizes, TyAlg.fold, TyAlg.folds, TyAlg.interp, Ty.sizeAlg]
@[simp] theorem size_param {n : Nat} : size T (.param n) = 1 := rfl
@[simp] theorem size_point : size T (.point u) = 1 := rfl
@[simp] theorem size_span : size T .span = 1 := rfl
@[simp] theorem size_id : size T .id = 1 := rfl
@[simp] theorem size_dsl : size T (.dsl d ts) = 1 + sizes T ts := rfl
@[simp] theorem size_tuple : size T (.tuple ts) = 1 + sizes T ts := rfl
@[simp] theorem size_adt : size T (.adt i ts) = 1 + ((TypeDecl.altsAt T i ts).map fun a => sizes T a.tys).sum := by
  simp only [size, TyAlg.fold_adt, TyAlg.foldAlts, TyAlg.interpAlts]
  show 1 + _ = _
  congr 2
  generalize TypeDecl.altsAt T i ts = vs
  induction vs with
  | nil => rfl
  | cons a vs ih => simp only [TyAlg.interpVariants, List.map_cons, ih]; rfl
theorem size_pos (t : Ty) : 0 < size T t := by
  cases t <;> simp <;> omega
theorem size_le_sizes {ts : List Ty} (h : t ∈ ts) : size T t ≤ sizes T ts := by
  induction ts with
  | nil => cases h
  | cons u ts ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h; simp; omega

theorem size_lt_list : size T t < size T (.list t) := by simp
theorem size_lt_table_key : size T k < size T (.table k v) := by simp; omega
theorem size_lt_table_value : size T v < size T (.table k v) := by simp; omega
theorem size_lt_tuple (h : t ∈ ts) : size T t < size T (.tuple ts) := by have := size_le_sizes (T := T) h; simp; omega
theorem size_lt_fn_param (h : t ∈ ps) : size T t < size T (.fn ps r) := by have := size_le_sizes (T := T) h; simp; omega
theorem size_lt_fn_result : size T r < size T (.fn ps r) := by simp; omega
theorem size_lt_dsl (h : t ∈ ts) : size T t < size T (.dsl d ts) := by have := size_le_sizes (T := T) h; simp; omega

theorem sizes_lt_adt {a : Alt Ty} (h : a ∈ TypeDecl.altsAt T i ts) : sizes T a.tys < size T (.adt i ts) := by
  rw [size_adt]
  have : ∀ (l : List Nat), sizes T a.tys ∈ l → sizes T a.tys ≤ l.sum := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons y l ih =>
      rcases List.mem_cons.1 hl with rfl | hl
      · simp
      · have := ih hl; simp; omega
  have := this _ (List.mem_map_of_mem (f := fun a => sizes T a.tys) h)
  omega
theorem size_lt_adt {a : Alt Ty} (ha : a ∈ TypeDecl.altsAt T i ts) (ht : t ∈ a.tys) : size T t < size T (.adt i ts) :=
  Nat.lt_of_le_of_lt (size_le_sizes ht) (sizes_lt_adt ha)

end

/-- Recursion through a type and its declared types' variants decreases `Ty.size`: a function on types or their values
says `termination_by t => t.size T` and the default `decreasing_by` closes the steps. -/
macro_rules | `(tactic| decreasing_trivial) => `(tactic| first
  | exact Tazuna.Ir.Ty.size_lt_list
  | exact Tazuna.Ir.Ty.size_lt_table_key | exact Tazuna.Ir.Ty.size_lt_table_value
  | exact Tazuna.Ir.Ty.size_lt_tuple ‹_› | exact Tazuna.Ir.Ty.size_lt_fn_param ‹_›
  | exact Tazuna.Ir.Ty.size_lt_fn_result | exact Tazuna.Ir.Ty.size_lt_dsl ‹_›
  | exact Tazuna.Ir.Ty.size_lt_adt (List.get_mem _ _) ‹_› | exact Tazuna.Ir.Ty.size_lt_adt ‹_› ‹_›
  | exact Nat.lt_of_lt_of_eq (Tazuna.Ir.Ty.size_lt_adt (List.get_mem _ _) ‹_›) Tazuna.Ir.Ty.size_adt
  | exact Nat.lt_of_lt_of_eq (Tazuna.Ir.Ty.size_lt_adt ‹_› ‹_›) Tazuna.Ir.Ty.size_adt
  | exact Tazuna.Ir.Ty.size_lt_dsl (List.mem_singleton_self _))

theorem isStructureFrees_iff {ts : List Ty} : isStructureFrees T ts = true ↔ ∀ t ∈ ts, isStructureFree T t = true := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]

theorem comparables_iff {ts : List Ty} : comparables T ts = true ↔ ∀ t ∈ ts, comparable T t = true := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]

theorem holdsFns_eq_false {ts : List Ty} : holdsFns T ts = false ↔ ∀ t ∈ ts, holdsFn T t = false := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]

theorem comparable_adt_iff {i : TypeName} {ts : List Ty} :
    comparable T (.adt i ts) = true ↔ ∀ a ∈ TypeDecl.altsAt T i ts, ∀ t ∈ a.tys, comparable T t = true := by
  simp

theorem isStructureFree_adt_iff {i : TypeName} {ts : List Ty} :
    isStructureFree T (.adt i ts) = true ↔ ∀ a ∈ TypeDecl.altsAt T i ts, ∀ t ∈ a.tys, isStructureFree T t = true := by
  rw [isStructureFree_adt]
  simp only [isStructureFreess, List.all_eq_true, isStructureFrees_iff]

/-- Instantiating at structure-free arguments keeps a type's structure-freedom. -/
theorem isStructureFree_inst {args : List Ty} (h : ∀ a ∈ args, isStructureFree T a = true) (t : Ty) :
    isStructureFree T (t.inst args) = isStructureFree T t := by
  simp only [isStructureFree_eq_fold] at h ⊢
  exact structureFreeAlg.fold_inst (fun _ _ _ _ => rfl) T h t

end Ty

end Tazuna.Ir
