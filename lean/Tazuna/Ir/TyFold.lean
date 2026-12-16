import Tazuna.Ir.TyAlg
import Tazuna.Ir.TypeKey
import Std.Data.HashMap

namespace Tazuna.Ir

universe u

/-- The first index at which `l` declares the name `n`. -/
def TypeDecl.indexOf (l : List TypeDecl) (n : String) : Option Nat := l.findIdx? (·.name == n)

/-- A name index of `l` extended by one declaration keeps the first index of each name, as `indexOf` reads it. -/
theorem TypeDecl.names_push {m : Std.HashMap String Nat} {l : List TypeDecl}
    (hm : ∀ n, m[n]? = TypeDecl.indexOf l n) (d : TypeDecl) (n : String) :
    (m.insertIfNew d.name l.length)[n]? = TypeDecl.indexOf (l ++ [d]) n := by
  rw [Std.HashMap.getElem?_insertIfNew, indexOf, List.findIdx?_append, ← indexOf, ← hm]
  by_cases e : d.name = n
  · subst e
    by_cases hin : d.name ∈ m
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (Std.HashMap.isSome_getElem?_iff_mem.2 hin)
      simp [hin]
    · rw [Std.HashMap.getElem?_eq_none hin]; simp [hin]
  · have : (d.name == n) = false := by simpa using e
    simp [this]

/-- The name index of `l`: each name at the first index declaring it. -/
def TypeDecl.nameIndex (l : List TypeDecl) : Std.HashMap String Nat :=
  (l.foldl (fun (p : Std.HashMap String Nat × Nat) d => (p.1.insertIfNew d.name p.2, p.2 + 1)) ({}, 0)).1

theorem TypeDecl.nameIndex_eq (l : List TypeDecl) (n : String) : (TypeDecl.nameIndex l)[n]? = TypeDecl.indexOf l n := by
  suffices h : ∀ (r pre : List TypeDecl) (m : Std.HashMap String Nat), (∀ n, m[n]? = indexOf pre n) →
      ∀ n, (r.foldl (fun (p : Std.HashMap String Nat × Nat) d => (p.1.insertIfNew d.name p.2, p.2 + 1))
        (m, pre.length)).1[n]? = indexOf (pre ++ r) n from
    h l [] {} (fun n => by simp [indexOf]) n
  intro r
  induction r with
  | nil => intro pre m hm n; simpa using hm n
  | cons d r ih =>
    intro pre m hm n
    have := ih (pre ++ [d]) _ (names_push hm d)
    simpa [List.foldl_cons, List.length_append] using this n

/-- The declaration table, checked once: the prelude's declarations come first (`preludeFirst`), each declaration
names only the ones before it (`ordered`), has distinct variant names, atoms and labels (`distinct`) and names only
its own parameters (`params`), and what the
engine reads of each declaration is stored with its defining equation: whether it names a parameter, its index by name
(a symbol table), its key as type text names it, and its meaning in each Bool fold the engine evaluates
(`TyAlg.Memo`). Reading a declared type or a fact of it is then one read: no guard and no walk (`TypeDecl.altsAt`). -/
structure TypeTable where
  decls : Array TypeDecl
  ordered : TypeDecl.Ordered decls.toList
  preludeFirst : prelude <+: decls.toList
  distinct : ∀ d ∈ decls.toList, d.Distinct
  params : ∀ d ∈ decls.toList, d.paramsBelow = true
  noParams : Array Bool
  noParams_eq : noParams = decls.map TypeDecl.noParam
  names : Std.HashMap String Nat
  names_eq : ∀ n, names[n]? = TypeDecl.indexOf decls.toList n
  keys : Array DeclKey
  keys_eq : keys = TypeText.declKeys decls.toList
  structureFree : Ty.structureFreeAlg.Memo decls.toList
  comparable : Ty.comparableAlg.Memo decls.toList
  holdsFn : Ty.holdsFnAlg.Memo decls.toList
  plain : Ty.plainAlg.Memo decls.toList
  encodes : Ty.encodesAlg.Memo decls.toList
  orderable : Ty.orderableAlg.Memo decls.toList
  keyable : Ty.keyableAlg.Memo decls.toList
  sorted : Ty.sortedAlg.Memo decls.toList

namespace TypeTable

abbrev toList (T : TypeTable) : List TypeDecl := T.decls.toList
abbrev size (T : TypeTable) : Nat := T.decls.size

theorem length_toList (T : TypeTable) : T.toList.length = T.size := Array.length_toList

theorem mem_toList {T : TypeTable} {i : Nat} {d : TypeDecl} (h : T.decls[i]? = some d) : d ∈ T.toList :=
  Array.mem_toList_iff.2 (Array.mem_of_getElem? h)

/-- Each declaration's field types are within the table: each names only declarations before it (`ordered`). -/
theorem field_within (T : TypeTable) {d : TypeDecl} (hd : d ∈ T.toList) {v : Alt Ty} (hv : v ∈ d.variants)
    {f : Field Ty} (hf : f ∈ v.fields) : f.ty.within T.size = true := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hd
  have hlt : i < T.size := T.length_toList ▸ (List.getElem?_eq_some_iff.1 hi).1
  exact Ty.within_mono (Nat.le_of_lt hlt) _ (T.ordered i d hi v hv f hf)

theorem preludeIn (T : TypeTable) : PreludeIn T.size := T.length_toList ▸ T.preludeFirst.length_le

/-- A prelude type's declaration is the prelude's, whatever the table. -/
theorem getElem?_prelude (T : TypeTable) {i : Nat} (hi : i < prelude.length) : T.toList[i]? = prelude[i]? := by
  obtain ⟨R, e⟩ := T.preludeFirst
  show T.decls.toList[i]? = _
  rw [← e, List.getElem?_append_left hi]

theorem size_keys (T : TypeTable) : T.keys.size = T.size := by
  rw [T.keys_eq, TypeText.size_declKeys, length_toList]

/-- The index of the declaration named `n`, read from the name index. -/
def index (T : TypeTable) (n : String) : Option Nat := T.names[n]?

theorem index_eq (T : TypeTable) (n : String) : T.index n = T.toList.findIdx? (·.name == n) := T.names_eq n

/-- The declaration named `n`, read from the name index. -/
def lookup (T : TypeTable) (n : String) : Option TypeDecl := (T.index n).bind (T.decls[·]?)

theorem lookup_eq (T : TypeTable) (n : String) : T.lookup n = T.toList.find? (·.name == n) := by
  rw [lookup, index_eq, List.find?_eq_bind_findIdx?_getElem?]; simp

theorem index_of_lookup {T : TypeTable} {n : String} {d : TypeDecl} (h : T.lookup n = some d) :
    ∃ i, T.index n = some i ∧ T.decls[i]? = some d :=
  Option.bind_eq_some_iff.1 h

theorem mem_of_lookup {T : TypeTable} {n : String} {d : TypeDecl} (h : T.lookup n = some d) : d ∈ T.toList :=
  have ⟨_, _, hd⟩ := index_of_lookup h; mem_toList hd

theorem name_of_lookup {T : TypeTable} {n : String} {d : TypeDecl} (h : T.lookup n = some d) : d.name = n := by
  rw [lookup_eq] at h; simpa using List.find?_some h

/-- The table of the declarations `l`, which start with the prelude's, each name only the ones before it and their own
parameters, and each have distinct variant names, atoms and labels. -/
def ofList (l : List TypeDecl) (h : TypeDecl.Ordered l) (hp : prelude <+: l) (hd : ∀ d ∈ l, d.Distinct)
    (hb : ∀ d ∈ l, d.paramsBelow = true) : TypeTable :=
  ⟨l.toArray, h, hp, by simpa using hd, by simpa using hb, (l.map TypeDecl.noParam).toArray, by simp, TypeDecl.nameIndex l,
    TypeDecl.nameIndex_eq l, TypeText.declKeys l, by simp, TyAlg.Memo.of _ l, TyAlg.Memo.of _ l, TyAlg.Memo.of _ l,
    TyAlg.Memo.of _ l, TyAlg.Memo.of _ l, TyAlg.Memo.of _ l, TyAlg.Memo.of _ l, TyAlg.Memo.of _ l⟩

@[simp] theorem toList_ofList (l : List TypeDecl) (h : TypeDecl.Ordered l) (hp : prelude <+: l)
    (hd : ∀ d ∈ l, d.Distinct) (hb : ∀ d ∈ l, d.paramsBelow = true) : (ofList l h hp hd hb).toList = l := rfl

/-- The table of the prelude's declarations alone. -/
def ofPrelude : TypeTable :=
  ofList prelude (TypeDecl.ordered_of_allBelow (by decide)) (List.prefix_refl _) (by decide) (by decide)

/-- The table with `d` declared after its declarations. -/
def push (T : TypeTable) (d : CheckedDecl T.size) : TypeTable :=
  ⟨T.decls.push d.decl,
    by rw [Array.toList_push]; exact TypeDecl.ordered_append T.ordered (by rw [Array.length_toList]; exact d.below),
    by rw [Array.toList_push]; exact T.preludeFirst.trans (List.prefix_append _ _),
    by
      rw [Array.toList_push]; intro e he
      rcases List.mem_append.1 he with he | he
      · exact T.distinct e he
      · rw [List.mem_singleton.1 he]; exact d.distinct,
    by
      rw [Array.toList_push]; intro e he
      rcases List.mem_append.1 he with he | he
      · exact T.params e he
      · rw [List.mem_singleton.1 he]; exact d.params,
    T.noParams.push d.decl.noParam, by rw [T.noParams_eq, Array.map_push],
    T.names.insertIfNew d.decl.name T.size, by
      intro n; rw [Array.toList_push, ← TypeDecl.names_push T.names_eq _ n, length_toList],
    T.keys.push (TypeText.keyOf T.keys d.decl), by
      rw [Array.toList_push, TypeText.declKeys_append_singleton, T.keys_eq],
    Array.toList_push ▸ T.structureFree.push d.decl,
    Array.toList_push ▸ T.comparable.push d.decl,
    Array.toList_push ▸ T.holdsFn.push d.decl,
    Array.toList_push ▸ T.plain.push d.decl,
    Array.toList_push ▸ T.encodes.push d.decl,
    Array.toList_push ▸ T.orderable.push d.decl,
    Array.toList_push ▸ T.keyable.push d.decl,
    Array.toList_push ▸ T.sorted.push d.decl⟩

variable {T : TypeTable} {d : CheckedDecl T.size}

theorem size_push : (T.push d).size = T.size + 1 := Array.size_push _

theorem toList_push : (T.push d).toList = T.toList ++ [d.decl] :=
  Array.toList_push

end TypeTable

/-- The variants of the `i`-th declared type at the arguments `args`: a prelude type's from the prelude, which the
table starts with (`TypeTable.preludeFirst`), any other's from the table; an index out of the table has none
(`altsAt_of_mem`, `altsAt_of_size_le`). The prelude branch reads the constant so that a
prelude type's variants reduce by definition at any table: what evaluation and the relational semantics do with a
`Result` or an `Option` value (`Ty.relWith`, `Pat.match`, `enc`) then unfolds in proofs about an abstract table. -/
def TypeDecl.altsAt (T : TypeTable) (i : Nat) (args : List Ty) : List (Alt Ty) :=
  if h : i < prelude.length then (prelude[i]'h).alts args
  else if hi : i < T.decls.size then
    if T.noParams[i]'(by rw [T.noParams_eq, Array.size_map]; exact hi) then T.decls[i].variants
    else T.decls[i].alts args
  else []

/-- A declared type's variants are its declaration's at its arguments. -/
theorem TypeDecl.altsAt_of_mem (T : TypeTable) {i : Nat} {d : TypeDecl}
    (hd : T.decls[i]? = some d) (args : List Ty) : TypeDecl.altsAt T i args = d.alts args := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 hd
  unfold TypeDecl.altsAt
  split
  · rename_i h
    have e := T.getElem?_prelude h
    rw [Array.getElem?_toList, hd, List.getElem?_eq_getElem h, Option.some.injEq] at e
    rw [e]
  have hn : T.noParams[i]'(by rw [T.noParams_eq, Array.size_map]; exact hi) = T.decls[i].noParam := by
    simp only [T.noParams_eq, Array.getElem_map]
  split
  · rename_i e
    exact (instss_noParam args (by simpa [hn, TypeDecl.noParam] using e)).symm
  · rfl

/-- An index past the table names no declaration and has no variants. -/
theorem TypeDecl.altsAt_of_size_le (T : TypeTable) {i : Nat} (hi : T.size ≤ i) (args : List Ty) :
    TypeDecl.altsAt T i args = [] := by
  have hp : ¬ i < prelude.length := fun h => absurd (Nat.lt_of_lt_of_le h (T.length_toList ▸ T.preludeFirst.length_le)) (by omega)
  simp [TypeDecl.altsAt, hp, Nat.not_lt.2 hi]

/-- A declared type's variants, by whether its index is in the table. -/
theorem TypeDecl.altsAt_cases (T : TypeTable) (i : Nat) (args : List Ty) :
    (∃ d, T.toList[i]? = some d ∧ TypeDecl.altsAt T i args = d.alts args) ∨
      (T.toList[i]? = none ∧ TypeDecl.altsAt T i args = []) := by
  cases hd : T.toList[i]? with
  | some d => exact .inl ⟨d, rfl, altsAt_of_mem T (by rw [← Array.getElem?_toList]; exact hd) args⟩
  | none =>
    exact .inr ⟨rfl, altsAt_of_size_le T (by rw [← T.length_toList]; exact List.getElem?_eq_none_iff.1 hd) args⟩

/-- The variants of a declared type have distinct atoms: the table holds it of each declaration, and instantiating
renames no variant. -/
theorem TypeTable.atoms_nodup (T : TypeTable) (i : Nat) (args : List Ty) :
    ((TypeDecl.altsAt T i args).map (atomName ·.name)).Nodup := by
  by_cases hi : i < T.size
  · have hd : T.decls[i]? = some T.decls[i] := by simp [hi]
    rw [TypeDecl.altsAt_of_mem T hd, TypeDecl.alts]
    have := congrArg (List.map atomName) (Ty.instss_names args T.decls[i].variants)
    simp only [List.map_map, Function.comp_def] at this
    rw [this]; exact (T.distinct _ (mem_toList hd)).2.1
  · rw [TypeDecl.altsAt_of_size_le T (by omega)]; exact List.nodup_nil

/-- The variants of a declared type have distinct names. -/
theorem TypeTable.names_nodup (T : TypeTable) (i : Nat) (args : List Ty) :
    ((TypeDecl.altsAt T i args).map (·.name)).Nodup := by
  by_cases hi : i < T.size
  · have hd : T.decls[i]? = some T.decls[i] := by simp [hi]
    rw [TypeDecl.altsAt_of_mem T hd, TypeDecl.alts, Ty.instss_names]
    exact (T.distinct _ (mem_toList hd)).1
  · rw [TypeDecl.altsAt_of_size_le T (by omega)]; exact List.nodup_nil

/-- Each variant of a declared type has distinct wire keys. -/
theorem TypeTable.labelKeys_nodup (T : TypeTable) (i : Nat) (args : List Ty) :
    ∀ a ∈ TypeDecl.altsAt T i args, (labelKeys a.labels).Nodup := by
  by_cases hi : i < T.size
  · have hd : T.decls[i]? = some T.decls[i] := by simp [hi]
    rw [TypeDecl.altsAt_of_mem T hd, TypeDecl.alts]
    intro a ha
    obtain ⟨v, hv, e⟩ := List.mem_map.1 (Ty.instss_labels args _ ▸ List.mem_map_of_mem (f := Alt.labels) ha)
    rw [← e]; exact (T.distinct _ (mem_toList hd)).2.2 v hv
  · rw [TypeDecl.altsAt_of_size_le T (by omega)]; nofun

theorem TypeTable.length_le_wired (T : TypeTable) : T.size ≤ (TypeDecl.wired T.toList).length :=
  T.length_toList ▸ TypeDecl.length_le_wired

/-- A pushed declaration changes no earlier declaration's variants. -/
theorem TypeDecl.altsAt_push {T : TypeTable} (d : CheckedDecl T.size) {i : Nat} (hi : i < T.size)
    (args : List Ty) : TypeDecl.altsAt (T.push d) i args = TypeDecl.altsAt T i args := by
  have hd : T.decls[i]? = some T.decls[i] := by simp [hi]
  have hd' : (T.push d).decls[i]? = some T.decls[i] := by
    rw [← Array.getElem?_toList]; change (T.push d).toList[i]? = _
    rw [TypeTable.toList_push, List.getElem?_append_left (by rw [T.length_toList]; exact hi), Array.getElem?_toList, hd]
  rw [altsAt_of_mem _ hd', altsAt_of_mem _ hd]

/-- Restriction: a declared type's variants before a push are those after it, or none (the pushed index and the
indices past it name no declaration before it). -/
theorem TypeDecl.altsAt_pull {T : TypeTable} (d : CheckedDecl T.size) (i : Nat)
    (args : List Ty) : TypeDecl.altsAt T i args = TypeDecl.altsAt (T.push d) i args ∨ TypeDecl.altsAt T i args = [] := by
  by_cases hi : i < T.size
  · exact .inl (altsAt_push d hi args).symm
  · exact .inr (altsAt_of_size_le T (by omega) args)

theorem TypeDecl.mem_altsAt_pull {T : TypeTable} (d : CheckedDecl T.size) {i : Nat}
    {args : List Ty} {a : Alt Ty} (h : a ∈ TypeDecl.altsAt T i args) : a ∈ TypeDecl.altsAt (T.push d) i args := by
  rcases altsAt_pull d i args with e | e
  · exact e ▸ h
  · rw [e] at h; cases h

/-- The pushed declaration's variants, read against the table before it. -/
theorem TypeDecl.altsAt_push_last {T : TypeTable} (d : CheckedDecl T.size)
    (args : List Ty) : TypeDecl.altsAt (T.push d) T.size args = d.decl.alts args := by
  refine altsAt_of_mem _ ?_ args
  rw [← Array.getElem?_toList]; change (T.push d).toList[T.size]? = _
  rw [TypeTable.toList_push, List.getElem?_append_right (by simp),
    show T.size - T.toList.length = 0 by simp, List.getElem?_cons_zero]

/-- A prelude type's variants are the prelude's, whatever the table. -/
theorem TypeDecl.altsAt_prelude (T : TypeTable) {i : Nat} (hi : i < prelude.length) (args : List Ty) :
    TypeDecl.altsAt T i args = (prelude[i]'hi).alts args := by
  simp [altsAt, hi]

section
variable (T : TypeTable) (a e d c i k : Ty)

@[simp] theorem TypeDecl.altsAt_nil (args : List Ty) : TypeDecl.altsAt T 0 args = [⟨"Nil", []⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_result : TypeDecl.altsAt T 1 [a, e] = [⟨"Ok", [⟨none, a⟩]⟩, ⟨"Error", [⟨none, e⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_option : TypeDecl.altsAt T 2 [a] = [⟨"Some", [⟨none, a⟩]⟩, ⟨"None", []⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_pickError : TypeDecl.altsAt T 3 [] = [⟨"Empty", []⟩, ⟨"Tie", []⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_commandContext : TypeDecl.altsAt T 4 [d, c, i] = [⟨"CommandContext", [⟨some "data", d⟩, ⟨some "caller", c⟩, ⟨some "payload", i⟩, ⟨some "now", .point .ms⟩, ⟨some "fresh", .dsl .fresh []⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_next : TypeDecl.altsAt T 5 [a] = [⟨"Stay", []⟩, ⟨"Enter", [⟨none, a⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_timer : TypeDecl.altsAt T 6 [a] = [⟨"Timer", [⟨some "at", .point .ms⟩, ⟨some "enter", a⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_machineContext : TypeDecl.altsAt T 7 [d, k, a] = [⟨"MachineContext", [⟨some "data", d⟩, ⟨some "key", k⟩, ⟨some "state", a⟩, ⟨some "now", .point .ms⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_reactionContext : TypeDecl.altsAt T 8 [d] = [⟨"ReactionContext", [⟨some "data", d⟩, ⟨some "now", .point .ms⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_queryContext : TypeDecl.altsAt T 9 [d, c, i] = [⟨"QueryContext", [⟨some "data", d⟩, ⟨some "caller", c⟩, ⟨some "payload", i⟩, ⟨some "now", .point .ms⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_ownCommandContext : TypeDecl.altsAt T 11 [d, i] = [⟨"OwnCommandContext", [⟨some "data", d⟩, ⟨some "payload", i⟩, ⟨some "now", .point .ms⟩, ⟨some "fresh", .dsl .fresh []⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_applyContext : TypeDecl.altsAt T 12 [d] = [⟨"ApplyContext", [⟨some "data", d⟩, ⟨some "now", .point .ms⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_timerContext : TypeDecl.altsAt T 13 [d, k, a] = [⟨"TimerContext", [⟨some "data", d⟩, ⟨some "key", k⟩, ⟨some "state", a⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_ownQueryContext : TypeDecl.altsAt T 14 [d, i] = [⟨"OwnQueryContext", [⟨some "data", d⟩, ⟨some "payload", i⟩, ⟨some "now", .point .ms⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_ownAfter : TypeDecl.altsAt T 15 [d, i] = [⟨"OwnAfter", [⟨some "ctx", Ty.ownCommandContext d i⟩, ⟨some "data", d⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_after : TypeDecl.altsAt T 16 [d, c, i] = [⟨"After", [⟨some "ctx", Ty.commandContext d c i⟩, ⟨some "data", d⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl

end


namespace TyAlg

variable {α : Type u} (A : TyAlg α)

/-- The table's meanings, built in table order, the prelude's wired in (`TypeDecl.wired`). -/
def decls (T : TypeTable) : Decls α := A.declsFrom [] (TypeDecl.wired T.toList)

/-- The meaning of `t` with the table `T`. -/
abbrev fold (T : TypeTable) (t : Ty) : α := A.interp (A.decls T) none t
abbrev folds (T : TypeTable) (ts : List Ty) : List α := A.interps (A.decls T) none ts
abbrev foldAlts (T : TypeTable) (vs : List (Alt Ty)) : α := A.interpAlts (A.decls T) none vs

variable {A}

/-- A declared type means its variants at its arguments, for every algebra. -/
theorem fold_adt (T : TypeTable) (i : Nat) (args : List Ty) :
    A.fold T (.adt i args) = A.foldAlts T (TypeDecl.altsAt T i args) := by
  simp only [fold, foldAlts, interp, decls, TypeDecl.wired_of_prefix T.preludeFirst]
  rcases TypeDecl.altsAt_cases T i args with ⟨d, hd, ha⟩ | ⟨hd, ha⟩
  · rw [ha]
    obtain ⟨P, R, e, hP⟩ := A.declsFrom_getElem? hd
    have hi : (A.declsFrom [] T.toList)[i]? = some (A.entry P d) := by rw [e, ← hP]; simp
    simp only [hi, Option.getD_some, entry, interpAlts]
    rw [← interpVariants_append (S := P) (A.entry P d :: R) _ _ (hP ▸ T.ordered i d hd), ← e, interpVariants_inst]
    rfl
  · have : (A.declsFrom [] T.toList)[i]? = none :=
      List.getElem?_eq_none (by rw [length_declsFrom_nil]; exact List.getElem?_eq_none_iff.1 hd)
    simp [ha, this, interpAlts, interpVariants]

theorem decls_push (T : TypeTable) (d : CheckedDecl T.size) :
    ∃ R, A.decls (T.push d) = A.decls T ++ R := by
  obtain ⟨R, e⟩ := TypeDecl.wired_push T.toList d.decl
  simp only [decls, TypeTable.toList_push, e, declsFrom_append]; exact declsFrom_prefix _ _

/-- The meaning of `t` read from the table's memo `M`: `fold` (`foldBy_eq`). -/
def foldBy {T : TypeTable} (M : A.Memo T.toList) (t : Ty) : α := A.interpBy M.decls M.consts none t

theorem foldBy_eq {T : TypeTable} (M : A.Memo T.toList) (t : Ty) : A.foldBy M t = A.fold T t := by
  rw [foldBy, interpBy_eq M.consts_ok, M.decls_eq, fold, decls, TypeDecl.wired_of_prefix T.preludeFirst]

theorem foldBy_tuple {T : TypeTable} (M : A.Memo T.toList) (ts : List Ty) :
    A.foldBy M (.tuple ts) = A.tuple (ts.map (A.foldBy M)) := by
  change A.tuple (A.interpsBy _ _ _ ts) = _; rw [interpsBy_eq_map]; rfl

theorem foldBy_dsl {T : TypeTable} (M : A.Memo T.toList) (k : Dsl) (ts : List Ty) :
    A.foldBy M (.dsl k ts) = A.dsl k ts (ts.map (A.foldBy M)) := by
  change A.dsl k ts (A.interpsBy _ _ _ ts) = _; rw [interpsBy_eq_map]; rfl

/-- A declared type means its variants at its arguments, read through the memo. -/
theorem foldBy_adt {T : TypeTable} (M : A.Memo T.toList) (i : Nat) (args : List Ty) :
    A.foldBy M (.adt i args) = A.alts ((TypeDecl.altsAt T i args).map fun a => a.tys.map (A.foldBy M)) := by
  rw [foldBy_eq, fold_adt, foldAlts, interpAlts, interpVariants_eq_map]
  congr; funext a; congr; funext t; exact (foldBy_eq M t).symm

theorem length_le_decls (T : TypeTable) : T.size ≤ (A.decls T).length := by
  rw [decls, length_declsFrom_nil]; exact T.length_le_wired

/-- A pushed declaration changes the meaning of no type that names only earlier ones. -/
theorem fold_push {T : TypeTable} (d : CheckedDecl T.size) {t : Ty}
    (ht : t.within T.size = true) : A.fold (T.push d) t = A.fold T t := by
  obtain ⟨R, e⟩ := A.decls_push T d
  simp only [fold, e]; exact interp_append R none t (Ty.within_mono (A.length_le_decls T) t ht)

theorem foldAlts_push {T : TypeTable} (d : CheckedDecl T.size) {vs : List (Alt Ty)}
    (h : ∀ v ∈ vs, ∀ f ∈ v.fields, f.ty.within T.size = true) : A.foldAlts (T.push d) vs = A.foldAlts T vs := by
  obtain ⟨R, e⟩ := A.decls_push T d
  simp only [foldAlts, interpAlts, e]
  rw [interpVariants_append R none vs fun v hv f hf => Ty.within_mono (A.length_le_decls T) _ (h v hv f hf)]

/-- Pushing a declaration changes the memo's meaning of no type within the table before it. -/
theorem foldBy_push {T : TypeTable} (d : CheckedDecl T.size) (M : A.Memo T.toList)
    (M' : A.Memo (T.push d).toList) {t : Ty} (ht : t.within T.size = true) : A.foldBy M' t = A.foldBy M t := by
  rw [foldBy_eq, foldBy_eq, fold_push d ht]

section
variable (hdsl : ∀ k ts ts' xs, A.dsl k ts xs = A.dsl k ts' xs)
include hdsl

theorem sndOnly_decls (T : TypeTable) : SndOnly (A.decls T) :=
  A.sndOnly_declsFrom hdsl (fun _ h => by simp at h) _

/-- At arguments that all mean `param`, a type means what it means alone. -/
theorem fold_inst (T : TypeTable) {args : List Ty} (h : ∀ a ∈ args, A.fold T a = A.param) (t : Ty) :
    A.fold T (t.inst args) = A.fold T t := by
  simp only [fold]
  rw [← interp_inst]
  refine interp_env hdsl (A.sndOnly_decls hdsl T) (fun k => ?_) t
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

theorem comparable_eq_fold (t : Ty) : comparable T t = comparableAlg.fold T t := TyAlg.foldBy_eq _ t
theorem isStructureFree_eq_fold (t : Ty) : isStructureFree T t = structureFreeAlg.fold T t := TyAlg.foldBy_eq _ t
theorem holdsFn_eq_fold (t : Ty) : holdsFn T t = holdsFnAlg.fold T t := TyAlg.foldBy_eq _ t

theorem isStructureFreess_eq_foldAlts (vs : List (Alt Ty)) :
    isStructureFreess T vs = structureFreeAlg.foldAlts T vs := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    show (isStructureFree T (.tuple a.tys) && isStructureFreess T vs) = (structureFreeAlg.fold T (.tuple a.tys) && _)
    rw [ih, isStructureFree_eq_fold]; rfl

/-- A pushed declaration changes no variant list's structure-freedom whose fields name only earlier declarations. -/
theorem isStructureFreess_push (d : CheckedDecl T.size) {vs : List (Alt Ty)}
    (h : ∀ v ∈ vs, ∀ f ∈ v.fields, f.ty.within T.size = true) :
    isStructureFreess (T.push d) vs = isStructureFreess T vs := by
  rw [isStructureFreess_eq_foldAlts, isStructureFreess_eq_foldAlts, structureFreeAlg.foldAlts_push d h]
section
variable {t k v r : Ty} {ts ps : List Ty} {i : Nat} {u : TimeUnit} {d : Dsl}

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
@[simp] theorem comparable_adt : comparable T (.adt i ts) = comparableAlg.foldAlts T (TypeDecl.altsAt T i ts) := by
  rw [comparable_eq_fold]; exact TyAlg.fold_adt T i ts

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
@[simp] theorem holdsFn_adt : holdsFn T (.adt i ts) = holdsFnAlg.foldAlts T (TypeDecl.altsAt T i ts) := by
  rw [holdsFn_eq_fold]; exact TyAlg.fold_adt T i ts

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

/-- A Bool fold whose declared types hold when every variant's fields do. -/
theorem _root_.Tazuna.Ir.TyAlg.foldAlts_all {A : TyAlg Bool} (hA : ∀ vs, A.alts vs = vs.all (·.all _root_.id))
    (vs : List (Alt Ty)) : A.foldAlts T vs = true ↔ ∀ a ∈ vs, ∀ t ∈ a.tys, A.fold T t = true := by
  simp only [TyAlg.foldAlts, TyAlg.interpAlts, hA]
  induction vs with
  | nil => simp [TyAlg.interpVariants]
  | cons v vs ih =>
    simp only [TyAlg.interpVariants, List.all_cons, Bool.and_eq_true, ih]
    simp [TyAlg.interps_eq_map]

theorem comparable_adt_iff {i : Nat} {ts : List Ty} :
    comparable T (.adt i ts) = true ↔ ∀ a ∈ TypeDecl.altsAt T i ts, ∀ t ∈ a.tys, comparable T t = true := by
  rw [comparable_adt]; simp only [comparable_eq_fold]; exact TyAlg.foldAlts_all (fun _ => rfl) _

theorem isStructureFree_adt_iff {i : Nat} {ts : List Ty} :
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
