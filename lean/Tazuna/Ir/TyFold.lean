import Tazuna.Ir.TyAlg
import Std.Data.HashMap

namespace Tazuna.Ir

universe u


/-- The prelude as an array: a prelude type's declaration read by index. -/
def TypeDecl.preludeArr : Array TypeDecl := prelude.toArray

/-- Whether each prelude declaration names no parameter, computed once as a table's are (`TypeTable.noParams`). -/
def TypeDecl.preludeNoParams : Array Bool := (prelude.map TypeDecl.noParam).toArray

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

/-- The declaration table, checked once, as CompCert's global environment carries its invariants as fields and Lean's
kernel checks a declaration when it is added: the prelude's declarations come first (`preludeFirst`), each declaration
names only the ones before it (`ordered`), and what the engine reads of each declaration is stored with its defining
equation: whether it names a parameter, whether its variants' atoms are distinct, its index by name (a symbol table),
and its meaning in each Bool fold the engine evaluates (`TyAlg.Memo`). Reading a declared type or a fact of it is then
one read: no guard and no walk (`TypeDecl.altsAt`). -/
structure TypeTable where
  decls : Array TypeDecl
  ordered : TypeDecl.Ordered decls.toList
  /-- The prelude's declarations come first, where the meaning wires them in (`TypeDecl.wired`). -/
  preludeFirst : prelude <+: decls.toList
  noParams : Array Bool
  noParams_eq : noParams = decls.map TypeDecl.noParam
  atomsDistinct : Array Bool
  atomsDistinct_eq : atomsDistinct = decls.map TypeDecl.atomsDistinct
  names : Std.HashMap String Nat
  names_eq : ∀ n, names[n]? = TypeDecl.indexOf decls.toList n
  structureFree : Ty.structureFreeAlg.Memo decls.toList
  comparable : Ty.comparableAlg.Memo decls.toList
  holdsFn : Ty.holdsFnAlg.Memo decls.toList

namespace TypeTable

abbrev toList (T : TypeTable) : List TypeDecl := T.decls.toList
abbrev size (T : TypeTable) : Nat := T.decls.size

theorem length_toList (T : TypeTable) : T.toList.length = T.size := Array.length_toList

theorem mem_toList {T : TypeTable} {i : Nat} {d : TypeDecl} (h : T.decls[i]? = some d) : d ∈ T.toList :=
  Array.mem_toList_iff.2 (Array.mem_of_getElem? h)

theorem preludeIn (T : TypeTable) : PreludeIn T.size := T.length_toList ▸ T.preludeFirst.length_le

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

/-- The table of the declarations `l`, which start with the prelude's and each name only the ones before it. -/
def ofList (l : List TypeDecl) (h : TypeDecl.Ordered l) (hp : prelude <+: l) : TypeTable :=
  ⟨l.toArray, h, hp, (l.map TypeDecl.noParam).toArray, by simp, (l.map TypeDecl.atomsDistinct).toArray, by simp,
    TypeDecl.nameIndex l, TypeDecl.nameIndex_eq l, TyAlg.Memo.of _ l, TyAlg.Memo.of _ l, TyAlg.Memo.of _ l⟩

@[simp] theorem toList_ofList (l : List TypeDecl) (h : TypeDecl.Ordered l) (hp : prelude <+: l) :
    (ofList l h hp).toList = l := rfl

/-- The table of the prelude's declarations alone. -/
def ofPrelude : TypeTable := ofList prelude (TypeDecl.ordered_of_allBelow (by decide)) (List.prefix_refl _)

/-- The table with `d` declared after its declarations; a `d` that names itself or a later declaration is pushed
without variants, as the meaning reads it (`TypeDecl.clip`), so the push is checked once and not at every read. -/
def push (T : TypeTable) (d : TypeDecl) : TypeTable :=
  ⟨T.decls.push (TypeDecl.clip T.size d),
    by rw [Array.toList_push, ← length_toList]; exact TypeDecl.ordered_append_clip T.ordered d,
    by rw [Array.toList_push]; exact T.preludeFirst.trans (List.prefix_append _ _),
    T.noParams.push (TypeDecl.clip T.size d).noParam, by rw [T.noParams_eq, Array.map_push],
    T.atomsDistinct.push (TypeDecl.clip T.size d).atomsDistinct, by rw [T.atomsDistinct_eq, Array.map_push],
    T.names.insertIfNew (TypeDecl.clip T.size d).name T.size, by
      intro n; rw [Array.toList_push, ← TypeDecl.names_push T.names_eq _ n, length_toList],
    Array.toList_push ▸ T.structureFree.push (TypeDecl.clip T.size d),
    Array.toList_push ▸ T.comparable.push (TypeDecl.clip T.size d),
    Array.toList_push ▸ T.holdsFn.push (TypeDecl.clip T.size d)⟩

theorem toList_push (T : TypeTable) (d : TypeDecl) : (T.push d).toList = T.toList ++ [TypeDecl.clip T.size d] :=
  Array.toList_push

/-- Whether the `i`-th declaration's variants have distinct atoms; an index out of the table has none. -/
def atomsDistinctAt (T : TypeTable) (i : Nat) : Bool :=
  if h : i < T.size then T.atomsDistinct[i]'(by rw [T.atomsDistinct_eq, Array.size_map]; exact h) else true

end TypeTable

/-- The variants of the `i`-th declared type at the arguments `args`: a prelude type's from the prelude, wired in at
its index (`TypeDecl.wired`), any other's from the table. In a checked table that is what the meaning reads
(`altsAt_eq_altsIn`). -/
def TypeDecl.altsAt (T : TypeTable) (i : Nat) (args : List Ty) : List (Alt Ty) :=
  if h : i < TypeDecl.preludeArr.size then
    if TypeDecl.preludeNoParams[i]'(by simpa [TypeDecl.preludeNoParams, TypeDecl.preludeArr] using h) then
      TypeDecl.preludeArr[i].variants
    else TypeDecl.preludeArr[i].alts args
  else if hi : i < T.decls.size then
    if T.noParams[i]'(by rw [T.noParams_eq, Array.size_map]; exact hi) then T.decls[i].variants
    else T.decls[i].alts args
  else []

theorem TypeDecl.preludeArr_size : TypeDecl.preludeArr.size = prelude.length := rfl

theorem TypeDecl.altsAt_eq_altsIn (T : TypeTable) (i : Nat) (args : List Ty) :
    TypeDecl.altsAt T i args = TypeDecl.altsIn (TypeDecl.wired T.toList) i args := by
  unfold TypeDecl.altsAt
  split
  · rename_i h
    have hb : ∀ (j : Nat) (h : j < prelude.length), (prelude[j]'h).namesBelow j = true := by decide
    have hn : TypeDecl.preludeNoParams[i]'(by simpa [TypeDecl.preludeNoParams, TypeDecl.preludeArr] using h) =
        TypeDecl.preludeArr[i].noParam := by
      simp [TypeDecl.preludeNoParams, TypeDecl.preludeArr]
    rw [preludeArr_size] at h
    simp only [altsIn, wired_lt h, List.getElem?_eq_getElem h, altsOf_some, hb i h, ↓reduceIte, hn]
    split
    · rename_i e
      exact (instss_noParam args (by simpa [TypeDecl.noParam] using e)).symm
    · rfl
  · rename_i h
    rw [preludeArr_size, Nat.not_lt] at h
    rw [altsIn, wired_getElem?_ge h]
    split
    · rename_i hi
      have hd : T.toList[i]? = some T.decls[i] := by simp [hi]
      have hn : T.noParams[i]'(by rw [T.noParams_eq, Array.size_map]; exact hi) = T.decls[i].noParam := by
        simp only [T.noParams_eq, Array.getElem_map]
      simp only [hd, altsOf_some, namesBelow_iff.2 (T.ordered i _ hd), ↓reduceIte, hn]
      split
      · rename_i e
        exact (instss_noParam args (by simpa [TypeDecl.noParam] using e)).symm
      · rfl
    · rename_i hi
      rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)]; rfl

/-- A declared type's variants are its declaration's at its arguments. -/
theorem TypeDecl.altsAt_of_mem (T : TypeTable) {i : Nat} {d : TypeDecl}
    (hd : T.decls[i]? = some d) (args : List Ty) : TypeDecl.altsAt T i args = d.alts args := by
  rw [← Array.getElem?_toList] at hd
  simp [altsAt_eq_altsIn, altsIn, wired_of_prefix T.preludeFirst, hd, namesBelow_iff.2 (T.ordered i d hd)]

/-- The variants of a declared type have distinct atoms where its declaration's flag says so: the flag is stored once
per declaration, and instantiating renames no variant. -/
theorem TypeTable.atoms_nodup (T : TypeTable) {i : Nat} (h : T.atomsDistinctAt i = true) (args : List Ty) :
    ((TypeDecl.altsAt T i args).map (atomName ·.name)).Nodup := by
  unfold atomsDistinctAt at h
  split at h
  · rename_i hi
    have hd : T.decls[i]? = some T.decls[i] := by simp [hi]
    have hf : T.atomsDistinct[i]'(by rw [T.atomsDistinct_eq, Array.size_map]; exact hi) = T.decls[i].atomsDistinct := by
      simp only [T.atomsDistinct_eq, Array.getElem_map]
    rw [hf, TypeDecl.atomsDistinct, decide_eq_true_eq] at h
    rw [TypeDecl.altsAt_of_mem T hd, TypeDecl.alts]
    have := congrArg (List.map atomName) (Ty.instss_names args T.decls[i].variants)
    simp only [List.map_map, Function.comp_def] at this
    rw [this]; exact h
  · rename_i hi
    rw [TypeDecl.altsAt_eq_altsIn, TypeDecl.altsIn, TypeDecl.wired_of_prefix T.preludeFirst,
      List.getElem?_eq_none (by rw [length_toList]; omega)]
    exact List.nodup_nil

theorem TypeTable.length_le_wired (T : TypeTable) : T.size ≤ (TypeDecl.wired T.toList).length :=
  T.length_toList ▸ TypeDecl.length_le_wired

/-- A pushed declaration changes no earlier declaration's variants. -/
theorem TypeDecl.altsAt_push {T : TypeTable} (d : TypeDecl) {i : Nat} (hi : i < T.size) (args : List Ty) :
    TypeDecl.altsAt (T.push d) i args = TypeDecl.altsAt T i args := by
  obtain ⟨R, e⟩ := wired_push T.toList (clip T.size d)
  simp only [altsAt_eq_altsIn, TypeTable.toList_push, e]
  exact altsIn_append R (Nat.lt_of_lt_of_le hi T.length_le_wired) args

/-- Restriction: a declared type's variants before a push are those after it, or none (the pushed index and the
indices past it name no declaration before it). -/
theorem TypeDecl.altsAt_pull {T : TypeTable} (d : TypeDecl) (i : Nat) (args : List Ty) :
    TypeDecl.altsAt T i args = TypeDecl.altsAt (T.push d) i args ∨ TypeDecl.altsAt T i args = [] := by
  obtain ⟨R, e⟩ := wired_push T.toList (clip T.size d)
  simp only [altsAt_eq_altsIn, TypeTable.toList_push, e]
  by_cases hi : i < (wired T.toList).length
  · exact .inl (altsIn_append R hi args).symm
  · exact .inr (by simp [altsIn, List.getElem?_eq_none (Nat.le_of_not_lt hi)])

theorem TypeDecl.mem_altsAt_pull {T : TypeTable} (d : TypeDecl) {i : Nat} {args : List Ty} {a : Alt Ty}
    (h : a ∈ TypeDecl.altsAt T i args) : a ∈ TypeDecl.altsAt (T.push d) i args := by
  rcases altsAt_pull d i args with e | e
  · exact e ▸ h
  · rw [e] at h; cases h

/-- The pushed declaration's variants, read against the table before it. -/
theorem TypeDecl.altsAt_push_last {T : TypeTable} (d : TypeDecl) (args : List Ty) :
    TypeDecl.altsAt (T.push d) T.size args = if d.namesBelow T.size then d.alts args else [] := by
  rw [altsAt_eq_altsIn, TypeTable.toList_push, wired_of_prefix (T.preludeFirst.trans (List.prefix_append _ _)), altsIn,
    List.getElem?_append_right (by simp), show T.size - T.toList.length = 0 by simp, List.getElem?_cons_zero,
    altsOf_clip, altsOf_some]

/-- A prelude type's variants are the prelude's, whatever the table. -/
theorem TypeDecl.altsAt_prelude (T : TypeTable) {i : Nat} (hi : i < prelude.length) (args : List Ty) :
    TypeDecl.altsAt T i args = (prelude[i]'hi).alts args := by
  have hb : ∀ (j : Nat) (h : j < prelude.length), (prelude[j]'h).namesBelow j = true := by decide
  simp [altsAt_eq_altsIn, altsIn, wired_lt hi, List.getElem?_eq_getElem hi, hb i hi]

/-! Each prelude type's variants at its arguments, whatever the table: the meaning wires the prelude in. -/

section
variable (T : TypeTable) (a e d c i k : Ty)

@[simp] theorem TypeDecl.altsAt_nil : TypeDecl.altsAt T 0 [] = [⟨"Nil", []⟩] := by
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
  simp only [fold, foldAlts, interp, TypeDecl.altsAt_eq_altsIn, TypeDecl.altsIn, decls]
  cases hd : (TypeDecl.wired T.toList)[i]? with
  | none =>
    have : (A.declsFrom [] (TypeDecl.wired T.toList))[i]? = none :=
      List.getElem?_eq_none (by rw [length_declsFrom_nil]; exact List.getElem?_eq_none_iff.1 hd)
    simp [this, interpAlts, interpVariants]
  | some d =>
    obtain ⟨P, R, e, hP⟩ := A.declsFrom_getElem? hd
    have hi : (A.declsFrom [] (TypeDecl.wired T.toList))[i]? = some (A.entry P d) := by rw [e, ← hP]; simp
    simp only [hi, Option.getD_some, entry, hP, TypeDecl.altsOf_some]
    split
    · rename_i hn
      have hw := TypeDecl.namesBelow_iff.1 hn
      simp only [interpAlts]
      rw [← interpVariants_append (S := P) (A.entry P d :: R) _ _ (hP ▸ hw), ← e, interpVariants_inst]
      rfl
    · simp [interpAlts, interpVariants]

theorem decls_push (T : TypeTable) (d : TypeDecl) : ∃ R, A.decls (T.push d) = A.decls T ++ R := by
  obtain ⟨R, e⟩ := TypeDecl.wired_push T.toList (TypeDecl.clip T.size d)
  simp only [decls, TypeTable.toList_push, e, declsFrom_append]; exact declsFrom_prefix _ _
/-- The memos `P` of the prelude and `M` of a table agree on the prelude's entries. -/
theorem Memo.prelude_agree {T : TypeTable} (P : A.Memo []) (M : A.Memo T.toList) :
    ∀ i, i < prelude.length → M.decls[i]? = P.decls[i]? :=
  fun i hi => (M.prelude_prefix i hi).trans (P.prelude_prefix i hi).symm

/-- The meaning of `t` read from the prelude's memo `P` and the table's memo `M`: `fold` (`foldBy_eq`). -/
def foldBy {T : TypeTable} (P : A.Memo []) (M : A.Memo T.toList) (t : Ty) : α := A.interpBy P M.decls M.consts none t

theorem foldBy_eq {T : TypeTable} (P : A.Memo []) (M : A.Memo T.toList) (t : Ty) : A.foldBy P M t = A.fold T t := by
  rw [foldBy, interpBy_eq M.consts_ok (P.prelude_agree M), M.decls_eq]; rfl


theorem length_le_decls (T : TypeTable) : T.size ≤ (A.decls T).length := by
  rw [decls, length_declsFrom_nil]; exact T.length_le_wired

/-- A pushed declaration changes the meaning of no type that names only earlier ones. -/
theorem fold_push {T : TypeTable} (d : TypeDecl) {t : Ty} (ht : t.within T.size = true) :
    A.fold (T.push d) t = A.fold T t := by
  obtain ⟨R, e⟩ := A.decls_push T d
  simp only [fold, e]; exact interp_append R none t (Ty.within_mono (A.length_le_decls T) t ht)

theorem foldAlts_push {T : TypeTable} (d : TypeDecl) {vs : List (Alt Ty)}
    (h : ∀ v ∈ vs, ∀ f ∈ v.fields, f.ty.within T.size = true) : A.foldAlts (T.push d) vs = A.foldAlts T vs := by
  obtain ⟨R, e⟩ := A.decls_push T d
  simp only [foldAlts, interpAlts, e]
  rw [interpVariants_append R none vs fun v hv f hf => Ty.within_mono (A.length_le_decls T) _ (h v hv f hf)]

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

/-! Each Bool fold reads a prelude type from the prelude's memo (`structureFreePrelude` and the others), a closed
value built once per run, and a declared type from the table's memo (`TypeTable.structureFree` and the others); it
equals the fold (`isStructureFree_eq_fold` and the others). -/
def comparablePrelude : comparableAlg.Memo [] := .of _ []
def structureFreePrelude : structureFreeAlg.Memo [] := .of _ []
def holdsFnPrelude : holdsFnAlg.Memo [] := .of _ []

def comparable (t : Ty) : Bool := comparableAlg.foldBy comparablePrelude T.comparable t
def comparables (ts : List Ty) : Bool :=
  (comparableAlg.interpsBy comparablePrelude T.comparable.decls T.comparable.consts none ts).all _root_.id
def isStructureFree (t : Ty) : Bool := structureFreeAlg.foldBy structureFreePrelude T.structureFree t
def isStructureFrees (ts : List Ty) : Bool :=
  (structureFreeAlg.interpsBy structureFreePrelude T.structureFree.decls T.structureFree.consts none ts).all _root_.id
def isStructureFreeFields (fs : List (Field Ty)) : Bool := isStructureFrees T (fs.map Field.ty)
def isStructureFreess (vs : List (Alt Ty)) : Bool := vs.all fun a => isStructureFrees T a.tys
def holdsFn (t : Ty) : Bool := holdsFnAlg.foldBy holdsFnPrelude T.holdsFn t
def holdsFns (ts : List Ty) : Bool := (holdsFnAlg.interpsBy holdsFnPrelude T.holdsFn.decls T.holdsFn.consts none ts).any _root_.id
def size (t : Ty) : Nat := sizeAlg.fold T t
def sizes (ts : List Ty) : Nat := (sizeAlg.folds T ts).sum

end Ty

namespace Ty

variable {T}

theorem comparable_eq_fold (t : Ty) : comparable T t = comparableAlg.fold T t := TyAlg.foldBy_eq _ _ t
theorem isStructureFree_eq_fold (t : Ty) : isStructureFree T t = structureFreeAlg.fold T t := TyAlg.foldBy_eq _ _ t
theorem holdsFn_eq_fold (t : Ty) : holdsFn T t = holdsFnAlg.fold T t := TyAlg.foldBy_eq _ _ t
theorem isStructureFrees_eq_folds (ts : List Ty) :
    isStructureFrees T ts = (structureFreeAlg.folds T ts).all _root_.id := by
  rw [isStructureFrees, TyAlg.interpsBy_eq T.structureFree.consts_ok (structureFreePrelude.prelude_agree T.structureFree), T.structureFree.decls_eq]; rfl
theorem isStructureFreess_eq_foldAlts (vs : List (Alt Ty)) :
    isStructureFreess T vs = structureFreeAlg.foldAlts T vs := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    simp only [isStructureFreess, List.all_cons] at ih ⊢
    rw [ih, isStructureFrees_eq_folds]; rfl
/-- A pushed declaration changes no variant list's structure-freedom whose fields name only earlier declarations. -/
theorem isStructureFreess_push (d : TypeDecl) {vs : List (Alt Ty)}
    (h : ∀ v ∈ vs, ∀ f ∈ v.fields, f.ty.within T.size = true) : isStructureFreess (T.push d) vs = isStructureFreess T vs := by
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

/-! Each part of a type is smaller than the type: the steps of recursion through types and declared types' values. -/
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

theorem isStructureFreeFields_iff (fs : List (Field Ty)) :
    isStructureFreeFields T fs = isStructureFrees T (fs.map Field.ty) := rfl

theorem isStructureFrees_iff {ts : List Ty} : isStructureFrees T ts = true ↔ ∀ t ∈ ts, isStructureFree T t = true := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]

theorem comparables_iff {ts : List Ty} : comparables T ts = true ↔ ∀ t ∈ ts, comparable T t = true := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]

/-- A Bool fold whose declared types hold when every variant's fields do. -/
theorem _root_.Tazuna.Ir.TyAlg.foldAlts_all {A : TyAlg Bool} (hA : ∀ vs, A.alts vs = vs.all (·.all _root_.id))
    (vs : List (Alt Ty)) : A.foldAlts T vs = true ↔ ∀ a ∈ vs, ∀ t ∈ a.tys, A.fold T t = true := by
  simp only [TyAlg.foldAlts, TyAlg.interpAlts, hA]
  induction vs with
  | nil => simp [TyAlg.interpVariants]
  | cons v vs ih => simp [TyAlg.interpVariants, ih, TyAlg.interps_eq_map]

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
