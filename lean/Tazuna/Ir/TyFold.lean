import Tazuna.Ir.TypeTable

namespace Tazuna.Ir

universe u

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
    ∀ n : TypeName, n.within T.has = true → A.meanings (T.push d) n = A.meanings T n :=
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

theorem comparable_adt_iff {n : TypeName} {ts : List Ty} :
    comparable T (.adt n ts) = true ↔ ∀ a ∈ TypeDecl.altsAt T n ts, ∀ t ∈ a.tys, comparable T t = true := by
  simp

theorem isStructureFree_adt_iff {n : TypeName} {ts : List Ty} :
    isStructureFree T (.adt n ts) = true ↔ ∀ a ∈ TypeDecl.altsAt T n ts, ∀ t ∈ a.tys, isStructureFree T t = true := by
  rw [isStructureFree_adt]
  simp only [isStructureFreess, List.all_eq_true, isStructureFrees_iff]

/-- Instantiating at structure-free arguments keeps a type's structure-freedom. -/
theorem isStructureFree_inst {args : List Ty} (h : ∀ a ∈ args, isStructureFree T a = true) (t : Ty) :
    isStructureFree T (t.inst args) = isStructureFree T t := by
  simp only [isStructureFree_eq_fold] at h ⊢
  exact structureFreeAlg.fold_inst (fun _ _ _ _ => rfl) T h t

end Ty

end Tazuna.Ir
