import Tazuna.Ir.TyWithin

/-! A type's meaning in an algebra: one recursion on the type, where a declared type reads its declaration's meaning
from a table the declarations build in order, each read against the declarations before it and with its parameters
standing for the arguments' meanings. The values a type denotes and whether a type is comparable, holds functions or
holds structure values are each such a fold; `fold_adt` reads a declared type as its variants at its arguments for
every one of them. -/

namespace Tazuna.Ir

universe u

/-- What each type former means in `α`. -/
structure TyAlg (α : Type u) where
  int : α
  str : α
  bool : α
  list : α → α
  tuple : List α → α
  fn : List α → α → α
  /-- A parameter that no argument binds. -/
  param : α
  bag : α → α
  table : α → α → α
  point : TimeUnit → α
  span : α
  id : α
  /-- A structure type, by its arguments and their meanings. -/
  dsl : Dsl → List Ty → List α → α
  /-- A declared type, by its variants' fields' meanings. -/
  alts : List (List α) → α

namespace TyAlg

variable {α : Type u} (A : TyAlg α)

/-- What a declaration's parameters stand for: the arguments, each with its meaning. A type outside every declaration
reads its parameters as unbound (`none`). -/
abbrev Env (α : Type u) := Option (List (Ty × α))

/-- A type in a declaration as it stands at the arguments. -/
def Env.ty : Env α → Ty → Ty
  | none, t => t
  | some e, t => Ty.inst (e.map Prod.fst) t

def Env.tys : Env α → List Ty → List Ty
  | none, ts => ts
  | some e, ts => Ty.insts (e.map Prod.fst) ts

/-- The declarations' meanings, each a function of its arguments. -/
abbrev Decls (α : Type u) := List (List (Ty × α) → α)

-- A declared type out of the table has no variants, and a parameter no argument binds means `param`: the meaning of
-- an index or a parameter that nothing gives.
set_option linter.tazuna.silentDefault false in
mutual
def interp (S : Decls α) (env : Env α) : Ty → α
  | .int => A.int
  | .str => A.str
  | .bool => A.bool
  | .list t => A.list (interp S env t)
  | .tuple ts => A.tuple (interps S env ts)
  | .fn ps r => A.fn (interps S env ps) (interp S env r)
  | .adt i ts => (S[i]?.getD fun _ => A.alts []) (interpArgs S env ts)
  | .param k => match env with
    | none => A.param
    | some e => (e[k]?.map Prod.snd).getD A.param
  | .bag t => A.bag (interp S env t)
  | .table k v => A.table (interp S env k) (interp S env v)
  | .point u => A.point u
  | .span => A.span
  | .id => A.id
  | .dsl k ts => A.dsl k (Env.tys env ts) (interps S env ts)
def interps (S : Decls α) (env : Env α) : List Ty → List α
  | [] => []
  | t :: ts => interp S env t :: interps S env ts
def interpArgs (S : Decls α) (env : Env α) : List Ty → List (Ty × α)
  | [] => []
  | t :: ts => (Env.ty env t, interp S env t) :: interpArgs S env ts
end

def interpVariants (S : Decls α) (env : Env α) : List (Alt Ty) → List (List α)
  | [] => []
  | v :: vs => A.interps S env v.tys :: interpVariants S env vs

abbrev interpAlts (S : Decls α) (env : Env α) (vs : List (Alt Ty)) : α := A.alts (A.interpVariants S env vs)

/-- A declaration's meaning against the declarations before it: one that names a later declaration has no variants,
as `TypeDecl.altsAt` reads it. -/
def entry (S : Decls α) (d : TypeDecl) : List (Ty × α) → α :=
  fun env => if d.namesBelow S.length then A.interpAlts S (some env) d.variants else A.alts []

/-- The meanings of `ds` after the declarations `S`, each against those before it. Built front first, so a
declaration's meaning unfolds without the declarations after it: the prelude's meanings compute whatever the table. -/
def declsAfter (S : Decls α) : List TypeDecl → Decls α
  | [] => []
  | d :: ds => A.entry S d :: declsAfter (S ++ [A.entry S d]) ds

def declsFrom (S : Decls α) (ds : List TypeDecl) : Decls α := S ++ A.declsAfter S ds

@[simp] theorem declsFrom_nil (S : Decls α) : A.declsFrom S [] = S := by simp [declsFrom, declsAfter]

theorem declsFrom_cons (S : Decls α) (d : TypeDecl) (ds : List TypeDecl) :
    A.declsFrom S (d :: ds) = A.declsFrom (S ++ [A.entry S d]) ds := by simp [declsFrom, declsAfter]

/-- The table's meanings, built in table order, the prelude's wired in (`TypeDecl.wired`). -/
def decls (T : TypeTable) : Decls α := A.declsFrom [] (TypeDecl.wired T.toList)

/-- The meaning of `t` with the table `T`. -/
abbrev fold (T : TypeTable) (t : Ty) : α := A.interp (A.decls T) none t
abbrev folds (T : TypeTable) (ts : List Ty) : List α := A.interps (A.decls T) none ts
abbrev foldAlts (T : TypeTable) (vs : List (Alt Ty)) : α := A.interpAlts (A.decls T) none vs

variable {A}

theorem interps_eq_map {S : Decls α} {env : Env α} : (ts : List Ty) → A.interps S env ts = ts.map (A.interp S env)
  | [] => rfl
  | t :: ts => by simp [interps, interps_eq_map ts]

theorem interpArgs_eq_map {S : Decls α} {env : Env α} : (ts : List Ty) →
    A.interpArgs S env ts = ts.map fun t => (Env.ty env t, A.interp S env t)
  | [] => rfl
  | t :: ts => by simp [interpArgs, interpArgs_eq_map ts]

theorem interpArgs_fst {S : Decls α} (args : List Ty) : (A.interpArgs S none args).map Prod.fst = args := by
  simp [interpArgs_eq_map, Env.ty, Function.comp_def]

theorem insts_eq_map {args : List Ty} : (ts : List Ty) → Ty.insts args ts = ts.map (Ty.inst args)
  | [] => rfl
  | t :: ts => by simp [Ty.insts, insts_eq_map ts]

mutual
/-- A declaration's field read at the arguments' meanings means what the field instantiated at the arguments means. -/
theorem interp_inst (S : Decls α) (args : List Ty) : (f : Ty) →
    A.interp S (some (A.interpArgs S none args)) f = A.interp S none (Ty.inst args f)
  | .int | .str | .bool | .span | .id | .point _ => rfl
  | .param k => by
    simp only [interp, Ty.inst, interpArgs_eq_map, List.getElem?_map]
    cases args[k]? <;> rfl
  | .list t => by simp only [interp, Ty.inst, interp_inst S args t]
  | .bag t => by simp only [interp, Ty.inst, interp_inst S args t]
  | .table k v => by simp only [interp, Ty.inst, interp_inst S args k, interp_inst S args v]
  | .tuple ts => by simp only [interp, Ty.inst, interps_inst S args ts]
  | .fn ps r => by simp only [interp, Ty.inst, interps_inst S args ps, interp_inst S args r]
  | .adt i ts => by simp only [interp, Ty.inst, interpArgs_inst S args ts]
  | .dsl k ts => by simp only [interp, Ty.inst, Env.tys, interpArgs_fst, interps_inst S args ts]
theorem interps_inst (S : Decls α) (args : List Ty) : (ts : List Ty) →
    A.interps S (some (A.interpArgs S none args)) ts = A.interps S none (Ty.insts args ts)
  | [] => rfl
  | t :: ts => by simp only [interps, Ty.insts, interp_inst S args t, interps_inst S args ts]
theorem interpArgs_inst (S : Decls α) (args : List Ty) : (ts : List Ty) →
    A.interpArgs S (some (A.interpArgs S none args)) ts = A.interpArgs S none (Ty.insts args ts)
  | [] => rfl
  | t :: ts => by
    simp only [interpArgs, Ty.insts, Env.ty, interpArgs_fst, interp_inst S args t, interpArgs_inst S args ts]
end

theorem interpVariants_inst (S : Decls α) (args : List Ty) : (vs : List (Alt Ty)) →
    A.interpVariants S (some (A.interpArgs S none args)) vs = A.interpVariants S none (Ty.instss args vs)
  | [] => rfl
  | ⟨n, fs⟩ :: vs => by
    have hf : ∀ fs : List (Field Ty), (Ty.instFields args fs).map Field.ty = Ty.insts args (fs.map Field.ty) := by
      intro fs; induction fs with
      | nil => rfl
      | cons f fs ih => obtain ⟨_, _⟩ := f; simp [Ty.instFields, Ty.insts, ih]
    simp only [interpVariants, Ty.instss, Alt.tys, hf, interps_inst S args, interpVariants_inst S args vs]

mutual
/-- The meaning of a type that names only the first declarations reads only theirs. -/
theorem interp_append {S : Decls α} (S' : Decls α) (env : Env α) : (t : Ty) → t.within S.length = true →
    A.interp (S ++ S') env t = A.interp S env t
  | .int, _ | .str, _ | .bool, _ | .span, _ | .id, _ | .point _, _ | .param _, _ => rfl
  | .list t, h | .bag t, h => by simp only [interp, Ty.within] at h ⊢; rw [interp_append S' env t h]
  | .table k v, h => by
    simp only [interp, Ty.within, Bool.and_eq_true] at h ⊢; rw [interp_append S' env k h.1, interp_append S' env v h.2]
  | .tuple ts, h => by simp only [interp, Ty.within] at h ⊢; rw [interps_append S' env ts h]
  | .dsl _ ts, h => by simp only [interp, Ty.within] at h ⊢; rw [interps_append S' env ts h]
  | .fn ps r, h => by
    simp only [interp, Ty.within, Bool.and_eq_true] at h ⊢
    rw [interps_append S' env ps h.1, interp_append S' env r h.2]
  | .adt i ts, h => by
    simp only [interp, Ty.within, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rw [interpArgs_append S' env ts h.2, List.getElem?_append_left h.1]
theorem interps_append {S : Decls α} (S' : Decls α) (env : Env α) : (ts : List Ty) → Ty.withins S.length ts = true →
    A.interps (S ++ S') env ts = A.interps S env ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [interps, Ty.withins, Bool.and_eq_true] at h ⊢; rw [interp_append S' env t h.1, interps_append S' env ts h.2]
theorem interpArgs_append {S : Decls α} (S' : Decls α) (env : Env α) : (ts : List Ty) → Ty.withins S.length ts = true →
    A.interpArgs (S ++ S') env ts = A.interpArgs S env ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [interpArgs, Ty.withins, Bool.and_eq_true] at h ⊢
    rw [interp_append S' env t h.1, interpArgs_append S' env ts h.2]
end

theorem interpVariants_append {S : Decls α} (S' : Decls α) (env : Env α) : (vs : List (Alt Ty)) →
    (∀ v ∈ vs, ∀ f ∈ v.fields, f.ty.within S.length = true) →
    A.interpVariants (S ++ S') env vs = A.interpVariants S env vs
  | [], _ => rfl
  | v :: vs, h => by
    simp only [interpVariants]
    rw [interps_append S' env _ (Ty.withins_iff.2 fun t ht => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ht; exact h v List.mem_cons_self f hf),
      interpVariants_append S' env vs fun w hw => h w (List.mem_cons_of_mem _ hw)]

theorem declsFrom_append (S : Decls α) : (ds ds' : List TypeDecl) →
    A.declsFrom S (ds ++ ds') = A.declsFrom (A.declsFrom S ds) ds'
  | [], _ => by simp
  | d :: ds, ds' => by rw [List.cons_append, declsFrom_cons, declsFrom_cons, declsFrom_append (S ++ [A.entry S d]) ds ds']

theorem declsFrom_prefix (S : Decls α) (ds : List TypeDecl) : ∃ R, A.declsFrom S ds = S ++ R := ⟨_, rfl⟩

theorem length_declsFrom (S : Decls α) : (ds : List TypeDecl) → (A.declsFrom S ds).length = S.length + ds.length
  | [] => by simp
  | d :: ds => by simp [declsFrom_cons, length_declsFrom _ ds]; omega

theorem length_declsFrom_nil (T : List TypeDecl) : (A.declsFrom [] T).length = T.length := by simp [length_declsFrom]

/-- The `i`-th declaration's meaning is its entry against the declarations before it. -/
theorem declsFrom_getElem? {T : List TypeDecl} {i : Nat} {d : TypeDecl} (hd : T[i]? = some d) :
    ∃ P R, A.declsFrom [] T = P ++ A.entry P d :: R ∧ P.length = i := by
  have hi : i < T.length := (List.getElem?_eq_some_iff.1 hd).1
  have hT : T = T.take i ++ d :: T.drop (i + 1) := by
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hd
    rw [← hd, List.getElem_cons_drop]; exact (List.take_append_drop i T).symm
  obtain ⟨R, e⟩ := declsFrom_prefix (A.declsFrom [] (T.take i) ++ [A.entry (A.declsFrom [] (T.take i)) d])
    (T.drop (i + 1))
  refine ⟨A.declsFrom [] (T.take i), R, ?_, by simp [length_declsFrom_nil]; omega⟩
  have e' : A.declsFrom [] T =
      A.declsFrom (A.declsFrom [] (T.take i) ++ [A.entry (A.declsFrom [] (T.take i)) d]) (T.drop (i + 1)) :=
    (congrArg (A.declsFrom []) hT).trans (by rw [declsFrom_append, declsFrom_cons])
  rw [e', e]; simp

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

section
variable {S : Decls α}

theorem env_ty_noParam {env : Env α} {t : Ty} (h : t.noParam = true) : Env.ty env t = t := by
  cases env <;> simp only [Env.ty]; exact Ty.inst_noParam _ t h

theorem env_tys_noParam {env : Env α} {ts : List Ty} (h : Ty.noParams ts = true) : Env.tys env ts = ts := by
  cases env <;> simp only [Env.tys]; exact Ty.insts_noParam _ ts h

mutual
/-- A type that names no parameter means the same in every environment. -/
theorem interp_noParam (env env' : Env α) : (t : Ty) → t.noParam = true → A.interp S env t = A.interp S env' t
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .span, _ | .id, _ => rfl
  | .list t, h | .bag t, h => by simp only [Ty.noParam] at h; simp only [interp, interp_noParam env env' t h]
  | .tuple ts, h => by simp only [Ty.noParam] at h; simp only [interp, interps_noParam env env' ts h]
  | .dsl _ ts, h => by
    simp only [Ty.noParam] at h
    simp only [interp, interps_noParam env env' ts h, env_tys_noParam (env := env) h, env_tys_noParam (env := env') h]
  | .adt _ ts, h => by simp only [Ty.noParam] at h; simp only [interp, interpArgs_noParam env env' ts h]
  | .fn ps r, h => by
    simp only [Ty.noParam, Bool.and_eq_true] at h
    simp only [interp, interps_noParam env env' ps h.1, interp_noParam env env' r h.2]
  | .table k v, h => by
    simp only [Ty.noParam, Bool.and_eq_true] at h
    simp only [interp, interp_noParam env env' k h.1, interp_noParam env env' v h.2]
theorem interps_noParam (env env' : Env α) : (ts : List Ty) → Ty.noParams ts = true →
    A.interps S env ts = A.interps S env' ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.noParams, Bool.and_eq_true] at h
    simp only [interps, interp_noParam env env' t h.1, interps_noParam env env' ts h.2]
theorem interpArgs_noParam (env env' : Env α) : (ts : List Ty) → Ty.noParams ts = true →
    A.interpArgs S env ts = A.interpArgs S env' ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.noParams, Bool.and_eq_true] at h
    simp only [interpArgs, env_ty_noParam (env := env) h.1, env_ty_noParam (env := env') h.1,
      interp_noParam env env' t h.1, interpArgs_noParam env env' ts h.2]
end

theorem interpVariants_noParam (env env' : Env α) {d : TypeDecl} (h : d.noParam = true) :
    A.interpVariants S env d.variants = A.interpVariants S env' d.variants := by
  have h : ∀ v ∈ d.variants, ∀ f ∈ v.fields, f.ty.noParam = true := by simpa [TypeDecl.noParam] using h
  generalize d.variants = vs at h
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [interpVariants]
    rw [interps_noParam env env' _ (Ty.noParams_iff.2 fun t ht => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ht; exact h v List.mem_cons_self f hf),
      ih fun w hw => h w (List.mem_cons_of_mem _ hw)]

end

/-- Per declaration, its meaning when that reads no argument (`none` when it reads one): data computed once, which a
fold reads in place of the declaration's entry. -/
abbrev Consts (α : Type u) := List (Option α)

-- An index out of the table means a type with no variants, as in `interp`.
set_option linter.tazuna.silentDefault false in
variable (A) in
/-- Each constant of `C` is what the entry at its index means at every argument. -/
def ConstsOk (S : Decls α) (C : Consts α) : Prop :=
  ∀ (i : Nat) (r : α), C[i]? = some (some r) → ∀ args, (S[i]?.getD fun _ => A.alts []) args = r

variable (A) in
/-- A declaration's constant against the declarations `S` before it: one that names a later declaration has no
variants, and one whose fields name no parameter reads no argument. -/
def constOf (S : Decls α) (d : TypeDecl) : Option α :=
  if d.namesBelow S.length then (if d.noParam then some (A.interpAlts S none d.variants) else none) else some (A.alts [])

variable (A) in
def constsAfter (S : Decls α) : List TypeDecl → Consts α
  | [] => []
  | d :: ds => A.constOf S d :: constsAfter (S ++ [A.entry S d]) ds

theorem length_constsAfter : (S : Decls α) → (ds : List TypeDecl) → (A.constsAfter S ds).length = ds.length
  | _, [] => rfl
  | _, _ :: ds => by simp [constsAfter, length_constsAfter _ ds]

theorem constsOk_declsFrom : (S : Decls α) → (C : Consts α) → A.ConstsOk S C → C.length = S.length →
    (ds : List TypeDecl) → A.ConstsOk (A.declsFrom S ds) (C ++ A.constsAfter S ds)
  | S, C, h, _, [] => by simpa [constsAfter] using h
  | S, C, h, hl, d :: ds => by
    have e : C ++ A.constsAfter S (d :: ds) = (C ++ [A.constOf S d]) ++ A.constsAfter (S ++ [A.entry S d]) ds := by
      simp [constsAfter]
    rw [declsFrom_cons, e]
    refine constsOk_declsFrom (S ++ [A.entry S d]) (C ++ [A.constOf S d]) ?_ (by simp [hl]) ds
    intro i r hc args
    by_cases hi : i < S.length
    · rw [List.getElem?_append_left (hl ▸ hi)] at hc
      rw [List.getElem?_append_left hi]; exact h i r hc args
    · have hle : S.length ≤ i := Nat.le_of_not_lt hi
      rw [List.getElem?_append_right (hl ▸ hle), hl] at hc
      rw [List.getElem?_append_right hle]
      cases e : i - S.length with
      | succ n => rw [e] at hc; simp at hc
      | zero =>
        rw [e] at hc
        simp only [List.getElem?_cons_zero, Option.some.injEq, Option.getD_some] at hc ⊢
        simp only [entry, constOf] at hc ⊢
        split
        · rename_i hn
          simp only [hn, ↓reduceIte] at hc
          split at hc
          · rename_i hp; cases hc; simp only [interpAlts]; rw [interpVariants_noParam (some args) none hp]
          · cases hc
        · rename_i hn; simp only [hn] at hc; cases hc; rfl

-- As in `interp`: an index out of the table means a type with no variants, an unbound parameter means `param`.
set_option linter.tazuna.silentDefault false in
variable (A) in
mutual
/-- `interp`, a declared type read from its constant where it has one. -/
def interpBy (S : Decls α) (C : Consts α) (env : Env α) : Ty → α
  | .int => A.int
  | .str => A.str
  | .bool => A.bool
  | .list t => A.list (interpBy S C env t)
  | .tuple ts => A.tuple (interpsBy S C env ts)
  | .fn ps r => A.fn (interpsBy S C env ps) (interpBy S C env r)
  | .adt i ts => match C[i]? with
    | some (some r) => r
    | _ => (S[i]?.getD fun _ => A.alts []) (interpArgsBy S C env ts)
  | .param k => match env with
    | none => A.param
    | some e => (e[k]?.map Prod.snd).getD A.param
  | .bag t => A.bag (interpBy S C env t)
  | .table k v => A.table (interpBy S C env k) (interpBy S C env v)
  | .point u => A.point u
  | .span => A.span
  | .id => A.id
  | .dsl k ts => A.dsl k (Env.tys env ts) (interpsBy S C env ts)
def interpsBy (S : Decls α) (C : Consts α) (env : Env α) : List Ty → List α
  | [] => []
  | t :: ts => interpBy S C env t :: interpsBy S C env ts
def interpArgsBy (S : Decls α) (C : Consts α) (env : Env α) : List Ty → List (Ty × α)
  | [] => []
  | t :: ts => (Env.ty env t, interpBy S C env t) :: interpArgsBy S C env ts
end

section
variable {S : Decls α} {C : Consts α} (h : A.ConstsOk S C)
include h

-- The list theorems use `h` only through `interpBy_eq`, which the linter does not see across the mutual block.
set_option linter.unusedSectionVars false in
mutual
theorem interpBy_eq (env : Env α) : (t : Ty) → A.interpBy S C env t = A.interp S env t
  | .int | .str | .bool | .span | .id | .point _ | .param _ => rfl
  | .list t => by simp only [interpBy, interp, interpBy_eq env t]
  | .bag t => by simp only [interpBy, interp, interpBy_eq env t]
  | .table k v => by simp only [interpBy, interp, interpBy_eq env k, interpBy_eq env v]
  | .tuple ts => by simp only [interpBy, interp, interpsBy_eq env ts]
  | .fn ps r => by simp only [interpBy, interp, interpsBy_eq env ps, interpBy_eq env r]
  | .dsl k ts => by simp only [interpBy, interp, interpsBy_eq env ts]
  | .adt i ts => by
    simp only [interpBy, interp]
    split
    · rename_i r hc; exact (h i r hc _).symm
    · rw [interpArgsBy_eq env ts]
theorem interpsBy_eq (env : Env α) : (ts : List Ty) → A.interpsBy S C env ts = A.interps S env ts
  | [] => rfl
  | t :: ts => by simp only [interpsBy, interps, interpBy_eq env t, interpsBy_eq env ts]
theorem interpArgsBy_eq (env : Env α) : (ts : List Ty) → A.interpArgsBy S C env ts = A.interpArgs S env ts
  | [] => rfl
  | t :: ts => by simp only [interpArgsBy, interpArgs, interpBy_eq env t, interpArgsBy_eq env ts]
end

end

/-- The table's meanings in `A`, built once per run (in-run memoization): the entries, each with the equation that
defines it, and the constant of every declaration whose meaning reads no argument. A fold reads a declared type from
them by index, as a compiler reads a declaration's facts by name. -/
structure Memo (A : TyAlg α) (T : TypeTable) where
  decls : Decls α
  decls_eq : decls = A.decls T
  consts : Consts α
  consts_length : consts.length = decls.length
  consts_ok : A.ConstsOk decls consts

variable (A) in
def Memo.of (T : TypeTable) : A.Memo T :=
  ⟨A.decls T, rfl, A.constsAfter [] (TypeDecl.wired T.toList),
    by rw [length_constsAfter, TyAlg.decls, length_declsFrom_nil],
    by simpa [TyAlg.decls] using A.constsOk_declsFrom [] [] (fun _ _ h => by simp at h) rfl (TypeDecl.wired T.toList)⟩

/-- The memo of the table with `d` pushed: the table's entries and constants kept, the pushed declaration's built
against them. -/
def Memo.push {T : TypeTable} (M : A.Memo T) (d : TypeDecl) : A.Memo (T.push d) :=
  ⟨A.declsFrom M.decls ([TypeDecl.clip T.size d].drop (prelude.length - T.size)), by
    rw [M.decls_eq]
    simp only [TyAlg.decls, TypeTable.toList_push, TypeDecl.wired_append_singleton, declsFrom_append, T.length_toList],
    M.consts ++ A.constsAfter M.decls ([TypeDecl.clip T.size d].drop (prelude.length - T.size)),
    by simp only [List.length_append, length_constsAfter, length_declsFrom, M.consts_length],
    A.constsOk_declsFrom _ _ M.consts_ok M.consts_length _⟩

/-- The meaning of `t` read from the memo `M`: `fold` (`foldBy_eq`). -/
def foldBy {T : TypeTable} (M : A.Memo T) (t : Ty) : α := A.interpBy M.decls M.consts none t

theorem foldBy_eq {T : TypeTable} (M : A.Memo T) (t : Ty) : A.foldBy M t = A.fold T t := by
  rw [foldBy, interpBy_eq M.consts_ok, M.decls_eq]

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

/-! An algebra whose `dsl` ignores the types reads a parameter only through its meaning: two environments that give
every parameter the same meaning give every type the same meaning. With every argument meaning `param`, a type means
at the arguments what it means alone (`fold_inst`). -/

-- A parameter no argument binds means `param`, as in `interp`.
set_option linter.tazuna.silentDefault false in
/-- The meaning an environment gives the `k`-th parameter. -/
def envAt (env : Env α) (k : Nat) : α := match env with
  | none => A.param
  | some e => (e[k]?.map Prod.snd).getD A.param

/-- Declarations whose meanings read only the arguments' meanings. -/
def SndOnly (S : Decls α) : Prop := ∀ f ∈ S, ∀ a b : List (Ty × α), a.map Prod.snd = b.map Prod.snd → f a = f b

section
variable (hdsl : ∀ k ts ts' xs, A.dsl k ts xs = A.dsl k ts' xs)
include hdsl

-- The list theorems use `hdsl` only through `interp_env`, which the linter does not see across the mutual block.
set_option linter.unusedSectionVars false in
mutual
theorem interp_env {S : Decls α} (hS : SndOnly S) {e e' : Env α} (he : ∀ k, A.envAt e k = A.envAt e' k) :
    (t : Ty) → A.interp S e t = A.interp S e' t
  | .int | .str | .bool | .span | .id | .point _ => rfl
  | .param k => he k
  | .list t => by simp only [interp, interp_env hS he t]
  | .bag t => by simp only [interp, interp_env hS he t]
  | .table k v => by simp only [interp, interp_env hS he k, interp_env hS he v]
  | .tuple ts => by simp only [interp, interps_env hS he ts]
  | .fn ps r => by simp only [interp, interps_env hS he ps, interp_env hS he r]
  | .adt i ts => by
    simp only [interp]
    cases h : S[i]? with
    | none => rfl
    | some f => exact hS f (List.mem_of_getElem? h) _ _ (interpArgs_env hS he ts)
  | .dsl k ts => by simp only [interp, interps_env hS he ts]; exact hdsl _ _ _ _
theorem interps_env {S : Decls α} (hS : SndOnly S) {e e' : Env α} (he : ∀ k, A.envAt e k = A.envAt e' k) :
    (ts : List Ty) → A.interps S e ts = A.interps S e' ts
  | [] => rfl
  | t :: ts => by simp only [interps, interp_env hS he t, interps_env hS he ts]
theorem interpArgs_env {S : Decls α} (hS : SndOnly S) {e e' : Env α} (he : ∀ k, A.envAt e k = A.envAt e' k) :
    (ts : List Ty) → (A.interpArgs S e ts).map Prod.snd = (A.interpArgs S e' ts).map Prod.snd
  | [] => rfl
  | t :: ts => by simp only [interpArgs, List.map_cons, interp_env hS he t, interpArgs_env hS he ts]
end

theorem interpVariants_env {S : Decls α} (hS : SndOnly S) {e e' : Env α} (he : ∀ k, A.envAt e k = A.envAt e' k) :
    (vs : List (Alt Ty)) → A.interpVariants S e vs = A.interpVariants S e' vs
  | [] => rfl
  | v :: vs => by simp only [interpVariants, interps_env hdsl hS he, interpVariants_env hS he vs]

theorem sndOnly_declsFrom {S : Decls α} (hS : SndOnly S) : (ds : List TypeDecl) → SndOnly (A.declsFrom S ds)
  | [] => by simpa using hS
  | d :: ds => by
    rw [declsFrom_cons]
    refine sndOnly_declsFrom ?_ ds
    intro f hf a b hab
    rcases List.mem_append.1 hf with hf | hf
    · exact hS f hf a b hab
    · simp only [List.mem_singleton] at hf
      subst hf
      simp only [entry]
      split
      · simp only [interpAlts]
        congr 1
        refine interpVariants_env hdsl hS (fun k => ?_) _
        simp only [envAt, List.getElem?_map.symm]
        rw [hab]
      · rfl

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

end Tazuna.Ir

namespace Tazuna.Ir

/-- Whether Gleam's `==` compares values of the type: no function in it, and no structure value but a fresh-id source. -/
def Ty.comparableAlg : TyAlg Bool where
  int := true
  str := true
  bool := true
  list t := t
  tuple ts := ts.all _root_.id
  fn _ _ := false
  param := true
  bag t := t
  table k v := k && v
  point _ := true
  span := true
  id := true
  dsl k _ _ := k == .fresh
  alts vs := vs.all (·.all _root_.id)

/-- Whether no value of the type is a structure value: the type holds no `tazuna` type but `Fresh`. A function type
is structure-free when its parameters and its result are. -/
def Ty.structureFreeAlg : TyAlg Bool where
  int := true
  str := true
  bool := true
  list t := t
  tuple ts := ts.all _root_.id
  fn ps r := ps.all _root_.id && r
  param := true
  bag t := t
  table k v := k && v
  point _ := true
  span := true
  id := true
  dsl k _ _ := k == .fresh
  alts vs := vs.all (·.all _root_.id)

def Ty.holdsFnAlg : TyAlg Bool where
  int := false
  str := false
  bool := false
  list t := t
  tuple ts := ts.any _root_.id
  fn _ _ := true
  param := false
  bag t := t
  table k v := k || v
  point _ := false
  span := false
  id := false
  dsl _ _ _ := false
  alts vs := vs.any (·.any _root_.id)

/-- The size of a type with each declared type read as its variants: finite, as a declaration names only earlier
ones. Every part of a type, and every field type of a declared type's variants, is smaller than the type, so it is the
measure that recursion through declared types' values decreases (CompCert's `co_rank`), and it bounds how deep
exhaustiveness looks. -/
def Ty.sizeAlg : TyAlg Nat where
  int := 1
  str := 1
  bool := 1
  list r := 1 + r
  tuple rs := 1 + rs.sum
  fn ps r := 1 + ps.sum + r
  param := 1
  bag r := 1 + r
  table k v := 1 + k + v
  point _ := 1
  span := 1
  id := 1
  dsl _ _ xs := 1 + xs.sum
  alts vs := 1 + (vs.map List.sum).sum

namespace Ty

variable (T : TypeTable)

def comparable (t : Ty) : Bool := comparableAlg.fold T t
def comparables (ts : List Ty) : Bool := (comparableAlg.folds T ts).all _root_.id
def isStructureFree (t : Ty) : Bool := structureFreeAlg.fold T t
def isStructureFrees (ts : List Ty) : Bool := (structureFreeAlg.folds T ts).all _root_.id
def isStructureFreeFields (fs : List (Field Ty)) : Bool := isStructureFrees T (fs.map Field.ty)
def isStructureFreess (vs : List (Alt Ty)) : Bool := structureFreeAlg.foldAlts T vs
def holdsFn (t : Ty) : Bool := holdsFnAlg.fold T t
def holdsFns (ts : List Ty) : Bool := (holdsFnAlg.folds T ts).any _root_.id
def size (t : Ty) : Nat := sizeAlg.fold T t
def sizes (ts : List Ty) : Nat := (sizeAlg.folds T ts).sum

end Ty

/-- Each declaration's meaning in each Bool fold the engine evaluates, built once per table (`TyAlg.Memo`). -/
structure DeclFacts (T : TypeTable) where
  structureFree : Ty.structureFreeAlg.Memo T
  comparable : Ty.comparableAlg.Memo T
  holdsFn : Ty.holdsFnAlg.Memo T

def DeclFacts.of (T : TypeTable) : DeclFacts T :=
  ⟨TyAlg.Memo.of _ T, TyAlg.Memo.of _ T, TyAlg.Memo.of _ T⟩

/-- The facts of the table with `d` pushed, the table's own kept. -/
def DeclFacts.push {T : TypeTable} (F : DeclFacts T) (d : TypeDecl) : DeclFacts (T.push d) :=
  ⟨F.structureFree.push d, F.comparable.push d, F.holdsFn.push d⟩

namespace Ty

variable {T}

/-! The folds read from the table's facts: what the run evaluates, equal to the folds. -/
def isStructureFreeBy (F : DeclFacts T) (t : Ty) : Bool := structureFreeAlg.foldBy F.structureFree t
def comparableBy (F : DeclFacts T) (t : Ty) : Bool := comparableAlg.foldBy F.comparable t
def holdsFnBy (F : DeclFacts T) (t : Ty) : Bool := holdsFnAlg.foldBy F.holdsFn t

@[simp] theorem isStructureFreeBy_eq (F : DeclFacts T) (t : Ty) : isStructureFreeBy F t = isStructureFree T t :=
  TyAlg.foldBy_eq _ t
@[simp] theorem comparableBy_eq (F : DeclFacts T) (t : Ty) : comparableBy F t = comparable T t := TyAlg.foldBy_eq _ t
@[simp] theorem holdsFnBy_eq (F : DeclFacts T) (t : Ty) : holdsFnBy F t = holdsFn T t := TyAlg.foldBy_eq _ t

theorem isStructureFreeBy_funext (F : DeclFacts T) : isStructureFreeBy F = isStructureFree T :=
  funext (isStructureFreeBy_eq F)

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
@[simp] theorem comparable_adt : comparable T (.adt i ts) = comparableAlg.foldAlts T (TypeDecl.altsAt T i ts) :=
  TyAlg.fold_adt T i ts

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
@[simp] theorem isStructureFree_adt : isStructureFree T (.adt i ts) = isStructureFreess T (TypeDecl.altsAt T i ts) :=
  TyAlg.fold_adt T i ts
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
@[simp] theorem holdsFn_adt : holdsFn T (.adt i ts) = holdsFnAlg.foldAlts T (TypeDecl.altsAt T i ts) := TyAlg.fold_adt T i ts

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
  rw [comparable_adt]; exact TyAlg.foldAlts_all (fun _ => rfl) _

theorem isStructureFree_adt_iff {i : Nat} {ts : List Ty} :
    isStructureFree T (.adt i ts) = true ↔ ∀ a ∈ TypeDecl.altsAt T i ts, ∀ t ∈ a.tys, isStructureFree T t = true := by
  rw [isStructureFree_adt]; exact TyAlg.foldAlts_all (fun _ => rfl) _

/-- Instantiating at structure-free arguments keeps a type's structure-freedom. -/
theorem isStructureFree_inst {args : List Ty} (h : ∀ a ∈ args, isStructureFree T a = true) (t : Ty) :
    isStructureFree T (t.inst args) = isStructureFree T t :=
  structureFreeAlg.fold_inst (fun _ _ _ _ => rfl) T h t

end Ty

end Tazuna.Ir
