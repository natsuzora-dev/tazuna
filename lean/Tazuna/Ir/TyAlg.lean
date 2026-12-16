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
  /-- A declared type, by its variants: each one's name and fields' labels (`Alt.shape`), with its fields' meanings. -/
  alts : List (VariantShape × List α) → α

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

def interpVariants (S : Decls α) (env : Env α) : List (Alt Ty) → List (VariantShape × List α)
  | [] => []
  | v :: vs => (v.shape, A.interps S env v.tys) :: interpVariants S env vs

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

variable {A}

theorem interps_eq_map {S : Decls α} {env : Env α} : (ts : List Ty) → A.interps S env ts = ts.map (A.interp S env)
  | [] => rfl
  | t :: ts => by simp [interps, interps_eq_map ts]

theorem interpVariants_eq_map {S : Decls α} {env : Env α} :
    (vs : List (Alt Ty)) → A.interpVariants S env vs = vs.map fun v => (v.shape, v.tys.map (A.interp S env))
  | [] => rfl
  | v :: vs => by simp [interpVariants, interps_eq_map, interpVariants_eq_map vs]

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
    have hl : ∀ fs : List (Field Ty), (Ty.instFields args fs).map Field.label = fs.map Field.label := by
      intro fs; induction fs with
      | nil => rfl
      | cons f fs ih => obtain ⟨_, _⟩ := f; simp [Ty.instFields, ih]
    simp only [interpVariants, Ty.instss, Alt.tys, hf, interps_inst S args, interpVariants_inst S args vs, Alt.shape,
      Alt.labels, hl]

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

/-- The meanings in `A` of the declarations `l`, built once per table (in-run memoization): the entries, each with
the equation that defines it, and the constant of every declaration whose meaning reads no argument. A fold reads a
declared type from them by index, as a compiler reads a declaration's facts by name. -/
structure Memo (A : TyAlg α) (l : List TypeDecl) where
  decls : Decls α
  decls_eq : decls = A.declsFrom [] l
  consts : Consts α
  consts_length : consts.length = decls.length
  consts_ok : A.ConstsOk decls consts

variable (A) in
def Memo.of (l : List TypeDecl) : A.Memo l :=
  ⟨A.declsFrom [] l, rfl, A.constsAfter [] l, by rw [length_constsAfter, length_declsFrom_nil],
    by simpa using A.constsOk_declsFrom [] [] (fun _ _ h => by simp at h) rfl l⟩

-- As in `interp`: an index out of the table means a type with no variants, an unbound parameter means `param`.
set_option linter.tazuna.silentDefault false in
variable (A) in
mutual
/-- `interp`, a declared type read from its constant when it has one. -/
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

theorem interpsBy_eq_map {S : Decls α} {C : Consts α} {env : Env α} :
    (ts : List Ty) → A.interpsBy S C env ts = ts.map (A.interpBy S C env)
  | [] => rfl
  | t :: ts => by simp [interpsBy, interpsBy_eq_map ts]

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

/-- The memo of `l` with `d` appended: the entries and constants of `l` kept, `d`'s built against them. -/
def Memo.push {l : List TypeDecl} (M : A.Memo l) (d : TypeDecl) : A.Memo (l ++ [d]) :=
  ⟨A.declsFrom M.decls [d], by rw [M.decls_eq, declsFrom_append],
    M.consts ++ A.constsAfter M.decls [d],
    by simp only [List.length_append, length_constsAfter, length_declsFrom, M.consts_length],
    A.constsOk_declsFrom _ _ M.consts_ok M.consts_length _⟩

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
  alts vs := vs.all (·.2.all _root_.id)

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
  alts vs := vs.all (·.2.all _root_.id)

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
  alts vs := vs.any (·.2.any _root_.id)

/-- Whether each value of the type is a plain value: the type holds no function and no `tazuna` type, `Fresh`
included. -/
def Ty.plainAlg : TyAlg Bool where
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
  dsl _ _ _ := false
  alts vs := vs.all (·.2.all _root_.id)

/-- Whether values of the type have a wire encoding: no function, parameter or `tazuna` type, and each declared type it
reaches has distinct variant names and, per variant, distinct field keys. -/
def Ty.encodesAlg : TyAlg Bool where
  int := true
  str := true
  bool := true
  list t := t
  tuple ts := ts.all _root_.id
  fn _ _ := false
  param := false
  bag t := t
  table k v := k && v
  point _ := true
  span := true
  id := true
  dsl _ _ _ := false
  alts vs := decide (vs.map (·.1.1)).Nodup && vs.all fun v => decide (labelKeys v.1.2).Nodup && v.2.all _root_.id

/-- Whether values of the type order by their SMT encoding: a declared type has one variant, or no variant with
fields. -/
def Ty.orderableAlg : TyAlg Bool where
  int := true
  str := true
  bool := true
  list _ := false
  tuple ts := ts.all _root_.id
  fn _ _ := false
  param := false
  bag _ := false
  table _ _ := false
  point _ := true
  span := true
  id := true
  dsl _ _ _ := false
  alts vs := if vs.length = 1 then vs.all (·.2.all _root_.id) else vs.all (·.2.isEmpty)

/-- Two answers at once: whether a table's key may have the type (it holds no list, bag, table, function, type parameter
or `tazuna` type), and whether every table the type holds has such a key. The second reads the first at a table. -/
def Ty.keyableAlg : TyAlg (Bool × Bool) where
  int := (true, true)
  str := (true, true)
  bool := (true, true)
  list t := (false, t.2)
  tuple ts := (ts.all (·.1), ts.all (·.2))
  fn _ _ := (false, true)
  param := (false, true)
  bag t := (false, t.2)
  table k v := (false, k.1 && v.2)
  point _ := (true, true)
  span := (true, true)
  id := (true, true)
  dsl _ _ _ := (false, true)
  alts vs := (vs.all (·.2.all (·.1)), vs.all (·.2.all (·.2)))

/-- Whether the type has an SMT sort. -/
def Ty.sortedAlg : TyAlg Bool where
  int := true
  str := true
  bool := true
  list t := t
  tuple ts := ts.all _root_.id
  fn _ _ := false
  param := false
  bag t := t
  table k v := k && v
  point _ := true
  span := true
  id := true
  dsl k _ xs := match k, xs with
    | .request, [e] => e
    | k, _ => k == .fresh || k == .rule
  alts vs := vs.all (·.2.all _root_.id)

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
  alts vs := 1 + (vs.map (·.2.sum)).sum

end Tazuna.Ir
