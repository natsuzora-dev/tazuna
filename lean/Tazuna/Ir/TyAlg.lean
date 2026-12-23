import Tazuna.Ir.TyWithin
import Std.Data.HashMap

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

/-- What a declaration means: a function of its arguments, each with its meaning. -/
abbrev Entry (α : Type u) := List (Ty × α) → α

/-- The meanings of the declared types, by name. -/
abbrev Entries (α : Type u) := TypeName → Entry α

/-- The meanings of the types a table declares, by name. -/
abbrev Decls (α : Type u) := DeclaredName → Entry α

set_option linter.tazuna.silentDefault false in
mutual
def interp (S : Entries α) (env : Env α) : Ty → α
  | .int => A.int
  | .str => A.str
  | .bool => A.bool
  | .list t => A.list (interp S env t)
  | .tuple ts => A.tuple (interps S env ts)
  | .fn ps r => A.fn (interps S env ps) (interp S env r)
  | .adt n ts => S n (interpArgs S env ts)
  | .param k => match env with
    | none => A.param
    | some e => (e[k]?.map Prod.snd).getD A.param
  | .bag t => A.bag (interp S env t)
  | .table k v => A.table (interp S env k) (interp S env v)
  | .point u => A.point u
  | .span => A.span
  | .id => A.id
  | .dsl k ts => A.dsl k (Env.tys env ts) (interps S env ts)
def interps (S : Entries α) (env : Env α) : List Ty → List α
  | [] => []
  | t :: ts => interp S env t :: interps S env ts
def interpArgs (S : Entries α) (env : Env α) : List Ty → List (Ty × α)
  | [] => []
  | t :: ts => (Env.ty env t, interp S env t) :: interpArgs S env ts
end

def interpVariants (S : Entries α) (env : Env α) : List (Alt Ty) → List (List α)
  | [] => []
  | v :: vs => A.interps S env v.tys :: interpVariants S env vs

abbrev interpAlts (S : Entries α) (env : Env α) (vs : List (Alt Ty)) : α := A.alts (A.interpVariants S env vs)

/-- A declaration's meaning, the meanings of the types its fields name at hand. -/
def entry (S : Entries α) (d : TypeDecl) : Entry α := fun env => A.interpAlts S (some env) d.variants

/-- A type without variants: what a name with no declaration means. -/
def undeclared : Entry α := fun _ => A.alts []

/-- A prelude type's meaning. A prelude declaration's fields name prelude types whose own fields name none, so two steps
reach them all (`prelude_eq`), and the meaning computes whatever the table. -/
def prelude (p : PreludeTy) : Entry α :=
  A.entry (fun
    | .prelude q => A.entry (fun _ => A.undeclared) q.decl
    | .declared _ => A.undeclared) p.decl

/-- The declared types' meanings with the prelude's. -/
def withPrelude (S : Decls α) : Entries α
  | .prelude p => A.prelude p
  | .declared n => S n

/-- The meanings `S` with `d`'s, read against them. -/
def extend (S : Decls α) (d : Declaration) : Decls α := fun n =>
  if n = d.name then A.entry (A.withPrelude S) d.decl else S n

/-- The meanings of `ds` after those of `S`, each read against those before it. -/
def declsFrom (S : Decls α) : List Declaration → Decls α
  | [] => S
  | d :: ds => declsFrom (A.extend S d) ds

/-- The meanings of the declarations `ds`. -/
def declsOf (ds : List Declaration) : Decls α := A.declsFrom (fun _ => A.undeclared) ds

variable {A}

theorem interps_eq_map {S : Entries α} {env : Env α} : (ts : List Ty) → A.interps S env ts = ts.map (A.interp S env)
  | [] => rfl
  | t :: ts => by simp [interps, interps_eq_map ts]

theorem interpVariants_eq_map {S : Entries α} {env : Env α} :
    (vs : List (Alt Ty)) → A.interpVariants S env vs = vs.map fun v => v.tys.map (A.interp S env)
  | [] => rfl
  | v :: vs => by simp [interpVariants, interps_eq_map, interpVariants_eq_map vs]

theorem interpArgs_eq_map {S : Entries α} {env : Env α} : (ts : List Ty) →
    A.interpArgs S env ts = ts.map fun t => (Env.ty env t, A.interp S env t)
  | [] => rfl
  | t :: ts => by simp [interpArgs, interpArgs_eq_map ts]

theorem interpArgs_fst {S : Entries α} (args : List Ty) : (A.interpArgs S none args).map Prod.fst = args := by
  simp [interpArgs_eq_map, Env.ty, Function.comp_def]

theorem insts_eq_map {args : List Ty} : (ts : List Ty) → Ty.insts args ts = ts.map (Ty.inst args)
  | [] => rfl
  | t :: ts => by simp [Ty.insts, insts_eq_map ts]

mutual
/-- A declaration's field read at the arguments' meanings means what the field instantiated at the arguments means. -/
theorem interp_inst (S : Entries α) (args : List Ty) : (f : Ty) →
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
theorem interps_inst (S : Entries α) (args : List Ty) : (ts : List Ty) →
    A.interps S (some (A.interpArgs S none args)) ts = A.interps S none (Ty.insts args ts)
  | [] => rfl
  | t :: ts => by simp only [interps, Ty.insts, interp_inst S args t, interps_inst S args ts]
theorem interpArgs_inst (S : Entries α) (args : List Ty) : (ts : List Ty) →
    A.interpArgs S (some (A.interpArgs S none args)) ts = A.interpArgs S none (Ty.insts args ts)
  | [] => rfl
  | t :: ts => by
    simp only [interpArgs, Ty.insts, Env.ty, interpArgs_fst, interp_inst S args t, interpArgs_inst S args ts]
end

theorem interpVariants_inst (S : Entries α) (args : List Ty) : (vs : List (Alt Ty)) →
    A.interpVariants S (some (A.interpArgs S none args)) vs = A.interpVariants S none (Ty.instss args vs)
  | [] => rfl
  | ⟨n, fs⟩ :: vs => by
    have hf : ∀ fs : List (Field Ty), (Ty.instFields args fs).map Field.ty = Ty.insts args (fs.map Field.ty) := by
      intro fs; induction fs with
      | nil => rfl
      | cons f fs ih => obtain ⟨_, _⟩ := f; simp [Ty.instFields, Ty.insts, ih]
    simp only [interpVariants, Ty.instss, Alt.tys, hf, interps_inst S args, interpVariants_inst S args vs]

section
variable {S S' : Entries α} {N : DeclaredName → Bool} (h : ∀ n : TypeName, n.among N = true → S n = S' n)
include h

-- The list theorems use `h` only through `interp_congr`, which the linter does not see across the mutual block.
set_option linter.unusedSectionVars false in
mutual
/-- The meaning of a type reads only the meanings of the types it names. -/
theorem interp_congr (env : Env α) : (t : Ty) → t.within N = true → A.interp S env t = A.interp S' env t
  | .int, _ | .str, _ | .bool, _ | .span, _ | .id, _ | .point _, _ | .param _, _ => rfl
  | .list t, ht | .bag t, ht => by simp only [interp, Ty.within] at ht ⊢; rw [interp_congr env t ht]
  | .table k v, ht => by
    simp only [interp, Ty.within, Bool.and_eq_true] at ht ⊢; rw [interp_congr env k ht.1, interp_congr env v ht.2]
  | .tuple ts, ht => by simp only [interp, Ty.within] at ht ⊢; rw [interps_congr env ts ht]
  | .dsl _ ts, ht => by simp only [interp, Ty.within] at ht ⊢; rw [interps_congr env ts ht]
  | .fn ps r, ht => by
    simp only [interp, Ty.within, Bool.and_eq_true] at ht ⊢
    rw [interps_congr env ps ht.1, interp_congr env r ht.2]
  | .adt n ts, ht => by
    simp only [interp, Ty.within, Bool.and_eq_true] at ht ⊢
    rw [interpArgs_congr env ts ht.2, h n ht.1]
theorem interps_congr (env : Env α) : (ts : List Ty) → Ty.withins N ts = true → A.interps S env ts = A.interps S' env ts
  | [], _ => rfl
  | t :: ts, ht => by
    simp only [interps, Ty.withins, Bool.and_eq_true] at ht ⊢; rw [interp_congr env t ht.1, interps_congr env ts ht.2]
theorem interpArgs_congr (env : Env α) : (ts : List Ty) → Ty.withins N ts = true →
    A.interpArgs S env ts = A.interpArgs S' env ts
  | [], _ => rfl
  | t :: ts, ht => by
    simp only [interpArgs, Ty.withins, Bool.and_eq_true] at ht ⊢
    rw [interp_congr env t ht.1, interpArgs_congr env ts ht.2]
end

theorem interpVariants_congr (env : Env α) : (vs : List (Alt Ty)) →
    (∀ v ∈ vs, ∀ f ∈ v.fields, f.ty.within N = true) → A.interpVariants S env vs = A.interpVariants S' env vs
  | [], _ => rfl
  | v :: vs, hv => by
    simp only [interpVariants]
    rw [interps_congr h env _ (Ty.withins_iff.2 fun t ht => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ht; exact hv v List.mem_cons_self f hf),
      interpVariants_congr env vs fun w hw => hv w (List.mem_cons_of_mem _ hw)]

theorem entry_congr {d : TypeDecl} (hd : d.within N = true) : A.entry S d = A.entry S' d :=
  funext fun args => congrArg A.alts (interpVariants_congr h (some args) _ (TypeDecl.within_iff.1 hd))

end

/-- A prelude type means its declaration, whatever the table. -/
theorem prelude_eq (S : Decls α) (p : PreludeTy) : A.prelude p = A.entry (A.withPrelude S) p.decl := by
  cases p <;> rfl

theorem withPrelude_congr {S S' : Decls α} {N : DeclaredName → Bool} (h : ∀ n, N n = true → S n = S' n) :
    ∀ n : TypeName, n.among N = true → A.withPrelude S n = A.withPrelude S' n
  | .prelude _, _ => rfl
  | .declared n, hn => h n hn

/-- Declarations after `S` change the meaning of no name `S` had. -/
theorem declsFrom_of_named {N : DeclaredName → Bool} : {S : Decls α} → {ds : List Declaration} → Declaration.Ordered N ds →
    ∀ n, N n = true → A.declsFrom S ds n = S n
  | _, [], _, _, _ => rfl
  | S, d :: ds, h, n, hn => by
    rw [declsFrom, declsFrom_of_named h.2.2 n (by simp [Declaration.adding, hn]), extend, ite_eq_right]
    rintro rfl; rw [h.1] at hn; cases hn

theorem declsFrom_of_not_declared : {S : Decls α} → {ds : List Declaration} → {n : DeclaredName} →
    (∀ d ∈ ds, d.name ≠ n) → A.declsFrom S ds n = S n
  | _, [], _, _ => rfl
  | S, d :: ds, n, h => by
    rw [declsFrom, declsFrom_of_not_declared fun e he => h e (List.mem_cons_of_mem _ he), extend,
      ite_eq_right fun e => h d List.mem_cons_self e.symm]

/-- A declaration's meaning reads its fields in the finished table: those types were declared before it. -/
theorem declsFrom_mem {N : DeclaredName → Bool} : {S : Decls α} → {ds : List Declaration} → Declaration.Ordered N ds →
    ∀ d ∈ ds, A.declsFrom S ds d.name = A.entry (A.withPrelude (A.declsFrom S ds)) d.decl
  | S, e :: ds, h, d, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · rw [declsFrom, declsFrom_of_named h.2.2 _ (by simp [Declaration.adding]), extend, ite_eq_left rfl]
      refine entry_congr (withPrelude_congr fun n hn => ?_) h.2.1
      rw [← declsFrom_of_named (S := S) (ds := d :: ds) h n hn]; rfl
    · exact declsFrom_mem h.2.2 d hd

theorem declsFrom_append (S : Decls α) : (ds ds' : List Declaration) →
    A.declsFrom S (ds ++ ds') = A.declsFrom (A.declsFrom S ds) ds'
  | [], _ => rfl
  | d :: ds, ds' => declsFrom_append (A.extend S d) ds ds'


section
variable {S : Entries α}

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

/-- A declaration after `l` changes the meaning of no name of `l`. -/
theorem declsOf_push {l : List Declaration} {d : Declaration} (hf : Declaration.among l d.name = false) :
    ∀ n, Declaration.among l n = true → A.declsOf (l ++ [d]) n = A.declsOf l n := fun n hn => by
  rw [declsOf, declsFrom_append]
  exact ite_eq_right fun e => by rw [e, hf] at hn; cases hn

/-- A declaration's meaning as a table keeps it: computed once where it reads no argument. -/
inductive Meaning (α : Type u) where
  | const (r : α)
  | reads (e : Entry α)

def Meaning.entry : Meaning α → Entry α
  | .const r => fun _ => r
  | .reads e => e

variable (A) in
/-- A declaration whose fields name no parameter reads no argument. -/
def meaningOf (S : Entries α) (d : TypeDecl) : Meaning α :=
  if d.noParam then .const (A.interpAlts S none d.variants) else .reads (A.entry S d)

theorem meaningOf_entry (S : Entries α) (d : TypeDecl) : (A.meaningOf S d).entry = A.entry S d := by
  unfold meaningOf
  split
  · rename_i h; exact funext fun args => congrArg A.alts (interpVariants_noParam none (some args) h)
  · rfl

variable (A) in
/-- A declared type's meaning, `none` being a name with no declaration. -/
def Meaning.orUndeclared : Option (Meaning α) → Meaning α
  | some m => m
  | none => .const (A.alts [])

/-- The meanings in `A` of the declarations `l`, by name, built once per table. -/
structure Memo (A : TyAlg α) (l : List Declaration) where
  map : Std.HashMap DeclaredName (Meaning α)
  map_eq : ∀ n, (Meaning.orUndeclared A map[n]?).entry = A.declsOf l n

namespace Memo

def meaning {l : List Declaration} (M : A.Memo l) : TypeName → Meaning α
  | .prelude p => .reads (A.prelude p)
  | .declared n => Meaning.orUndeclared A M.map[n]?

theorem meaning_eq {l : List Declaration} (M : A.Memo l) :
    (fun n => (M.meaning n).entry) = A.withPrelude (A.declsOf l) := by
  funext n
  cases n with
  | prelude p => rfl
  | declared n => exact M.map_eq n

variable (A) in
def empty : A.Memo [] := ⟨{}, fun n => by simp [Meaning.orUndeclared]; rfl⟩

/-- The memo of `l` with `d` declared after it. -/
def push {l : List Declaration} (M : A.Memo l) (d : Declaration) : A.Memo (l ++ [d]) :=
  ⟨M.map.insert d.name (A.meaningOf (fun n => (M.meaning n).entry) d.decl), fun n => by
    rw [declsOf, declsFrom_append, Std.HashMap.getElem?_insert, M.meaning_eq]
    show _ = A.extend (A.declsOf l) d n
    unfold extend
    by_cases h : n = d.name
    · subst h; simp [Meaning.orUndeclared, meaningOf_entry]
    · simp [h, Ne.symm h, M.map_eq]⟩

end Memo

set_option linter.tazuna.silentDefault false in
variable (A) in
mutual
/-- `interp`, a declared type's meaning read from `M`. -/
def interpBy (M : TypeName → Meaning α) (env : Env α) : Ty → α
  | .int => A.int
  | .str => A.str
  | .bool => A.bool
  | .list t => A.list (interpBy M env t)
  | .tuple ts => A.tuple (interpsBy M env ts)
  | .fn ps r => A.fn (interpsBy M env ps) (interpBy M env r)
  | .adt n ts => match M n with
    | .const r => r
    | .reads e => e (interpArgsBy M env ts)
  | .param k => match env with
    | none => A.param
    | some e => (e[k]?.map Prod.snd).getD A.param
  | .bag t => A.bag (interpBy M env t)
  | .table k v => A.table (interpBy M env k) (interpBy M env v)
  | .point u => A.point u
  | .span => A.span
  | .id => A.id
  | .dsl k ts => A.dsl k (Env.tys env ts) (interpsBy M env ts)
def interpsBy (M : TypeName → Meaning α) (env : Env α) : List Ty → List α
  | [] => []
  | t :: ts => interpBy M env t :: interpsBy M env ts
def interpArgsBy (M : TypeName → Meaning α) (env : Env α) : List Ty → List (Ty × α)
  | [] => []
  | t :: ts => (Env.ty env t, interpBy M env t) :: interpArgsBy M env ts
end

theorem interpsBy_eq_map {M : TypeName → Meaning α} {env : Env α} :
    (ts : List Ty) → A.interpsBy M env ts = ts.map (A.interpBy M env)
  | [] => rfl
  | t :: ts => by simp [interpsBy, interpsBy_eq_map ts]

section
variable {M : TypeName → Meaning α}
mutual
theorem interpBy_eq (env : Env α) : (t : Ty) → A.interpBy M env t = A.interp (fun n => (M n).entry) env t
  | .int | .str | .bool | .span | .id | .point _ | .param _ => rfl
  | .list t => by simp only [interpBy, interp, interpBy_eq env t]
  | .bag t => by simp only [interpBy, interp, interpBy_eq env t]
  | .table k v => by simp only [interpBy, interp, interpBy_eq env k, interpBy_eq env v]
  | .tuple ts => by simp only [interpBy, interp, interpsBy_eq env ts]
  | .fn ps r => by simp only [interpBy, interp, interpsBy_eq env ps, interpBy_eq env r]
  | .dsl k ts => by simp only [interpBy, interp, interpsBy_eq env ts]
  | .adt i ts => by
    simp only [interpBy, interp]
    rw [← interpArgsBy_eq env ts]
    split <;> rename_i h <;> rw [h] <;> rfl
theorem interpsBy_eq (env : Env α) : (ts : List Ty) → A.interpsBy M env ts = A.interps (fun n => (M n).entry) env ts
  | [] => rfl
  | t :: ts => by simp only [interpsBy, interps, interpBy_eq env t, interpsBy_eq env ts]
theorem interpArgsBy_eq (env : Env α) : (ts : List Ty) → A.interpArgsBy M env ts = A.interpArgs (fun n => (M n).entry) env ts
  | [] => rfl
  | t :: ts => by simp only [interpArgsBy, interpArgs, interpBy_eq env t, interpArgsBy_eq env ts]
end

end

/-! An algebra whose `dsl` ignores the types reads a parameter only through its meaning: two environments that give
every parameter the same meaning give every type the same meaning. With every argument meaning `param`, a type means
at the arguments what it means alone (`fold_inst`). -/

set_option linter.tazuna.silentDefault false in
/-- The meaning an environment gives the `k`-th parameter. -/
def envAt (env : Env α) (k : Nat) : α := match env with
  | none => A.param
  | some e => (e[k]?.map Prod.snd).getD A.param

/-- Declarations whose meanings read only the arguments' meanings. -/
def SndOnly (S : Entries α) : Prop := ∀ n, ∀ a b : List (Ty × α), a.map Prod.snd = b.map Prod.snd → S n a = S n b

section
variable (hdsl : ∀ k ts ts' xs, A.dsl k ts xs = A.dsl k ts' xs)
include hdsl

-- The list theorems use `hdsl` only through `interp_env`, which the linter does not see across the mutual block.
set_option linter.unusedSectionVars false in
mutual
theorem interp_env {S : Entries α} (hS : SndOnly S) {e e' : Env α} (he : ∀ k, A.envAt e k = A.envAt e' k) :
    (t : Ty) → A.interp S e t = A.interp S e' t
  | .int | .str | .bool | .span | .id | .point _ => rfl
  | .param k => he k
  | .list t => by simp only [interp, interp_env hS he t]
  | .bag t => by simp only [interp, interp_env hS he t]
  | .table k v => by simp only [interp, interp_env hS he k, interp_env hS he v]
  | .tuple ts => by simp only [interp, interps_env hS he ts]
  | .fn ps r => by simp only [interp, interps_env hS he ps, interp_env hS he r]
  | .adt n ts => hS n _ _ (interpArgs_env hS he ts)
  | .dsl k ts => by simp only [interp, interps_env hS he ts]; exact hdsl _ _ _ _
theorem interps_env {S : Entries α} (hS : SndOnly S) {e e' : Env α} (he : ∀ k, A.envAt e k = A.envAt e' k) :
    (ts : List Ty) → A.interps S e ts = A.interps S e' ts
  | [] => rfl
  | t :: ts => by simp only [interps, interp_env hS he t, interps_env hS he ts]
theorem interpArgs_env {S : Entries α} (hS : SndOnly S) {e e' : Env α} (he : ∀ k, A.envAt e k = A.envAt e' k) :
    (ts : List Ty) → (A.interpArgs S e ts).map Prod.snd = (A.interpArgs S e' ts).map Prod.snd
  | [] => rfl
  | t :: ts => by simp only [interpArgs, List.map_cons, interp_env hS he t, interpArgs_env hS he ts]
end

theorem interpVariants_env {S : Entries α} (hS : SndOnly S) {e e' : Env α} (he : ∀ k, A.envAt e k = A.envAt e' k) :
    (vs : List (Alt Ty)) → A.interpVariants S e vs = A.interpVariants S e' vs
  | [] => rfl
  | v :: vs => by simp only [interpVariants, interps_env hdsl hS he, interpVariants_env hS he vs]

theorem entry_env {S : Entries α} (hS : SndOnly S) (d : TypeDecl) {a b : List (Ty × α)}
    (hab : a.map Prod.snd = b.map Prod.snd) : A.entry S d a = A.entry S d b := by
  refine congrArg A.alts (interpVariants_env hdsl hS (fun k => ?_) _)
  simp only [envAt, List.getElem?_map.symm]
  rw [hab]

theorem sndOnly_withPrelude {S : Decls α} (hS : ∀ n, ∀ a b : List (Ty × α), a.map Prod.snd = b.map Prod.snd → S n a = S n b) :
    SndOnly (A.withPrelude S)
  | .prelude _, _, _, h => entry_env hdsl (fun
      | .prelude _, _, _, h => entry_env hdsl (fun _ _ _ _ => rfl) _ h
      | .declared _, _, _, _ => rfl) _ h
  | .declared n, a, b, h => hS n a b h

theorem sndOnly_declsFrom {S : Decls α} (hS : ∀ n, ∀ a b : List (Ty × α), a.map Prod.snd = b.map Prod.snd → S n a = S n b) :
    (ds : List Declaration) → ∀ n, ∀ a b : List (Ty × α), a.map Prod.snd = b.map Prod.snd →
      A.declsFrom S ds n a = A.declsFrom S ds n b
  | [] => hS
  | d :: ds => sndOnly_declsFrom (S := A.extend S d) (fun n a b h => by
      simp only [extend]
      split
      · exact entry_env hdsl (sndOnly_withPrelude hdsl hS) _ h
      · exact hS n a b h) ds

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

/-- Whether SMT-LIB's `=` on codes is Gleam's `==`: the code of a value is unique, so no bag or table (whose slots
can hold the same items in another order), no list (whose free slots can sit anywhere and hold anything) and nothing
without a term. -/
def Ty.eqableAlg : TyAlg Bool where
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
  alts vs := vs.all (·.all _root_.id)

/-- Whether values of the type have a wire encoding: no function, parameter or `tazuna` type. A declared type's variant
names and field keys are distinct by the table (`TypeTable.distinct`). -/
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
  alts vs := vs.all (·.all _root_.id)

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
  alts vs := if vs.length = 1 then vs.all (·.all _root_.id) else vs.all (·.isEmpty)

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
  alts vs := (vs.all (·.all (·.1)), vs.all (·.all (·.2)))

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
  alts vs := vs.all (·.all _root_.id)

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
  alts vs := 1 + (vs.map (·.sum)).sum

end Tazuna.Ir
