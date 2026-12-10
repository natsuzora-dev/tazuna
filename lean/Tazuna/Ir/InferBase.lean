import Tazuna.Ir.Resolve
import Tazuna.Ir.Table
import Tazuna.Ir.TypedTy
import Tazuna.Ir.UnifyWf
import Tazuna.Ir.TyWf

/-! Inference's state and its steps. Each step takes the state and returns the state after with a proof that its
substitution refines the one before, so what a step proved of the types it settled (`Holds`) still holds after every
later step. -/

namespace Tazuna.Ir.Infer

open Surface (SurfaceTy At)
open Elab (E Failure Placed Sig)
open Unify (ITy Head Subst Ext)
open Typed (Sc)

/-- How inference may apply each head: a name at as many arguments as it takes as a type, and a type variable only
if it is one of the function's own. -/
def Wp (T : List TypeDecl) (rigid : List String) : Head → Nat → Prop
  | .con n, k => Elab.conArity T n = some k
  | .var n, _ => n ∈ rigid
  | .fn, _ | .tuple, _ => True

variable {P : Head → Nat → Prop}

/-- Inference's state: the next fresh variable, and the substitution so far, whose bindings `P` allows. -/
structure St (P : Head → Nat → Prop) where
  next : Nat
  sub : Subst
  wf : sub.Wf P

def St.empty : St P := ⟨0, Subst.empty, Unify.Subst.wf_empty⟩

/-- A step from `s`: the state after, whose substitution refines `s`'s, and a value read in it. -/
structure Out (s : St P) (α : St P → Type) where
  st : St P
  ext : Ext s.sub st.sub
  val : α st

abbrev IM (s : St P) (α : St P → Type) := Except Failure (Out s α)

def fail {α} (pos : At) (msg : String) : Except Failure α := throw ⟨some pos, msg, .converterBug⟩

def refuse {α} (k : Restricted) (pos : At) (msg : String) (h : k.byEngine = true := by decide) : Except Failure α :=
  throw ⟨some pos, msg, .restricted k h⟩

def con (n : String) (args : List ITy) : ITy := .app (.con n) args
def fnT (ps : List ITy) (r : ITy) : ITy := .app .fn (r :: ps)
def rigid (n : String) : ITy := .app (.var n) []
def intT : ITy := con "Int" []
def strT : ITy := con "String" []
def boolT : ITy := con "Bool" []

mutual
/-- The type inference settled on: an inference variable nothing bound is `Nil`. -/
def settled : ITy → SurfaceTy
  | .mvar _ => .con "Nil" []
  | .app (.con n) args => .con n (settleds args)
  | .app .fn (r :: ps) => .fn (settleds ps) (settled r)
  | .app .fn [] => .tuple []
  | .app .tuple ts => .tuple (settleds ts)
  | .app (.var n) _ => .var n
def settleds : List ITy → List SurfaceTy
  | [] => []
  | t :: ts => settled t :: settleds ts
end

theorem settleds_eq : (ts : List ITy) → settleds ts = ts.map settled
  | [] => rfl
  | t :: ts => by simp [settleds, settleds_eq ts]

theorem applys_eq (σ : List (Nat × ITy)) : (ts : List ITy) → ITy.applys σ ts = ts.map (ITy.apply σ)
  | [] => rfl
  | t :: ts => by simp [ITy.applys, applys_eq σ ts]

/-- A type as the substitution `σ` settles it. -/
def Sg (σ : List (Nat × ITy)) (t : ITy) : SurfaceTy := settled (t.apply σ)

@[simp] theorem Sg_con {σ : List (Nat × ITy)} {n : String} {args : List ITy} :
    Sg σ (con n args) = .con n (args.map (Sg σ)) := by
  simp [Sg, con, ITy.apply, settled, settleds_eq, applys_eq, Function.comp_def]

@[simp] theorem Sg_fnT {σ : List (Nat × ITy)} {ps : List ITy} {r : ITy} :
    Sg σ (fnT ps r) = .fn (ps.map (Sg σ)) (Sg σ r) := by
  simp [Sg, fnT, ITy.apply, settled, settleds_eq, applys_eq, Function.comp_def]

@[simp] theorem Sg_tuple {σ : List (Nat × ITy)} {ts : List ITy} : Sg σ (.app .tuple ts) = .tuple (ts.map (Sg σ)) := by
  simp [Sg, ITy.apply, settled, settleds_eq, applys_eq, Function.comp_def]

@[simp] theorem Sg_rigid {σ : List (Nat × ITy)} {n : String} : Sg σ (rigid n) = .var n := by
  simp [Sg, rigid, ITy.apply, ITy.applys, settled]

/-- The scope as the substitution `σ` settles it. -/
def scS (σ : List (Nat × ITy)) (sc : List (String × ITy)) : Sc := sc.map fun p => (p.1, Sg σ p.2)

@[simp] theorem scS_append {σ : List (Nat × ITy)} {a b : List (String × ITy)} : scS σ (a ++ b) = scS σ a ++ scS σ b := by
  simp [scS]

@[simp] theorem scS_cons {σ : List (Nat × ITy)} {p : String × ITy} {sc : List (String × ITy)} :
    scS σ (p :: sc) = (p.1, Sg σ p.2) :: scS σ sc := rfl

@[simp] theorem scS_nil {σ : List (Nat × ITy)} : scS σ [] = [] := rfl

theorem lookup_scS {σ : List (Nat × ITy)} {n : String} : (sc : List (String × ITy)) →
    (scS σ sc).lookup n = (sc.lookup n).map (Sg σ)
  | [] => rfl
  | (m, t) :: sc => by
    simp only [scS_cons, List.lookup]
    split <;> simp_all [lookup_scS sc]

/-- `P` of every refinement of `s`. -/
def Holds (s : Subst) (P : List (Nat × ITy) → Prop) : Prop := ∀ s' : Subst, Ext s s' → P s'.pairs

theorem Holds.mono {a b : Subst} {P : List (Nat × ITy) → Prop} (h : Holds a P) (e : Ext a b) : Holds b P :=
  fun s' e' => h s' (e.trans e')



theorem Holds.all {s : Subst} (P : List (Nat × ITy) → Prop) (h : ∀ σ, P σ) : Holds s P := fun s' _ => h s'.pairs

/-- What the substitution already resolved, every refinement settles alike. -/
theorem holds_prune (s : Subst) (t : ITy) : Holds s fun σ => Sg σ (t.apply s.pairs) = Sg σ t :=
  fun _ e => by simp only [Sg]; rw [e t]

def fresh (s : St P) : Out s fun _ => ITy := ⟨{ s with next := s.next + 1 }, Unify.Ext.refl _, .mvar s.next⟩

def freshMany : (n : Nat) → (s : St P) → Out s fun _ => {ts : List ITy // ts.length = n}
  | 0, s => ⟨s, Unify.Ext.refl _, ⟨[], rfl⟩⟩
  | n + 1, s =>
    let ⟨s1, e1, t⟩ := fresh s
    let ⟨s2, e2, ⟨ts, h⟩⟩ := freshMany n s1
    ⟨s2, e1.trans e2, ⟨t :: ts, by simp [h]⟩⟩

def showSurface : SurfaceTy → String
  | .con n args => applied n (args.attach.map fun ⟨a, _⟩ => showSurface a)
  | .fn ps r => "fn(" ++ ", ".intercalate (ps.attach.map fun ⟨p, _⟩ => showSurface p) ++ ") -> " ++ showSurface r
  | .tuple ts => "#(" ++ ", ".intercalate (ts.attach.map fun ⟨t, _⟩ => showSurface t) ++ ")"
  | .var n => n
  | .hole h => h

def shown (s : St P) (t : ITy) : String := showSurface (settled (t.apply s.sub.pairs))

/-- `want` and `got` made one type: every refinement settles them alike. -/
def unifyAt (pos : At) (want got : ITy) (hw : want.Wf P) (hg : got.Wf P) (s : St P) :
    IM s fun s' => PLift (Holds s'.sub fun σ => Sg σ want = Sg σ got) :=
  match h : Unify.unify s.sub want got with
  | some s1 => pure ⟨⟨s.next, s1, Unify.unify_wf h s.wf hw hg⟩, (Unify.unify_sound h).1,
      ⟨fun _ e => congrArg settled (e.eq (Unify.unify_sound h).2)⟩⟩
  | none => fail pos s!"expected {shown s want}, found {shown s got}"

mutual
/-- A source type: each type variable as `v` gives it, a fresh variable where `v` gives none, and each hole fresh. -/
def ofSurface (v : String → Option ITy) : SurfaceTy → (s : St P) → Out s fun _ => ITy
  | .hole _, s => fresh s
  | .var n, s => match v n with
    | some t => ⟨s, Unify.Ext.refl _, t⟩
    | none => fresh s
  | .con n args, s => let ⟨s1, e1, ts⟩ := ofSurfaces v args s; ⟨s1, e1, con n ts⟩
  | .fn ps r, s =>
    let ⟨s1, e1, ts⟩ := ofSurfaces v ps s
    let ⟨s2, e2, u⟩ := ofSurface v r s1
    ⟨s2, e1.trans e2, fnT ts u⟩
  | .tuple ts, s => let ⟨s1, e1, us⟩ := ofSurfaces v ts s; ⟨s1, e1, .app .tuple us⟩
def ofSurfaces (v : String → Option ITy) : List SurfaceTy → (s : St P) → Out s fun _ => List ITy
  | [], s => ⟨s, Unify.Ext.refl _, []⟩
  | a :: as, s =>
    let ⟨s1, e1, t⟩ := ofSurface v a s
    let ⟨s2, e2, ts⟩ := ofSurfaces v as s1
    ⟨s2, e1.trans e2, t :: ts⟩
end

/-- A type the IR writes, read where the IR is: each name names a type at as many arguments as it takes, and a hole
stands only where `holes` allows one. -/
def checkWritten (T : List TypeDecl) (holes : Bool) (pos : At) (a : SurfaceTy) :
    Except Failure (PLift (Elab.writtenTyError T holes a = none)) :=
  match Elab.writtenTyError T holes a with
  | some m => fail pos m
  | none => pure ⟨rfl⟩

/-- A source annotation: a type variable in `rigid` is the function's own; another, and a hole, is fresh. -/
def annotation (rigidVars : List String) : SurfaceTy → (s : St P) → Out s fun _ => ITy :=
  ofSurface fun n => if rigidVars.contains n then some (rigid n) else none

/-- A type the source writes with only the function's own type variables. -/
def ofRigid : SurfaceTy → (s : St P) → Out s fun _ => ITy := ofSurface fun n => some (rigid n)

/-- A signature's type with its type variables replaced. -/
def instantiate (by_ : List (String × ITy)) : SurfaceTy → (s : St P) → Out s fun _ => ITy :=
  ofSurface fun n => some (match by_.lookup n with
    | some t => t
    | none => rigid n)

theorem lookup_map_snd {β γ : Type} {f : β → γ} {n : String} : (l : List (String × β)) →
    (l.map fun p => (p.1, f p.2)).lookup n = (l.lookup n).map f
  | [] => rfl
  | (m, b) :: l => by
    simp only [List.map_cons, List.lookup]
    split <;> simp_all [lookup_map_snd l]

mutual
theorem instantiate_inst (by_ : List (String × ITy)) (σ : List (Nat × ITy)) : (ty : SurfaceTy) → (s : St P) →
    Typed.InstOf (by_.map fun p => (p.1, Sg σ p.2)) ty (Sg σ (ofSurface (fun n => some (match by_.lookup n with
      | some t => t
      | none => rigid n)) ty s).val)
  | .hole _, _ => trivial
  | .var n, s => by
    simp only [ofSurface, Typed.InstOf, lookup_map_snd]
    cases by_.lookup n <;> simp
  | .con n args, s => by
    simp only [ofSurface, Typed.InstOf, Sg_con]
    exact ⟨_, rfl, instantiates_inst by_ σ args s⟩
  | .fn ps r, s => by
    simp only [ofSurface, Typed.InstOf, Sg_fnT]
    exact ⟨_, _, rfl, instantiates_inst by_ σ ps s, instantiate_inst by_ σ r _⟩
  | .tuple ts, s => by
    simp only [ofSurface, Typed.InstOf, Sg_tuple]
    exact ⟨_, rfl, instantiates_inst by_ σ ts s⟩
theorem instantiates_inst (by_ : List (String × ITy)) (σ : List (Nat × ITy)) : (tys : List SurfaceTy) → (s : St P) →
    Typed.InstOfs (by_.map fun p => (p.1, Sg σ p.2)) tys ((ofSurfaces (fun n => some (match by_.lookup n with
      | some t => t
      | none => rigid n)) tys s).val.map (Sg σ))
  | [], _ => trivial
  | a :: as, s => by
    simp only [ofSurfaces, List.map_cons, Typed.InstOfs]
    exact ⟨instantiate_inst by_ σ a s, instantiates_inst by_ σ as _⟩
end

theorem length_ofSurfaces (v : String → Option ITy) : (tys : List SurfaceTy) → (s : St P) →
    (ofSurfaces v tys s).val.length = tys.length
  | [], _ => rfl
  | a :: as, s => by simp [ofSurfaces, length_ofSurfaces v as]

mutual
/-- A source type without holes, read with only the function's own type variables, settles to itself. -/
theorem settled_ofRigid (σ : List (Nat × ITy)) : (ty : SurfaceTy) → (s : St P) → ty.holeFree = true →
    Sg σ (ofSurface (fun n => some (rigid n)) ty s).val = ty
  | .hole _, _, h => by simp [SurfaceTy.holeFree] at h
  | .var n, _, _ => by simp [ofSurface]
  | .con n args, s, h => by
    simp only [ofSurface, Sg_con]
    rw [settleds_ofRigid σ args s (by simpa [SurfaceTy.holeFree] using h)]
  | .fn ps r, s, h => by
    simp only [SurfaceTy.holeFree, Bool.and_eq_true] at h
    simp only [ofSurface, Sg_fnT]
    rw [settleds_ofRigid σ ps s h.1, settled_ofRigid σ r _ h.2]
  | .tuple ts, s, h => by
    simp only [ofSurface, Sg_tuple]
    rw [settleds_ofRigid σ ts s (by simpa [SurfaceTy.holeFree] using h)]
theorem settleds_ofRigid (σ : List (Nat × ITy)) : (tys : List SurfaceTy) → (s : St P) →
    SurfaceTy.holeFrees tys = true → (ofSurfaces (fun n => some (rigid n)) tys s).val.map (Sg σ) = tys
  | [], _, _ => rfl
  | a :: as, s, h => by
    simp only [SurfaceTy.holeFrees, Bool.and_eq_true] at h
    simp only [ofSurfaces, List.map_cons]
    rw [settled_ofRigid σ a s h.1, settleds_ofRigid σ as _ h.2]
end

theorem wf_fresh {Q : Head → Nat → Prop} (s : St P) : (fresh s).val.Wf Q := trivial

theorem wfs_freshMany {Q : Head → Nat → Prop} : (n : Nat) → (s : St P) → ∀ t ∈ (freshMany n s).val.1, t.Wf Q
  | 0, _ => fun _ h => nomatch h
  | n + 1, s => fun t ht => by
    simp only [freshMany, fresh, List.mem_cons] at ht
    rcases ht with rfl | ht
    · trivial
    · exact wfs_freshMany n _ t ht

section Wf
variable {T : List TypeDecl} {rg : List String}

theorem wf_rigid {n : String} (h : n ∈ rg) : (rigid n).Wf (Wp T rg) := ⟨h, trivial⟩

mutual
theorem wf_ofSurface {v : String → Option ITy} {V : String → Prop} {holes : Bool}
    (hv : ∀ n t, V n → v n = some t → t.Wf (Wp T rg)) :
    (ty : SurfaceTy) → (s : St P) → Elab.WfTy T V holes ty → (ofSurface v ty s).val.Wf (Wp T rg)
  | .hole _, _, _ => trivial
  | .var n, s, h => by
    simp only [ofSurface]
    split
    · rename_i t ht; exact hv n t h ht
    · trivial
  | .con n args, s, ⟨ha, hs⟩ => ⟨by show _ = _; rw [length_ofSurfaces]; exact ha, wfs_ofSurfaces hv args s hs⟩
  | .fn ps r, s, ⟨hp, hr⟩ => ⟨trivial, wf_ofSurface hv r _ hr, wfs_ofSurfaces hv ps s hp⟩
  | .tuple ts, s, h => ⟨trivial, wfs_ofSurfaces hv ts s h⟩
theorem wfs_ofSurfaces {v : String → Option ITy} {V : String → Prop} {holes : Bool}
    (hv : ∀ n t, V n → v n = some t → t.Wf (Wp T rg)) :
    (tys : List SurfaceTy) → (s : St P) → Elab.WfTys T V holes tys → ITy.Wfs (Wp T rg) (ofSurfaces v tys s).val
  | [], _, _ => trivial
  | a :: as, s, ⟨h, hs⟩ => ⟨wf_ofSurface hv a s h, wfs_ofSurfaces hv as _ hs⟩
end

/-- An annotation's type variable is the function's own or fresh. -/
theorem wf_annotation {V : String → Prop} {holes : Bool} {a : SurfaceTy} (s : St P) (h : Elab.WfTy T V holes a) :
    (annotation rg a s).val.Wf (Wp T rg) :=
  wf_ofSurface (fun n t _ hn => by
    by_cases hc : rg.contains n = true
    · simp only [hc, ite_true, Option.some.injEq] at hn; subst hn; exact wf_rigid (by simpa using hc)
    · simp only [hc, Bool.false_eq_true, ite_false, reduceCtorEq] at hn) a s h

theorem wf_ofRigid {holes : Bool} {a : SurfaceTy} (s : St P) (h : Elab.WfTy T (· ∈ rg) holes a) :
    (ofRigid a s).val.Wf (Wp T rg) :=
  wf_ofSurface (fun n t hn ht => by simp only [Option.some.injEq] at ht; subst ht; exact wf_rigid hn) a s h

theorem lookup_zip_mem {β : Type} {n : String} : (l : List String) → (m : List β) → n ∈ l → l.length = m.length →
    ∃ t ∈ m, (l.zip m).lookup n = some t
  | x :: l, y :: m, hn, hl => by
    by_cases hx : n = x
    · subst hx; exact ⟨y, List.mem_cons_self, by simp⟩
    · obtain ⟨t, ht, he⟩ := lookup_zip_mem l m (by simpa [hx] using hn) (by simpa using hl)
      exact ⟨t, List.mem_cons_of_mem _ ht, by simp [List.lookup, show (n == x) = false by simpa using hx, he]⟩

/-- A signature's type instantiated at well-formed types, one per type variable. -/
theorem wf_instantiate {tvars : List String} {ts : List ITy} (hl : tvars.length = ts.length)
    (hts : ∀ t ∈ ts, t.Wf (Wp T rg)) {holes : Bool} {ty : SurfaceTy} (s : St P)
    (h : Elab.WfTy T (· ∈ tvars) holes ty) : (instantiate (tvars.zip ts) ty s).val.Wf (Wp T rg) :=
  wf_ofSurface (fun n t hn ht => by
    obtain ⟨u, hu, he⟩ := lookup_zip_mem tvars ts hn hl
    simp only [he, Option.some.injEq] at ht
    subst ht; exact hts u hu) ty s h

mutual
/-- A well-formed type settles to a well-formed type without holes: an unbound variable is `Nil`. -/
theorem settled_wf (hT : TableOk T) : (t : ITy) → t.Wf (Wp T rg) → Elab.WfTy T (· ∈ rg) false (settled t)
  | .mvar _, _ => ⟨Elab.conArity_nil hT, trivial⟩
  | .app (.con _) args, ⟨ha, hs⟩ => ⟨by rw [settleds_eq, List.length_map]; exact ha, settleds_wf hT args hs⟩
  | .app .fn (r :: ps), ⟨_, hr, hs⟩ => ⟨settleds_wf hT ps hs, settled_wf hT r hr⟩
  | .app .fn [], _ => trivial
  | .app .tuple ts, ⟨_, hs⟩ => settleds_wf hT ts hs
  | .app (.var _) _, ⟨hn, _⟩ => hn
theorem settleds_wf (hT : TableOk T) : (ts : List ITy) → ITy.Wfs (Wp T rg) ts →
    Elab.WfTys T (· ∈ rg) false (settleds ts)
  | [], _ => trivial
  | t :: ts, ⟨h, hs⟩ => ⟨settled_wf hT t h, settleds_wf hT ts hs⟩
end

/-- A well-formed type settles, under well-formed bindings, to a well-formed type without holes. -/
theorem wf_Sg (hT : TableOk T) {σ : List (Nat × ITy)} (hσ : ∀ p ∈ σ, p.2.Wf (Wp T rg)) {t : ITy}
    (ht : t.Wf (Wp T rg)) : Elab.WfTy T (· ∈ rg) false (Sg σ t) :=
  settled_wf hT _ (Unify.wf_apply hσ t ht)

end Wf

end Tazuna.Ir.Infer
