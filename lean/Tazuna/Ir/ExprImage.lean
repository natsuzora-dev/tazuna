import Tazuna.Image
import Tazuna.Ir.Cut

/-! A definition written so that no two are written the same. -/

namespace Tazuna.Ir

open Tazuna.Trace CanonicalWire

instance : Image PreludeTy := .by_ (·.ctorIdx) fun a b h => by rw [← PreludeTy.ofNat_ctorIdx a, h, PreludeTy.ofNat_ctorIdx b]
instance : Image TimeUnit := .by_ (·.ctorIdx) fun a b h => by rw [← TimeUnit.ofNat_ctorIdx a, h, TimeUnit.ofNat_ctorIdx b]
instance : Image Dsl := .by_ (·.ctorIdx) fun a b h => by rw [← Dsl.ofNat_ctorIdx a, h, Dsl.ofNat_ctorIdx b]
instance : Image Prim := .by_ (·.ctorIdx) fun a b h => by rw [← Prim.ofNat_ctorIdx a, h, Prim.ofNat_ctorIdx b]
instance : Image DeclaredName := .by_ (·.text) fun _ _ => DeclaredName.text_inj
instance : Image HandleName := .by_ (fun h => (h.module, h.name)) fun a b h => by cases a; cases b; cases h; rfl

instance : Image TypeName where
  image
    | .prelude p => node 0 [image p]
    | .declared n => node 1 [image n]
  inj {a b} h := by
    cases a <;> cases b <;> simp only [node_inj, List.cons.injEq, and_true, true_and, Nat.reduceEqDiff, false_and] at h <;>
      rw [Image.inj h]

instance : (p : Prim) → Image p.Lit := fun p => by cases p <;> exact inferInstance

instance : Image DefinitionName where
  image
    | .type n => node 0 [image n]
    | .value n => node 1 [image n]
  inj {a b} h := by
    cases a <;> cases b <;> simp only [node_inj, List.cons.injEq, and_true, true_and, Nat.reduceEqDiff, false_and] at h <;>
      rw [Image.inj h]

instance : Image NodeId := .by_ (·.index) fun _ _ h => congrArg NodeId.mk h
instance : Image NodeRef := .by_ (fun r => (r.definition, r.node)) fun a b h => by cases a; cases b; cases h; rfl

mutual
def Ty.image : Ty → CanonicalWire
  | .int => node 0 []
  | .str => node 1 []
  | .bool => node 2 []
  | .span => node 3 []
  | .id => node 4 []
  | .list t => node 5 [Ty.image t]
  | .bag t => node 6 [Ty.image t]
  | .table k w => node 7 [Ty.image k, Ty.image w]
  | .tuple ts => node 8 (Ty.images ts)
  | .fn ps r => node 9 (Ty.image r :: Ty.images ps)
  | .adt i a => node 10 (Image.image i :: Ty.images a)
  | .dsl k a => node 11 (Image.image k :: Ty.images a)
  | .param k => node 12 [Image.image k]
  | .point u => node 13 [Image.image u]
def Ty.images : List Ty → List CanonicalWire
  | [] => []
  | t :: ts => Ty.image t :: Ty.images ts
end

mutual
theorem Ty.image_inj : (t u : Ty) → t.image = u.image → t = u := by
  intro t u h
  cases t <;> cases u <;> simp only [Ty.image, node_inj, List.cons.injEq, and_true, true_and, Nat.reduceEqDiff, false_and, reduceCtorEq] at h <;>
    first
    | rfl
    | rw [Ty.image_inj _ _ h]
    | rw [Ty.image_inj _ _ h.1, Ty.image_inj _ _ h.2]
    | rw [Ty.images_inj _ _ h]
    | rw [Ty.image_inj _ _ h.1, Ty.images_inj _ _ h.2]
    | rw [Image.inj h.1, Ty.images_inj _ _ h.2]
    | rw [Image.inj h]
theorem Ty.images_inj : (ts us : List Ty) → Ty.images ts = Ty.images us → ts = us
  | [], [], _ => rfl
  | t :: ts, u :: us, h => by
    have h := List.cons.inj h
    rw [Ty.image_inj t u h.1, Ty.images_inj ts us h.2]
end

instance : Image Ty := ⟨Ty.image, Ty.image_inj _ _⟩

def Var.image {Γ : List Ty} {t : Ty} (v : Var Γ t) : CanonicalWire := Image.image v.idx

theorem Var.image_inj : {Γ : List Ty} → {t u : Ty} → (v : Var Γ t) → (w : Var Γ u) → v.image = w.image →
    (⟨t, v⟩ : (t : Ty) × Var Γ t) = ⟨u, w⟩
  | _, _, _, .here, .here, _ => rfl
  | _, _, _, .there v, .there w, h => by
    have h := Image.inj h
    simp only [Var.idx, Nat.add_right_cancel_iff] at h
    cases Var.image_inj v w (by rw [Var.image, h, Var.image]); rfl
  | _, _, _, .here, .there _, h | _, _, _, .there _, .here, h => by
    have h := Image.inj h
    simp [Var.idx] at h

section
variable {T : TypeTable}

def BinOp.image {a b c : Ty} : BinOp T a b c → CanonicalWire
  | .add => node 0 []
  | .sub => node 1 []
  | .mul => node 2 []
  | .div => node 3 []
  | .mod => node 4 []
  | .lt => node 5 []
  | .le => node 6 []
  | .gt => node 7 []
  | .ge => node 8 []
  | .and => node 9 []
  | .or => node 10 []
  | .concat => node 11 []
  | @BinOp.eq _ t _ => node 12 [Ty.image t]
  | @BinOp.ne _ t _ => node 13 [Ty.image t]

theorem BinOp.image_inj {a b c a' b' c' : Ty} (o : BinOp T a b c) (o' : BinOp T a' b' c') (h : o.image = o'.image) :
    (⟨a, b, c, o⟩ : (a : Ty) × (b : Ty) × (c : Ty) × BinOp T a b c) = ⟨a', b', c', o'⟩ := by
  cases o <;> cases o' <;> simp only [BinOp.image, node_inj, List.cons.injEq, and_true, true_and, Nat.reduceEqDiff, false_and, reduceCtorEq] at h <;>
    first
    | rfl
    | cases Ty.image_inj _ _ h; rfl

mutual
def Pat.image {t : Ty} {Δ : List Ty} : Pat T t Δ → CanonicalWire
  | .wild => node 0 []
  | .bind => node 1 []
  | .int n => node 2 [Image.image n]
  | .str s => node 3 [Image.image s]
  | .bool b => node 4 [Image.image b]
  | .tuple ps => node 5 (Pats.image ps)
  | .ctor v ps => node 6 (Image.image v.val :: Pats.image ps)
  | .as p => node 7 [Pat.image p]
def Pats.image {ts Δ : List Ty} : Pats T ts Δ → List CanonicalWire
  | .nil => []
  | .cons p ps => Pat.image p :: Pats.image ps
end

def Pat.tag {t : Ty} {Δ : List Ty} : Pat T t Δ → Nat
  | .wild => 0
  | .bind => 1
  | .int _ => 2
  | .str _ => 3
  | .bool _ => 4
  | .tuple _ => 5
  | .ctor .. => 6
  | .as _ => 7

theorem Pat.tag_eq {t u : Ty} {Δ Δ' : List Ty} {p : Pat T t Δ} {q : Pat T u Δ'} (h : p.image = q.image) : p.tag = q.tag := by
  have e {t : Ty} {Δ : List Ty} (p : Pat T t Δ) : ∃ ks, p.image = node p.tag ks := by cases p <;> exact ⟨_, by rw [Pat.image]; rfl⟩
  obtain ⟨_, h1⟩ := e p
  obtain ⟨_, h2⟩ := e q
  exact (node_inj.1 (h1.symm.trans (h.trans h2))).1

mutual
theorem Pat.image_inj : {t : Ty} → {Δ Δ' : List Ty} → (p : Pat T t Δ) → (q : Pat T t Δ') → p.image = q.image →
    (⟨Δ, p⟩ : (Δ : List Ty) × Pat T t Δ) = ⟨Δ', q⟩
  | _, _, _, .wild, q, h => by cases q with
    | wild => rfl
    | _ => exact nomatch Pat.tag_eq h
  | _, _, _, .bind, q, h => by cases q with
    | bind => rfl
    | _ => exact nomatch Pat.tag_eq h
  | _, _, _, .int n, q, h => by cases q with
    | int => simp only [Pat.image, kids_inj, List.cons.injEq, and_true] at h; rw [Image.inj h]
    | _ => exact nomatch Pat.tag_eq h
  | _, _, _, .str n, q, h => by cases q with
    | str => simp only [Pat.image, kids_inj, List.cons.injEq, and_true] at h; rw [Image.inj h]
    | _ => exact nomatch Pat.tag_eq h
  | _, _, _, .bool n, q, h => by cases q with
    | bool => simp only [Pat.image, kids_inj, List.cons.injEq, and_true] at h; rw [Image.inj h]
    | _ => exact nomatch Pat.tag_eq h
  | _, _, _, .tuple ps, q, h => by cases q with
    | tuple qs => simp only [Pat.image, kids_inj] at h; cases Pats.image_inj ps qs h; rfl
    | _ => exact nomatch Pat.tag_eq h
  | _, _, _, .ctor v ps, q, h => by cases q with
    | ctor w qs =>
      simp only [Pat.image, kids_inj, List.cons.injEq] at h
      obtain rfl := Fin.ext (Image.inj h.1)
      cases Pats.image_inj ps qs h.2; rfl
    | _ => exact nomatch Pat.tag_eq h
  | _, _, _, .as p, q, h => by cases q with
    | as q => simp only [Pat.image, kids_inj, List.cons.injEq, and_true] at h; cases Pat.image_inj p q h; rfl
    | _ => exact nomatch Pat.tag_eq h
theorem Pats.image_inj : {ts Δ Δ' : List Ty} → (ps : Pats T ts Δ) → (qs : Pats T ts Δ') → ps.image = qs.image →
    (⟨Δ, ps⟩ : (Δ : List Ty) × Pats T ts Δ) = ⟨Δ', qs⟩
  | _, _, _, .nil, .nil, _ => rfl
  | _, _, _, .cons p ps, .cons q qs, h => by
    have h := List.cons.inj h
    cases Pat.image_inj p q h.1
    cases Pats.image_inj ps qs h.2
    rfl
end

/-- What is written of the names and the references in an expression. -/
structure NameImage (Gl : Ty → Type) (S : List Ty → Ty → Type) (R : Type) where
  global : (t : Ty) → Gl t → CanonicalWire
  site : (Γ : List Ty) → (t : Ty) → S Γ t → CanonicalWire
  ref : R → CanonicalWire

section
variable {Gl : Ty → Type} {S : List Ty → Ty → Type} {R : Type} (N : NameImage Gl S R)

mutual
/-- Each type is written that the parts do not give. -/
def ExprAt.image {Γ : List Ty} {t : Ty} : ExprAt T Gl S R Γ t → CanonicalWire
  | .int n => node 0 [Image.image n]
  | .str s => node 1 [Image.image s]
  | .bool b => node 2 [Image.image b]
  | .var v => node 3 [v.image]
  | .global g => node 4 [N.global _ g]
  | @ExprAt.ctor _ _ _ _ _ i args v es r => node 5 (N.ref r :: Ty.image (.adt i args) :: Image.image v.val :: ExprsAt.image es)
  | @ExprAt.field _ _ _ _ _ _ _ ft l k _ e r => node 6 [N.ref r, Ty.image ft, Image.image l, Image.image k, ExprAt.image e]
  | .index e k r => node 7 [N.ref r, ExprAt.image e, Image.image k.val]
  | .update _ e p r => node 8 (N.ref r :: ExprAt.image e :: PatchAt.image p)
  | .call f args => node 9 (ExprAt.image f :: ExprsAt.image args)
  | @ExprAt.lam _ _ _ _ _ ps _ body => node 10 (ExprAt.image body :: Ty.images ps)
  | .let_ e body => node 11 [ExprAt.image e, ExprAt.image body]
  | @ExprAt.case _ _ _ _ _ _ u _ e cs _ r => node 12 (N.ref r :: Ty.image u :: ExprAt.image e :: ClausesAt.image cs)
  | @ExprAt.list _ _ _ _ _ u items r => node 13 (N.ref r :: Ty.image u :: ItemsAt.image items)
  | .tuple es r => node 14 (N.ref r :: ExprsAt.image es)
  | .bin op a b r => node 15 [N.ref r, op.image, ExprAt.image a, ExprAt.image b]
  | .not e => node 16 [ExprAt.image e]
  | .neg e => node 17 [ExprAt.image e]
  | .prim p args _ m => node 18 (Image.image p :: Image.image m.lit :: N.ref m.ref :: Ty.images args)
  | .close s env _ => node 19 (N.site _ _ s :: ExprsAt.image env)
  | .closeRequest s env _ _ => node 20 (N.site _ _ s :: ExprsAt.image env)
def ExprsAt.image {Γ ts : List Ty} : ExprsAt T Gl S R Γ ts → List CanonicalWire
  | .nil => []
  | .cons e es => ExprAt.image e :: ExprsAt.image es
def ItemsAt.image {Γ : List Ty} {t : Ty} : ItemsAt T Gl S R Γ t → List CanonicalWire
  | .nil => []
  | .cons e es => ExprAt.image e :: ItemsAt.image es
def PatchAt.image {Γ ts : List Ty} : PatchAt T Gl S R Γ ts → List CanonicalWire
  | .nil => []
  | .keep rest => node 0 [] :: PatchAt.image rest
  | .set e rest => node 1 [ExprAt.image e] :: PatchAt.image rest
def ClausesAt.image {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : ClausesAt T Gl S R Γ t r sh ne → List CanonicalWire
  | .nil => []
  | .cons p body rest => node 0 [p.image, ExprAt.image body] :: ClausesAt.image rest
  | .guarded p g body rest => node 1 [p.image, ExprAt.image g, ExprAt.image body] :: ClausesAt.image rest
end

def ExprAt.tag {Γ : List Ty} {t : Ty} : ExprAt T Gl S R Γ t → Nat
  | .int _ => 0
  | .str _ => 1
  | .bool _ => 2
  | .var _ => 3
  | .global _ => 4
  | .ctor .. => 5
  | .field .. => 6
  | .index .. => 7
  | .update .. => 8
  | .call .. => 9
  | .lam _ => 10
  | .let_ .. => 11
  | .case .. => 12
  | .list .. => 13
  | .tuple .. => 14
  | .bin .. => 15
  | .not _ => 16
  | .neg _ => 17
  | .prim .. => 18
  | .close .. => 19
  | .closeRequest .. => 20

theorem ExprAt.tag_eq {Γ Δ : List Ty} {t u : Ty} {e : ExprAt T Gl S R Γ t} {e' : ExprAt T Gl S R Δ u}
    (h : e.image N = e'.image N) : e.tag = e'.tag := by
  have k {Γ : List Ty} {t : Ty} (e : ExprAt T Gl S R Γ t) : ∃ ks, e.image N = node e.tag ks := by
    cases e <;> exact ⟨_, by rw [ExprAt.image]; rfl⟩
  obtain ⟨_, h1⟩ := k e
  obtain ⟨_, h2⟩ := k e'
  exact (node_inj.1 (h1.symm.trans (h.trans h2))).1

/-- What is written of a name or a reference gives it, with its type. -/
structure NameImage.Inj : Prop where
  global : ∀ {t u : Ty} (g : Gl t) (g' : Gl u), N.global t g = N.global u g' → (⟨t, g⟩ : (t : Ty) × Gl t) = ⟨u, g'⟩
  site : ∀ {Γ Δ : List Ty} {t u : Ty} (s : S Γ t) (s' : S Δ u), N.site Γ t s = N.site Δ u s' →
    (⟨Γ, t, s⟩ : (Γ : List Ty) × (t : Ty) × S Γ t) = ⟨Δ, u, s'⟩
  ref : ∀ r r', N.ref r = N.ref r' → r = r'

section
/-- What is written as the expression is, is it. -/
abbrev ExprAt.Inj {Γ : List Ty} {t : Ty} (e : ExprAt T Gl S R Γ t) : Prop := ∀ {u : Ty} (e' : ExprAt T Gl S R Γ u),
  e.image N = e'.image N → (⟨t, e⟩ : (t : Ty) × ExprAt T Gl S R Γ t) = ⟨u, e'⟩

abbrev ExprsAt.Inj {Γ ts : List Ty} (es : ExprsAt T Gl S R Γ ts) : Prop := ∀ {us : List Ty} (es' : ExprsAt T Gl S R Γ us),
  es.image N = es'.image N → (⟨ts, es⟩ : (ts : List Ty) × ExprsAt T Gl S R Γ ts) = ⟨us, es'⟩

abbrev ItemsAt.Inj {Γ : List Ty} {t : Ty} (es : ItemsAt T Gl S R Γ t) : Prop := ∀ es' : ItemsAt T Gl S R Γ t,
  es.image N = es'.image N → es = es'

abbrev PatchAt.Inj {Γ ts : List Ty} (p : PatchAt T Gl S R Γ ts) : Prop := ∀ p' : PatchAt T Gl S R Γ ts,
  p.image N = p'.image N → p = p'

abbrev ClausesAt.Inj {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (cs : ClausesAt T Gl S R Γ t r sh ne) : Prop :=
  ∀ {sh' : List Shape} {ne' : Bool} (cs' : ClausesAt T Gl S R Γ t r sh' ne'), cs.image N = cs'.image N →
    (⟨sh, ne, cs⟩ : (sh : List Shape) × (ne : Bool) × ClausesAt T Gl S R Γ t r sh ne) = ⟨sh', ne', cs'⟩

end

section
variable (H : N.Inj) {Γ : List Ty}

namespace ExprAt

theorem inj_int (n : Int) : (.int n : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | int =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq, and_true] at h
    rw [Image.inj h]
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

theorem inj_str (n : Str) : (.str n : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | str =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq, and_true] at h
    rw [Image.inj h]
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

theorem inj_bool (n : Bool) : (.bool n : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | bool =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq, and_true] at h
    rw [Image.inj h]
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

theorem inj_var {t : Ty} (v : Var Γ t) : (.var v : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | var w =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq, and_true] at h
    cases Var.image_inj v w h; rfl
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

include H in
theorem inj_global {t : Ty} (g : Gl t) : (.global g : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | global g' =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq, and_true] at h
    cases H.global g g' h; rfl
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

include H in
theorem inj_ctor {i : TypeName} {args : List Ty} (v : Fin (TypeDecl.altsAt T i args).length) {es : ExprsAt T Gl S R Γ ((TypeDecl.altsAt T i args).get v).tys} (ies : es.Inj N) (r : R) : (.ctor v es r : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | ctor w es' _ =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    cases H.ref _ _ h1
    cases Ty.image_inj _ _ h2
    obtain rfl := Fin.ext (Image.inj h3)
    cases ies es' h4; rfl
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

include H in
theorem inj_field {i : TypeName} {args : List Ty} {ft : Ty} (l : String) (k : Nat) (hk : ∀ a ∈ TypeDecl.altsAt T i args, a.tys[k]? = some ft) {e : ExprAt T Gl S R Γ (.adt i args)} (ie : e.Inj N) (r : R) : (.field l k hk e r : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | field _ _ _ e' _ =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq, and_true] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    cases H.ref _ _ h1
    cases Ty.image_inj _ _ h2
    cases Image.inj h3
    cases Image.inj h4
    cases ie e' h5; rfl
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

include H in
theorem inj_index {ts : List Ty} {e : ExprAt T Gl S R Γ (.tuple ts)} (ie : e.Inj N) (k : Fin ts.length) (r : R) : (.index e k r : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | index e' _ _ =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq, and_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    cases H.ref _ _ h1
    cases ie e' h2
    obtain rfl := Fin.ext (Image.inj h3); rfl
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

include H in
theorem inj_update {i : TypeName} {args : List Ty} {fs : Alt Ty} (hf : TypeDecl.altsAt T i args = [fs]) {e : ExprAt T Gl S R Γ (.adt i args)} (ie : e.Inj N) {p : PatchAt T Gl S R Γ fs.tys} (ip : p.Inj N) (r : R) : (.update hf e p r : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | update hf' e' p' _ =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    cases H.ref _ _ h1
    cases ie e' h2
    cases hf.symm.trans hf'
    cases ip p' h3; rfl
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

theorem inj_call {ps : List Ty} {t : Ty} {f : ExprAt T Gl S R Γ (.fn ps t)} (jf : f.Inj N) {args : ExprsAt T Gl S R Γ ps} (iargs : args.Inj N) : (.call f args : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | call f' args' =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq] at h
    cases jf f' h.1
    cases iargs args' h.2; rfl
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

theorem inj_lam {ps : List Ty} {t : Ty} {b : ExprAt T Gl S R (ps ++ Γ) t} (ib : b.Inj N) : (.lam b : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | lam b' =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq] at h
    cases Ty.images_inj _ _ h.2
    cases ib b' h.1; rfl
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

theorem inj_let_ {t r : Ty} {e : ExprAt T Gl S R Γ t} (ie : e.Inj N) {b : ExprAt T Gl S R (t :: Γ) r} (ib : b.Inj N) : (.let_ e b : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | let_ e' b' =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq, and_true] at h
    cases ie e' h.1
    cases ib b' h.2; rfl
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

include H in
theorem inj_case {t u : Ty} {sh : List Shape} {e : ExprAt T Gl S R Γ t} (ie : e.Inj N) {cs : ClausesAt T Gl S R Γ t u sh true} (ics : cs.Inj N) (hc : Exhaustive T t sh) (r : R) : (.case e cs hc r : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | case e' cs' _ _ =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    cases H.ref _ _ h1
    cases Ty.image_inj _ _ h2
    cases ie e' h3
    cases ics cs' h4; rfl
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

include H in
theorem inj_list {t : Ty} {xs : ItemsAt T Gl S R Γ t} (ixs : xs.Inj N) (r : R) : (.list xs r : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | list xs' _ =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    cases H.ref _ _ h1
    cases Ty.image_inj _ _ h2
    rw [ixs xs' h3]
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

include H in
theorem inj_tuple {ts : List Ty} {es : ExprsAt T Gl S R Γ ts} (ies : es.Inj N) (r : R) : (.tuple es r : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | tuple es' _ =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq] at h
    cases H.ref _ _ h.1
    cases ies es' h.2; rfl
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

include H in
theorem inj_bin {t u c : Ty} (o : BinOp T t u c) {a : ExprAt T Gl S R Γ t} (ia : a.Inj N) {b : ExprAt T Gl S R Γ u} (ib : b.Inj N) (r : R) : (.bin o a b r : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | bin o' a' b' _ =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq, and_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    cases H.ref _ _ h1
    cases BinOp.image_inj o o' h2
    cases ia a' h3
    cases ib b' h4; rfl
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

theorem inj_not {e : ExprAt T Gl S R Γ .bool} (ie : e.Inj N) : (.not e : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | not e' =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq, and_true] at h
    cases ie e' h; rfl
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

theorem inj_neg {e : ExprAt T Gl S R Γ .int} (ie : e.Inj N) : (.neg e : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | neg e' =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq, and_true] at h
    cases ie e' h; rfl
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

include H in
theorem inj_prim (p : Prim) (args : List Ty) (ok : p.ok T args = true) (m : PrimMark R p) : (.prim p args ok m : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | prim _ _ _ m' =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    cases Image.inj h1
    cases Ty.images_inj _ _ h4
    obtain ⟨r, l⟩ := m
    obtain ⟨r', l'⟩ := m'
    cases Image.inj h2
    cases H.ref _ _ h3; rfl
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

include H in
theorem inj_close {Δ : List Ty} {t : Ty} (s : S Δ t) {env : ExprsAt T Gl S R Γ Δ} (ienv : env.Inj N) (ht : t.isStructureFree T = true) : (.close s env ht : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | close s' env' _ =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq] at h
    cases H.site s s' h.1
    cases ienv env' h.2; rfl
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

include H in
theorem inj_closeRequest {Δ ps : List Ty} {t : Ty} (s : S Δ (.fn ps t)) {env : ExprsAt T Gl S R Γ Δ} (ienv : env.Inj N) (hps : (Ty.tuple ps).isStructureFree T = true) (ht : t.isStructureFree T = false) : (.closeRequest s env hps ht : ExprAt T Gl S R Γ _).Inj N := by
  intro u e' h
  cases e' with
  | closeRequest s' env' _ _ =>
    simp only [ExprAt.image, kids_inj, List.cons.injEq] at h
    cases H.site s s' h.1
    cases ienv env' h.2; rfl
  | _ => exact absurd (tag_eq N h) (by simp only [tag]; decide)

end ExprAt

mutual
theorem ExprAt.image_inj (H : N.Inj) : {Γ : List Ty} → {t : Ty} → (e : ExprAt T Gl S R Γ t) → e.Inj N
  | _, _, .int n => ExprAt.inj_int N n
  | _, _, .str n => ExprAt.inj_str N n
  | _, _, .bool n => ExprAt.inj_bool N n
  | _, _, .var v => ExprAt.inj_var N v
  | _, _, .global g => ExprAt.inj_global N H g
  | _, _, .ctor v es r => ExprAt.inj_ctor N H v (ExprsAt.image_inj H es) r
  | _, _, .field l k hk e r => ExprAt.inj_field N H l k hk (ExprAt.image_inj H e) r
  | _, _, .index e k r => ExprAt.inj_index N H (ExprAt.image_inj H e) k r
  | _, _, .update hf e p r => ExprAt.inj_update N H hf (ExprAt.image_inj H e) (PatchAt.image_inj H p) r
  | _, _, .call f args => ExprAt.inj_call N (ExprAt.image_inj H f) (ExprsAt.image_inj H args)
  | _, _, .lam b => ExprAt.inj_lam N (ExprAt.image_inj H b)
  | _, _, .let_ e b => ExprAt.inj_let_ N (ExprAt.image_inj H e) (ExprAt.image_inj H b)
  | _, _, .case e cs hc r => ExprAt.inj_case N H (ExprAt.image_inj H e) (ClausesAt.image_inj H cs) hc r
  | _, _, .list xs r => ExprAt.inj_list N H (ItemsAt.image_inj H xs) r
  | _, _, .tuple es r => ExprAt.inj_tuple N H (ExprsAt.image_inj H es) r
  | _, _, .bin o a b r => ExprAt.inj_bin N H o (ExprAt.image_inj H a) (ExprAt.image_inj H b) r
  | _, _, .not e => ExprAt.inj_not N (ExprAt.image_inj H e)
  | _, _, .neg e => ExprAt.inj_neg N (ExprAt.image_inj H e)
  | _, _, .prim p args ok m => ExprAt.inj_prim N H p args ok m
  | _, _, .close s env ht => ExprAt.inj_close N H s (ExprsAt.image_inj H env) ht
  | _, _, .closeRequest s env hps ht => ExprAt.inj_closeRequest N H s (ExprsAt.image_inj H env) hps ht
termination_by structural _ _ e => e
theorem ExprsAt.image_inj (H : N.Inj) : {Γ ts : List Ty} → (es : ExprsAt T Gl S R Γ ts) → es.Inj N
  | _, _, .nil, _, .nil, _ => rfl
  | _, _, .cons e es, _, .cons e' es', h => by
    have h := List.cons.inj h
    cases ExprAt.image_inj H e e' h.1
    cases ExprsAt.image_inj H es es' h.2; rfl
termination_by structural _ _ es => es
theorem ItemsAt.image_inj (H : N.Inj) : {Γ : List Ty} → {t : Ty} → (es : ItemsAt T Gl S R Γ t) → es.Inj N
  | _, _, .nil, .nil, _ => rfl
  | _, _, .cons e es, .cons e' es', h => by
    have h := List.cons.inj h
    cases ExprAt.image_inj H e e' h.1
    rw [ItemsAt.image_inj H es es' h.2]
termination_by structural _ _ es => es
theorem PatchAt.image_inj (H : N.Inj) : {Γ ts : List Ty} → (p : PatchAt T Gl S R Γ ts) → p.Inj N
  | _, _, .nil, .nil, _ => rfl
  | _, _, .keep p, .keep p', h => by rw [PatchAt.image_inj H p p' (List.cons.inj h).2]
  | _, _, .set e p, .set e' p', h => by
    have h := List.cons.inj h
    have he := node_inj.1 h.1
    simp only [List.cons.injEq, and_true, true_and] at he
    cases ExprAt.image_inj H e e' he
    rw [PatchAt.image_inj H p p' h.2]
  | _, _, .keep _, .set _ _, h | _, _, .set _ _, .keep _, h => by
    have h := node_inj.1 (List.cons.inj h).1
    simp at h
termination_by structural _ _ p => p
theorem ClausesAt.image_inj (H : N.Inj) : {Γ : List Ty} → {t r : Ty} → {sh : List Shape} → {ne : Bool} → (cs : ClausesAt T Gl S R Γ t r sh ne) → cs.Inj N
  | _, _, _, _, _, .nil, _, _, .nil, _ => rfl
  | _, _, _, _, _, .cons p b cs, _, _, .cons p' b' cs', h => by
    have h := List.cons.inj h
    have he := node_inj.1 h.1
    simp only [List.cons.injEq, and_true, true_and] at he
    cases Pat.image_inj p p' he.1
    cases ExprAt.image_inj H b b' he.2
    cases ClausesAt.image_inj H cs cs' h.2; rfl
  | _, _, _, _, _, .guarded p g b cs, _, _, .guarded p' g' b' cs', h => by
    have h := List.cons.inj h
    have he := node_inj.1 h.1
    simp only [List.cons.injEq, and_true, true_and] at he
    cases Pat.image_inj p p' he.1
    cases ExprAt.image_inj H g g' he.2.1
    cases ExprAt.image_inj H b b' he.2.2
    cases ClausesAt.image_inj H cs cs' h.2; rfl
  | _, _, _, _, _, .cons .., _, _, .guarded .., h | _, _, _, _, _, .guarded .., _, _, .cons .., h => by
    have h := node_inj.1 (List.cons.inj h).1
    simp at h
termination_by structural _ _ _ _ _ cs => cs
end

end

end

end

end Tazuna.Ir
