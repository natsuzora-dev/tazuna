import Tazuna.Smt.Encode.ExprSteps

/-! Each expression's code stands for its value, exactly where it fits. -/

namespace Tazuna.Smt

open Tazuna.Ir BuildE G
variable {T : Program} {M : SolverModel} {L : Layout} {t : TermTable}

section
variable {k n : Nat} {hk : k ≤ n}

/-- `Stands` at every environment `σ` is related to. -/
def Under (M : SolverModel) {Γ : List Ty} (σ : CodesIn L Γ t) {Φ : Type} (fi : Ty.dens T Γ → Fittings T Γ → Prop × Φ) (R : Ty.dens T Γ → Prop)
    (E : Ty.dens T Γ → Φ → Prop) (h : Prop) : Prop :=
  ∀ ρ, Rels M L t Γ ρ σ.val → Stands (FRels M L t Γ ρ · σ.val) (fi ρ) (R ρ) (E ρ) h

theorem Under.lift {Γ : List Ty} {σ : CodesIn L Γ t} {Φ : Type} {fi : Ty.dens T Γ → Fittings T Γ → Prop × Φ} {R : Ty.dens T Γ → Prop}
    {E : Ty.dens T Γ → Φ → Prop} {h : Prop} {u : TermTable} {hu : t.Le u} (H : Under M (σ.lift hu) fi R E h) : Under M σ fi R E h :=
  fun ρ hρ => (H ρ (hρ.le hu)).along id fun _ hφ => hφ.le hu

theorem KeepsOk.unlift {Γ : List Ty} {σ : CodesIn L Γ t} {Φ : Type} {fi : Ty.dens T Γ → Fittings T Γ → Prop × Φ} {u : TermTable} {hu : t.Le u}
    {F : TermTable → Type} {x : BuildE u F} {R : {v : TermTable} → TermTable → F v → Ty.dens T Γ → Prop}
    {E : {v : TermTable} → TermTable → F v → Ty.dens T Γ → Φ → Prop} {h : {v : TermTable} → TermTable → F v → Prop}
    (H : KeepsOk x fun X o => Under M (σ.lift hu) fi (R X o) (E X o) (h X o)) : KeepsOk x fun X o => Under M σ fi (R X o) (E X o) (h X o) :=
  fun X hX a e => (H X hX a e).lift

/-- What is built of another build's result alone, under its condition. -/
theorem Under.map {Γ : List Ty} {σ : CodesIn L Γ t} {Φ Φ' : Type} {fi : Ty.dens T Γ → Fittings T Γ → Prop × Φ} {R R' : Ty.dens T Γ → Prop}
    {E : Ty.dens T Γ → Φ → Prop} {E' : Ty.dens T Γ → Φ' → Prop} {d : Φ'} {h h' : Prop} (H : Under M σ fi R E h) (hR : ∀ ρ, R ρ → R' ρ)
    (hE : ∀ ρ, E' ρ d) (he : h' ↔ h := by exact .rfl) : Under M σ (fun ρ φ => ((fi ρ φ).1, d)) R' E' h' :=
  fun ρ hρ => (H ρ hρ).map (hR ρ) he (fun _ => .rfl) fun _ _ _ => hE ρ

/-- An expression's code and condition. -/
abbrev ExprOk (M : SolverModel) {Γ : List Ty} (σ : CodesIn L Γ t) {a : Ty} (ev : Ty.dens T Γ → a.den T)
    (fi : Ty.dens T Γ → Fittings T Γ → Prop × Fitting T a) {u : TermTable} (X : TermTable) (o : CondIn L a u) : Prop :=
  Under M σ fi (fun ρ => Rel M L X a (ev ρ) o.1.val) (fun ρ φ => FRel M L X a (ev ρ) φ o.1.val) (X.Holds M o.2.tm)

abbrev ExprsOk (M : SolverModel) {Γ : List Ty} (σ : CodesIn L Γ t) {ts : List Ty} (ev : Ty.dens T Γ → Ty.dens T ts)
    (fi : Ty.dens T Γ → Fittings T Γ → Prop × Fittings T ts) {u : TermTable} (X : TermTable) (o : CodesIn L ts u × TmIn u .bool) : Prop :=
  Under M σ fi (fun ρ => Rels M L X ts (ev ρ) o.1.val) (fun ρ φ => FRels M L X ts (ev ρ) φ o.1.val) (X.Holds M o.2.tm)

abbrev ItemsOk (M : SolverModel) {Γ : List Ty} (σ : CodesIn L Γ t) {a : Ty} (ev : Ty.dens T Γ → List (a.den T))
    (fi : Ty.dens T Γ → Fittings T Γ → Prop) {u : TermTable} (X : TermTable) (o : ItemCodes L a u × TmIn u .bool) : Prop :=
  Under (Φ := Unit) M σ (fun ρ φ => (fi ρ φ, ())) (fun ρ => Forall2 (Rel M L X a) (ev ρ) o.1.val) (fun _ _ => True) (X.Holds M o.2.tm)

/-- The fields from the `j`th on that a patch leaves of the constructor `x`. -/
abbrev PatchOk (M : SolverModel) {Γ : List Ty} (σ : CodesIn L Γ t) {ts : List Ty} (d x j : Nat) (ev : Ty.dens T Γ → Ty.dens T ts → Ty.dens T ts)
    (fi : Ty.dens T Γ → Fittings T Γ → Prop) {u : TermTable} (X : TermTable) (o : ArgsIn u × TmIn u .bool) : Prop :=
  Under (Φ := Unit) M σ (fun ρ φ => (fi ρ φ, ())) (fun ρ => ∀ xs vals, X.den M x = .ctor d 0 vals → RelVs L ts xs (vals.drop j) →
    RelVs L ts (ev ρ xs) (X.dens M o.1.val)) (fun _ _ => True) (X.Holds M o.2.tm)

/-- The clauses' code and condition, at every value `s` is related to that some clause matches. -/
abbrev ArmsOk (M : SolverModel) {Γ : List Ty} (σ : CodesIn L Γ t) {a r : Ty} {sh : List Shape} {ne : Bool} (s : CodeIn L a t)
    (ev : Ty.dens T Γ → (x : a.den T) → (∃ s ∈ sh, Shape.Matches a s x) → r.den T)
    (fi : Ty.dens T Γ → Fittings T Γ → (x : a.den T) → Fitting T a → (∃ s ∈ sh, Shape.Matches a s x) → Prop × Fitting T r)
    {u : TermTable} (X : TermTable) (o : ArmsIn L r ne u) : Prop :=
  ∀ v, o.val = some v → ∀ ρ x, Rels M L t Γ ρ σ.val → Rel M L t a x s.val → ∀ hx,
    Stands (fun k : Fittings T Γ × Fitting T a => FRels M L t Γ ρ k.1 σ.val ∧ FRel M L t a x k.2 s.val) (fun k => fi ρ k.1 x k.2 hx)
      (Rel M L X r (ev ρ x hx) v.1.val) (FRel M L X r (ev ρ x hx) · v.1.val) (X.Holds M v.2.tm)

/-- A code that is there before anything is built. -/
theorem ready_ok {Γ : List Ty} {σ : CodesIn L Γ t} {a : Ty} {c : CodeIn L a t} {ev : Ty.dens T Γ → a.den T} {fi : Ty.dens T Γ → Fittings T Γ → Prop × Fitting T a}
    (h : ∀ X, t.Le X → ∀ ρ, Rels M L t Γ ρ σ.val → Rel M L X a (ev ρ) c.val ∧ ∀ φ, FRels M L t Γ ρ φ σ.val → (fi ρ φ).1 ∧ FRel M L X a (ev ρ) (fi ρ φ).2 c.val) :
    KeepsOk (always (.pure c)) (ExprOk M σ ev fi) := by
  refine .ofG (.bind (Q' := fun X (b : CodeIn L a _) => b.val = c.val) (fun _ _ => rfl) fun h1 b hb => .bind (lit_keeps true) fun h2 x hx => ?_)
  intro X hX ρ hρ
  have hb := hb _ (.refl _)
  have H := h X (by le_chain) ρ hρ
  rw [← hb] at H
  exact .always ((holds_of_den (hx X hX M)).2 rfl) H.1 H.2

theorem app_keeps {ps : List Ty} {r : Ty} (f : CodeIn L (.fn ps r) t) (xs : CodesIn L ps t) : KeepsOk (f.app xs) fun X o =>
    ∀ (g : (Ty.fn ps r).den T) a, Rel M L t (.fn ps r) g f.val → Rels M L t ps a xs.val →
      Stands (fun k : Fitting T (.fn ps r) × Fittings T ps => FRel M L t (.fn ps r) g k.1 f.val ∧ FRels M L t ps a k.2 xs.val) (fun k => k.1 a k.2)
        (Rel M L X r (g a) o.1.val) (FRel M L X r (g a) · o.1.val) (X.Holds M o.2.tm) :=
  fun X hX o e _ a ⟨_, hg⟩ ha => ⟨fun h => hg t (.refl t) xs X hX o e a ha h, fun k ⟨⟨_, hk⟩, hks⟩ => hk t (.refl t) xs X hX o e a k.2 ha hks⟩

/-- What follows a pattern's match, at the values the pattern matches. -/
theorem Under.arm {Γ Δ : List Ty} {σ : CodesIn L Γ t} {a : Ty} {s : CodeIn L a t} {p : Pat T a Δ} {u : TermTable} {hu : t.Le u}
    {m : TmIn u .bool × CodesIn L Δ u} (hm : ∀ x, Rel M L t a x s.val → Matches M L u (p.match x) m)
    (hf : ∀ x φ, FRel M L t a x φ s.val → ∀ δ, p.match x = some δ → FRels M L u Δ δ (p.fts φ) m.2.val) {Φ : Type}
    {fi : Ty.dens T (Δ ++ Γ) → Fittings T (Δ ++ Γ) → Prop × Φ} {R : Ty.dens T (Δ ++ Γ) → Prop} {E : Ty.dens T (Δ ++ Γ) → Φ → Prop} {h : Prop}
    (H : Under M (m.2.append (σ.lift hu)) fi R E h) {ρ : Ty.dens T Γ} {x : a.den T} (hρ : Rels M L t Γ ρ σ.val) (hx : Rel M L t a x s.val)
    {δ : Ty.dens T Δ} (hδ : p.match x = some δ) :
    Stands (fun k : Fittings T Γ × Fitting T a => FRels M L t Γ ρ k.1 σ.val ∧ FRel M L t a x k.2 s.val)
      (fun k => fi (Dens.append δ ρ) (Fittings.append (p.fts k.2) k.1)) (R (Dens.append δ ρ)) (E (Dens.append δ ρ)) h :=
  (H _ (rels_append ((hm x hx).2 δ hδ) (hρ.le hu))).along _ fun _ hk => frels_append (hf x _ hk.2 δ hδ) (hk.1.le hu)

/-- A clause's test `m`, and the code of its guard or body, at every value `s` is related to. -/
def ArmOk (M : SolverModel) {Γ Δ : List Ty} (σ : CodesIn L Γ t) {a r : Ty} (s : CodeIn L a t) (p : Pat T a Δ) (ev : Ty.dens T (Δ ++ Γ) → r.den T)
    (fi : Ty.dens T (Δ ++ Γ) → Fittings T (Δ ++ Γ) → Prop × Fitting T r) {u v : TermTable} (X : TermTable) (m : TmIn u .bool) (o : CondIn L r v) : Prop :=
  ∀ ρ x, Rels M L t Γ ρ σ.val → Rel M L t a x s.val → (X.Holds M m.tm ↔ (p.match x).isSome) ∧ ∀ δ, p.match x = some δ →
    Stands (fun k : Fittings T Γ × Fitting T a => FRels M L t Γ ρ k.1 σ.val ∧ FRel M L t a x k.2 s.val)
      (fun k => fi (Dens.append δ ρ) (Fittings.append (p.fts k.2) k.1)) (Rel M L X r (ev (Dens.append δ ρ)) o.1.val)
      (FRel M L X r (ev (Dens.append δ ρ)) · o.1.val) (X.Holds M o.2.tm)

theorem ArmOk.of_pat {Γ Δ : List Ty} {σ : CodesIn L Γ t} {a r : Ty} {s : CodeIn L a t} {p : Pat T a Δ} {u : TermTable} {hu : t.Le u}
    {m : TmIn u .bool × CodesIn L Δ u} (hm : ∀ X, u.Le X → (∀ x, Rel M L t a x s.val → Matches M L X (p.match x) m) ∧
      (a.isFn = false → ∀ u ∈ Δ, u.isFn = false) ∧ ∀ x φ, FRel M L t a x φ s.val → ∀ δ, p.match x = some δ → FRels M L X Δ δ (p.fts φ) m.2.val)
    {ev : Ty.dens T (Δ ++ Γ) → r.den T} {fi : Ty.dens T (Δ ++ Γ) → Fittings T (Δ ++ Γ) → Prop × Fitting T r} {v w : TermTable}
    {X : TermTable} (hX : u.Le X) {o : CondIn L r w} (H : ExprOk M (m.2.append (σ.lift hu)) ev fi X o) {m' : TmIn v .bool} (e : m'.tm = m.1.tm := by rfl) :
    ArmOk M σ s p ev fi X m' o :=
  fun _ x hρ hx => ⟨e ▸ ((hm X hX).1 x hx).1, fun _ hδ => H.arm (hm _ (.refl _)).1 (hm _ (.refl _)).2.2 hρ hx hδ⟩

theorem ArmsOk.lift {Γ : List Ty} {σ : CodesIn L Γ t} {a r : Ty} {sh : List Shape} {ne : Bool} {s : CodeIn L a t} {u : TermTable} {hu : t.Le u}
    {ev : Ty.dens T Γ → (x : a.den T) → (∃ s ∈ sh, Shape.Matches a s x) → r.den T}
    {fi : Ty.dens T Γ → Fittings T Γ → (x : a.den T) → Fitting T a → (∃ s ∈ sh, Shape.Matches a s x) → Prop × Fitting T r}
    {v : TermTable} {X : TermTable} {o : ArmsIn L r ne v} (H : ArmsOk M (σ.lift hu) (s.up hu) ev fi X o) : ArmsOk M σ s ev fi X o :=
  fun v e ρ x hρ hx hsx => (H v e ρ x (hρ.le hu) (hx.le hu) hsx).along id fun _ h => ⟨h.1.le hu, h.2.le hu⟩

/-- The code a test picks stands for what the picked one does. -/
theorem picked {r : Ty} (hr : r.termCoded = true) {X : TermTable} {c : TmIn t .bool} {a b : CodeIn L r t} {w : TermTable} {v : TmIn w (L.sort r)} (hX : t.Le X) (hw : w.Le X)
    (h : X.den M v.id = if (X.den M c.id).toBool then X.den M (a.term hr).id else X.den M (b.term hr).id) (y : r.den T) :
    (X.Holds M c.tm → Rel M L X r y a.val → Rel M L X r y (CodeIn.ofTerm hr v).val) ∧
      (¬ X.Holds M c.tm → Rel M L X r y b.val → Rel M L X r y (CodeIn.ofTerm hr v).val) :=
  ⟨fun hc p => (rel_ofTerm hw).2 ((congrArg (RelV L r y) (h.trans (ite_eq_left hc))).mpr ((rel_term hr _ hX).1 p)),
    fun hc p => (rel_ofTerm hw).2 ((congrArg (RelV L r y) (h.trans (ite_eq_right hc))).mpr ((rel_term hr _ hX).1 p))⟩

theorem shapes_nil {Γ : List Ty} {a r : Ty} {sh : List Shape} {ne : Bool} : Clauses T k Γ a r sh ne → ne = false → sh = []
  | .nil, _ => rfl

/-- An expression that builds one term under `true`. -/
theorem one_ok {Γ : List Ty} {σ : CodesIn L Γ t} {a : Ty} {x : Build t (TmIn · (L.sort a))} {h : a.termCoded = true} {v : a.den T}
    (hx : x.Keeps fun X y => RelV L a v (X.den M y.id)) : KeepsOk (one x h) (ExprOk M σ (fun _ => v) fun _ _ => (True, Fitting.dflt _)) :=
  (one_keeps hx).mono fun _ _ _ h' _ _ => .always h'.1 h'.2 fun _ _ => ⟨trivial, frel_of_notFn (Ty.notFn_of_termCoded h) _ _ _⟩

theorem rel_placed {X : TermTable} {pl : NodeRef} : {a : Ty} → {v : a.den T} → {c : CodeIn L a t} → Rel M L X a v c.val →
    Rel M L X a v (c.placed pl a).val
  | .fn .., _, _, ⟨o, h⟩ => ⟨o, fun u hu xs => placed_keeps (h u hu xs)⟩
  | .dsl _ _, _, _, h | .list _, _, _, h | .int, _, _, h | .str, _, _, h | .tuple _, _, _, h | .adt .., _, _, h
  | .param _, _, _, h | .bag _, _, _, h | .table .., _, _, h | .point _, _, _, h | .id, _, _, h | .span, _, _, h | .bool, _, _, h => h

theorem frel_placed {X : TermTable} {pl : NodeRef} : {a : Ty} → {v : a.den T} → {φ : Fitting T a} → {c : CodeIn L a t} → FRel M L X a v φ c.val →
    FRel M L X a v φ (c.placed pl a).val
  | .fn .., _, _, _, ⟨o, h⟩ => ⟨o, fun u hu xs => placed_keeps (h u hu xs)⟩
  | .dsl _ _, _, _, _, h | .list _, _, _, _, h | .int, _, _, _, h | .str, _, _, _, h | .tuple _, _, _, _, h | .adt .., _, _, _, h
  | .param _, _, _, _, h | .bag _, _, _, _, h | .table .., _, _, _, h | .point _, _, _, _, h | .id, _, _, _, h | .span, _, _, _, h
  | .bool, _, _, _, h => h

/-- The values of a list literal's items' terms. -/
theorem itemTerms_rel {a : Ty} {xs : ItemCodes L a t} (h : ∀ x ∈ xs.val, a.termCoded = true) {X : TermTable} (hX : t.Le X) {vs : List (a.den T)}
    (hv : Forall2 (Rel M L X a) vs xs.val) : Forall2 (fun v tm => RelV L a v (X.den M tm.id)) vs (itemTerms xs h).val := by
  obtain ⟨cs, hcs⟩ := xs
  dsimp only at hv
  revert h hcs hv
  induction cs generalizing vs with
  | nil => cases vs <;> intro _ _ hv <;> exact hv
  | cons c cs ih => cases vs with
    | nil => intro _ _ hv; exact hv
    | cons v vs => exact fun hcs h hv => ⟨(rel_term (h _ (.head _)) _ (c := ⟨_, hcs _ (.head _)⟩) hX).1 hv.1,
        ih (fun y hy => hcs y (.tail _ hy)) (fun y hy => h y (.tail _ hy)) hv.2⟩

mutual
theorem encode_ok {Γ : List Ty} {a : Ty} {t : TermTable} : (e : Expr T k Γ a) → {gs : GlobalsIn L T n t} →
    GlobalsOk M gs → (σ : CodesIn L Γ t) →
    KeepsOk (encode hk e gs σ) (ExprOk M σ (ExprAt.eval T.look e) (ExprAt.fits L.count T.look (T.fits L.count) e))
  | .int n, _, _, _ => by rw [encode]; exact one_ok fun X hX => (RelWith_int L).2 (int_keeps n X hX M)
  | .str s, _, _, _ => by rw [encode]; exact one_ok fun X hX => (RelWith_str L).2 (str_keeps s X hX M)
  | .bool b, _, _, _ => by rw [encode]; exact one_ok fun X hX => (relV_bool _ _).2 ((lit_keeps b X hX M).trans (congrArg Val.bool (toBool_ofBool (T := T) b).symm))
  | .var v, _, _, σ => by
    rw [encode]
    exact ready_ok fun X hX ρ hρ => ⟨(lookupVar_rel v hρ).le hX, fun φ hφ => ⟨trivial, (lookupVar_frel v hφ).le hX⟩⟩
  | .global v, gs, hg, σ => by
    rw [encode]
    intro X hX r e ρ _
    have H := hg _ _ v _ r e
    exact ⟨fun h => (H.1 ((Holds.at r.2 hX).1 h)).le hX, fun _ _ => ⟨(Holds.at r.2 hX).trans (H.2 () trivial).1,
      fun h => ((H.2 () trivial).2 ((Holds.at r.2 hX).1 h)).le hX⟩⟩
  | .lam body, gs, hg, σ => by
    rw [encode]
    refine .ofG (.bind (lit_keeps true) fun h c hc X hX ρ hρ => ?_)
    have hX' := h.trans hX
    exact .always ((holds_of_den (hc X hX M)).2 rfl)
      ⟨hX', fun u hu xs Y hY o e a ha hh => (encode_ok body (hg.lift (by le_chain)) _ Y hY o e _ (rels_append ha (hρ.le (by le_chain)))).1 hh⟩
      fun φ hφ => ⟨trivial, hX', fun u hu xs Y hY o e a φs ha hf =>
        (encode_ok body (hg.lift (by le_chain)) _ Y hY o e _ (rels_append ha (hρ.le (by le_chain)))).2 _ (frels_append hf (hφ.le (by le_chain)))⟩
  | .prim p args h pl, _, _, σ => by
    rw [encode]
    exact placed_keeps (.look fun s hs => ready_ok fun X _ _ _ =>
      have hp := primCode_ok (M := M) p pl args h hs (X := X)
      ⟨rel_placed hp.1, fun _ _ => ⟨trivial, frel_placed hp.2⟩⟩)
  | .not e, gs, hg, σ => by
    rw [encode]
    refine .bind (encode_ok e hg σ) fun h1 x hx => .ofG (.bind (not_keeps _) fun h2 r hr X hX => ?_)
    have h2X := h2.trans hX
    exact (hx X h2X).map (fun ρ h => (rel_ofTerm (h := rfl) hX).2 ((relV_bool _ _).2 (by
      rw [hr X hX M, (relV_bool _ _).1 ((rel_term rfl _ h2X).1 h)]; simp only [ExprAt.eval, toBool_ofBool]; rfl))) fun _ => trivial
  | .neg e, gs, hg, σ => by
    rw [encode]
    refine .bind (encode_ok e hg σ) fun h1 x hx => .ofG (.bind (int_keeps 0) fun h2 z hz => .bind (sub_keeps _ _) fun h3 r hr X hX => ?_)
    have h3X := h3.trans hX
    exact (hx X (by le_chain)).map (fun ρ h => (rel_ofTerm (h := rfl) hX).2 ((RelWith_int L).2 (by
      rw [hr X hX M, hz X h3X M]
      refine (congrArg (fun v : Val => Val.int (0 - v.toInt)) ((RelWith_int L).1 ((rel_term rfl _ (by le_chain)).1 h))).trans (congrArg Val.int ?_)
      simp only [ExprAt.eval, Val.toInt]; exact Int.zero_sub _))) fun _ => trivial
  | .bin op l r pl, gs, hg, σ => by
    rw [encode]
    refine placed_keeps (bothE_keeps (encode_ok l hg σ) (fun h => KeepsOk.unlift (encode_ok r (hg.lift h) (σ.lift h))) fun h1 x h2 y hx hy =>
      .bind (encodeBin_keeps (M := M) op _ _) fun h3 z hz => and_then (M := M) fun h4 c X hX hc ρ hρ => ?_)
    have h3X := h3.trans (h4.trans hX)
    exact ((hx _ h2 ρ hρ).and (hy _ (.refl _) ρ hρ) .rfl).map (fun ⟨p, q⟩ => (hz X (by le_chain) _ _ p q).le (.refl _))
      (hc.trans (and_congr ((Holds.at x.2 (by le_chain)).trans (Holds.at x.2 h2).symm) (Holds.at y.2 h3X))) (fun _ => .rfl)
      fun _ _ _ => frel_of_notFn (by cases op <;> rfl) _ _ _
  | .let_ e body, gs, hg, σ => by
    rw [encode]
    refine .bind (encode_ok e hg σ) fun h1 x hx => .bind (encode_ok body (hg.lift h1) _) fun h2 r hr => and_then (M := M) fun h3 c X hX hc ρ hρ => ?_
    have h3X := h3.trans hX
    refine .chain (hx _ (.refl _) ρ hρ) (hc.trans (and_congr (Holds.at x.2 (by le_chain)) .rfl)) fun hR => ?_
    exact (hr X h3X (_, ρ) ⟨hR, hρ.le h1⟩).along (fun φ => ((ExprAt.fits L.count T.look (T.fits L.count) e ρ φ).2,
        φ)) fun φ hφ => ⟨hφ.2, hφ.1.le h1⟩
  | .call f args, gs, hg, σ => by
    rw [encode]
    refine bothE_keeps (encode_ok f hg σ) (fun h => KeepsOk.unlift (encodes_ok args (hg.lift h) (σ.lift h))) fun h1 f' h2 xs hf hxs => .bind (app_keeps (T := T) (M := M) _ _) fun h3 r hr => ?_
    refine .ofG (.bind (G.andT_holds _ _) fun h4 c hc => .bind (G.andT_holds _ _) fun h5 c' hc' X hX ρ hρ => ?_)
    have h4X := h4.trans (h5.trans hX)
    have hh := (hc' X hX M).trans (and_congr ((Holds.at f'.2 (by le_chain)).trans (Holds.at f'.2 h2).symm)
      ((hc X (by le_chain) M).trans (and_congr (Holds.at xs.2 (by le_chain)) .rfl)))
    exact (((hf _ h2 ρ hρ).and (hxs _ (.refl _) ρ hρ) .rfl).chain (h := X.Holds M c'.tm) (h2 := X.Holds M r.2.tm) (hh.trans and_assoc.symm) fun ⟨p, q⟩ =>
      (hr X h4X _ _ p q).along (fun φ => ((ExprAt.fits L.count T.look (T.fits L.count) f ρ φ).2,
          (ExprsAt.fits L.count T.look (T.fits L.count) args ρ φ).2)) fun _ hφ => hφ.2).map
        id .rfl (fun _ => and_assoc.symm) fun _ _ h => h
  | .ctor v es pl, gs, hg, σ => by
    rw [encode]
    refine placed_keeps (.bind (encodes_ok es hg σ) fun h1 r hr => .needs fun hc => .bind (adt_keeps (T := T) M v) fun h2 x hx => ?_)
    intro X hX o e
    cases e
    exact (hr X (by le_chain)).map (fun ρ h => (rel_ofTerm (h := rfl) hX).2 (hx X hX _ (rels_terms (by le_chain) h))) fun _ => trivial
  | .tuple es pl, gs, hg, σ => by
    rw [encode]
    refine placed_keeps (.bind (encodes_ok es hg σ) fun h1 r hr => .needs fun hc => .bind (variant_keeps (M := M)) fun h2 x hx => ?_)
    intro X hX o e
    cases e
    obtain ⟨F, ex⟩ := hx X hX
    exact (hr X (by le_chain)).map (fun ρ h => (rel_ofTerm (h := rfl) hX).2 ((RelWith_tuple L).2 ⟨F.d, F.n, _, F.h, ex, rels_terms (by le_chain) h⟩)) fun _ => trivial
  | .close (Γ' := Γ') site env _, gs, hg, σ => by
    rw [encode]
    refine placed_keeps (.bind (encodes_ok env hg σ) fun h1 r hr => .needs fun hc => ?_)
    intro X hX o e
    cases e
    exact (hr X hX).map (fun ρ h => ⟨(CodesIn.terms Γ' hc r.1).valid.le hX, rfl, rfl, relVs_up Γ' site.hΓ _ _ (by
      erw [Ty.up_down]; exact rels_terms hX h)⟩) fun _ => trivial
  | .closeRequest .., _, _, _ => by rw [encode]; exact fun _ _ _ h => nomatch h
  | @ExprAt.index _ _ _ _ _ ts e k pl, gs, hg, σ => by
    rw [encode]
    refine placed_keeps (.bind (encode_ok e hg σ) fun h1 r hr => .look fun F _ => .bind (.ofG (sel_keeps _)) fun h2 x hx => .needs fun hc => ?_)
    intro X hX o e
    cases e
    refine (hr X (by le_chain)).map (fun ρ h => (rel_ofTerm (h := hc) hX).2 ?_) fun _ => frel_of_notFn (Ty.notFn_of_termCoded hc) _ _ _
    obtain ⟨d', n', vals, hf', ev, hv⟩ := (RelWith_tuple L).1 ((rel_term rfl _ (by le_chain)).1 h)
    obtain rfl := find_det F.h hf'
    obtain ⟨w, hw, hrel⟩ := relVs_get _ _ hv k
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hw
    exact (congrArg (RelV L _ _) ((hx X hX M).trans ((congrArg (M.sel F.d 0 k.val) ev).trans (SolverModel.sel_self M hl)))).mpr hrel
  | @ExprAt.field _ _ _ _ _ i args ft _ k hk e pl, gs, hg, σ => by
    rw [encode]
    refine placed_keeps (.bind (encode_ok e hg σ) fun h1 r hr => .look fun F _ => .bind (.ofG (fieldT_keeps _ _ _ _ _)) fun h2 x hx => .needs fun hc => ?_)
    intro X hX o e
    cases e
    refine (hr X (by le_chain)).map (fun ρ h => (rel_ofTerm (h := hc) hX).2 ?_) fun _ => frel_of_notFn (Ty.notFn_of_termCoded hc) _ _ _
    obtain ⟨d', n', hf', hr'⟩ := (RelWith_adt L).1 ((rel_term rfl _ (by le_chain)).1 h)
    obtain rfl := find_det F.h hf'
    obtain ⟨vals, ev, hv⟩ := relAlts_view F.d 0 _ _ _ hr'
    have hlt := (Alts.view (Adt.toAlts (ExprAt.eval T.look e ρ))).1.isLt
    obtain ⟨w, hw, hrel⟩ := relVs_field _ _ hv k _
    rw [hx X hX M _ _ w ev hw (by omega) (by omega)]
    exact hrel
  | @ExprAt.update _ _ _ _ _ i args fs hfs e p pl, gs, hg, σ => by
    rw [encode]
    refine placed_keeps (.bind (encode_ok e hg σ) fun h1 r hr => .look fun F _ => .bind (KeepsOk.unlift (encodePatch_ok p (hg.lift h1) (σ.lift h1) F.d _ 0)) fun h2 q hq =>
      .ofG (.bind (ctor_keeps _ _ _) fun h3 x hx => .bind (G.andT_holds _ _) fun h4 c hc X hX ρ hρ => ?_))
    have h3X := h3.trans (h4.trans hX)
    refine ((hr X (by le_chain) ρ hρ).and (hq X h3X ρ hρ) (hc X hX M)).map (fun ⟨h, hp⟩ => (rel_ofTerm (h := rfl) hX).2 ?_) .rfl (fun _ => .rfl) fun _ _ _ => trivial
    obtain ⟨d', n', hf', hr'⟩ := (RelWith_adt L).1 ((rel_term rfl _ (by le_chain)).1 h)
    obtain rfl := find_det F.h hf'
    refine (RelWith_adt L).2 ⟨F.d, F.n, F.h, ?_⟩
    simp only [ExprAt.eval, Adt.toAlts_ofAlts]
    exact (congrArg (RelAlts L F.d 0 _ _) (hx X (by le_chain) M)).mpr (relAlts_single hfs _ _ hr' _ _ fun vals ev hv' => hp _ vals ev hv')
  | @ExprAt.list _ _ _ _ _ a items pl, gs, hg, σ => by
    rw [encode]
    refine placed_keeps (.bind (encodeItems_ok items hg σ) fun h1 xs hxs => .needs fun hc => .bind (listOf_keeps (T := T) (M := M) _) fun h2 r hr =>
      and_then (M := M) fun h3 c X hX h ρ hρ => ?_)
    have h2X := h2.trans (h3.trans hX)
    obtain ⟨hr1, hr2⟩ := hr X (by le_chain)
    refine (hxs X h2X ρ hρ).chain (g := fun _ => ((ItemsAt.eval T.look items ρ).length ≤ L.count (.list a), ())) h fun hi => ?_
    have hl : (itemTerms xs.1 hc).val.length = (ItemsAt.eval T.look items ρ).length := (forall2_length (itemTerms_rel hc h2X hi)).symm
    exact ⟨fun h => (rel_ofTerm (h := rfl) hX).2 (hr1 _ (itemTerms_rel hc h2X hi) h), fun _ _ => ⟨hr2.trans (by rw [hl]), fun _ => trivial⟩⟩
  | .case e cs hcs pl, gs, hg, σ => by
    rw [encode]
    refine placed_keeps (.bind (encode_ok e hg σ) fun h1 x hx => .bind (encodeClauses_ok cs (hg.lift h1) (σ.lift h1) x.1) fun h2 r hr =>
      and_then (M := M) fun h3 c X hX hc ρ hρ => ?_)
    have h3X := h3.trans hX
    refine .chain (hx _ (.refl _) ρ hρ) (hc.trans (and_congr (Holds.at x.2 (by le_chain)) .rfl)) fun hR => ?_
    exact (hr X h3X _ (Option.some_get _).symm ρ _ (hρ.le h1) hR (hcs.sound _)).along
        (fun φ => (φ, (ExprAt.fits L.count T.look (T.fits L.count) e ρ φ).2))
      fun φ hφ => ⟨hφ.1.le h1, hφ.2⟩
theorem encodes_ok {Γ : List Ty} {ts : List Ty} {t : TermTable} : (es : Exprs T k Γ ts) → {gs : GlobalsIn L T n t} →
    GlobalsOk M gs → (σ : CodesIn L Γ t) →
    KeepsOk (encodes hk es gs σ) (ExprsOk M σ (ExprsAt.eval T.look es) (ExprsAt.fits L.count T.look (T.fits L.count) es))
  | .nil, _, _, _ => by
    rw [encodes]
    exact .ofG (.bind (lit_keeps true) fun h c hc X hX _ _ => .always ((holds_of_den (hc X hX M)).2 rfl) trivial fun _ _ => ⟨trivial, trivial⟩)
  | .cons e es, gs, hg, σ => by
    rw [encodes]
    refine bothE_keeps (encode_ok e hg σ) (fun h => KeepsOk.unlift (encodes_ok es (hg.lift h) (σ.lift h))) fun h1 x h2 xs hx hxs => and_then (M := M) fun h3 c X hX hc ρ hρ => ?_
    exact .and (hx X (by le_chain) ρ hρ) (hxs X (by le_chain) ρ hρ) hc
theorem encodeItems_ok {Γ : List Ty} {a : Ty} {t : TermTable} : (es : Items T k Γ a) → {gs : GlobalsIn L T n t} →
    GlobalsOk M gs → (σ : CodesIn L Γ t) →
    KeepsOk (encodeItems hk es gs σ) (ItemsOk M σ (ItemsAt.eval T.look es) (ItemsAt.fits L.count T.look (T.fits L.count) es))
  | .nil, _, _, _ => by
    rw [encodeItems]
    exact .ofG (.bind (lit_keeps true) fun h c hc X hX _ _ => .always ((holds_of_den (hc X hX M)).2 rfl) trivial fun _ _ => ⟨trivial, trivial⟩)
  | .cons e es, gs, hg, σ => by
    rw [encodeItems]
    refine bothE_keeps (encode_ok e hg σ) (fun h => KeepsOk.unlift (encodeItems_ok es (hg.lift h) (σ.lift h))) fun h1 x h2 xs hx hxs =>
      and_then (M := M) fun h3 c X hX hc ρ hρ => ?_
    exact ((hx X (by le_chain) ρ hρ).and (hxs X (by le_chain) ρ hρ) hc).map id .rfl (fun _ => .rfl) fun _ _ _ => trivial
theorem encodePatch_ok {Γ : List Ty} {ts : List Ty} {t : TermTable} : (p : Patch T k Γ ts) → {gs : GlobalsIn L T n t} →
    GlobalsOk M gs → (σ : CodesIn L Γ t) →
    (d : Nat) → (x : TmIn t (.dt d)) → (j : Nat) → KeepsOk (encodePatch hk p gs σ d x j)
        (PatchOk M σ d x.id j (PatchAt.eval T.look p) (PatchAt.fits L.count T.look (T.fits L.count) p))
  | .nil, _, _, _, _, _, _ => by
    rw [encodePatch]
    exact .ofG (.bind (lit_keeps true) fun h c hc X hX _ _ => .always ((holds_of_den (hc X hX M)).2 rfl) (fun _ _ _ _ => rfl) fun _ _ => ⟨trivial, trivial⟩)
  | .keep rest, gs, hg, σ, d, x, j => by
    rw [encodePatch]
    refine .bind (encodePatch_ok rest hg σ d x (j + 1)) fun h1 r hr => .ofG (.bind (sel_keeps _) fun h2 y hy X hX => ?_)
    refine (hr X (by le_chain)).map (fun ρ h => ?_) fun _ => trivial
    rintro ⟨y', xs⟩ vals ev ⟨v, vs, e, hv, hvs⟩
    obtain ⟨hj, hd⟩ := drop_eq_cons e
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hj
    refine ⟨_, _, rfl, ?_, h xs vals ev (hd ▸ hvs)⟩
    show RelV L _ _ (X.den M y.id)
    rw [hy X hX M]
    exact ((congrArg (M.sel d 0 j) ev).trans (SolverModel.sel_self M hl)).symm ▸ hv
  | @PatchAt.set _ _ _ _ _ a _ e rest, gs, hg, σ, d, x, j => by
    rw [encodePatch]
    refine bothE_keeps (P := fun X o => Under (Φ := Unit) M σ
        (fun ρ φ => ((ExprAt.fits L.count T.look (T.fits L.count) e ρ φ).1, ()))
        (fun ρ => RelV L a (ExprAt.eval T.look e ρ) (X.den M o.1.id))
        (fun _ _ => True) (X.Holds M o.2.tm)) (.bind (encode_ok e hg σ) fun h1 r hr => termOf_keeps (T := T) (M := M) fun y hc hy => ?_)
      (Q := PatchOk M σ d x.id (j + 1) (PatchAt.eval T.look rest) (PatchAt.fits L.count T.look (T.fits L.count) rest))
      (fun h => (encodePatch_ok rest (hg.lift h) (σ.lift h) d (x.lift h) (j + 1)).mono fun _ _ _ H => H.lift) fun h1 y h2 r hy hr => and_then (M := M) fun h3 c X hX hc ρ hρ => ?_
    · intro X hX o e
      cases e
      exact (hr X hX).map (fun ρ h => hy X hX _ h) fun _ => trivial
    · refine ((hy X (by le_chain) ρ hρ).and (hr X (by le_chain) ρ hρ) hc).map (fun ⟨p, q⟩ => ?_) .rfl (fun _ => .rfl) fun _ _ _ => trivial
      rintro ⟨_, xs⟩ vals ev ⟨v, vs, e', _, hvs⟩
      exact ⟨_, _, rfl, p, q xs vals ev ((drop_eq_cons e').2 ▸ hvs)⟩
theorem encodeClauses_ok {Γ : List Ty} {a r : Ty} {sh : List Shape} {ne : Bool} {t : TermTable} :
    (cs : Clauses T k Γ a r sh ne) → {gs : GlobalsIn L T n t} →
    GlobalsOk M gs → (σ : CodesIn L Γ t) → (s : CodeIn L a t) →
    KeepsOk (encodeClauses hk cs gs σ s) (ArmsOk M σ s (ClausesAt.eval T.look cs) (ClausesAt.fits L.count T.look (T.fits L.count) cs))
  | .nil, _, _, _, _ => by rw [encodeClauses]; exact fun _ _ _ e _ h => by cases e; cases h
  | .cons p body rest, gs, hg, σ, s => by
    rw [encodeClauses]
    refine bothE_keeps (P := fun X (o : TmIn _ .bool × CondIn L r _) => ArmOk M σ s p (ExprAt.eval T.look body)
        (ExprAt.fits L.count T.look (T.fits L.count) body) X o.1 o.2)
      (Q := ArmsOk M σ s (ClausesAt.eval T.look rest) (ClausesAt.fits L.count T.look (T.fits L.count) rest))
      (.bind (encodePat_keeps (M := M) p s) fun h1 m hm => .bind (encode_ok body (hg.lift h1) _) fun h2 b hb => ?_)
      (fun h => (encodeClauses_ok rest (hg.lift h) (σ.lift h) (s.up h)).mono fun _ _ _ H => ArmsOk.lift H) fun h1 mb h2 o hmb ho => ?_
    · intro X hX o e
      cases e
      exact .of_pat hm (by le_chain) (hb X hX)
    obtain ⟨m, b⟩ := mb
    match o with
    | ⟨none, hne⟩ =>
      intro X hX o' e v ev ρ x hρ hx hsx
      cases e; cases ev
      have hsh := shapes_nil rest (Bool.eq_false_iff.2 fun h => nomatch hne h)
      cases hpm : p.match x with
      | none => exact absurd (ClausesAt.skip hpm hsx) (by rw [hsh]; simp)
      | some δ =>
        simp only [clauses_eval_some T.look p body rest ρ x hsx hpm, clauses_fits_some T.look (T.fits L.count) p body rest ρ _ x _ hsx hpm]
        exact (hmb X (by le_chain) ρ x hρ hx).2 δ hpm
    | ⟨some o, _⟩ =>
      refine .needs fun hr => .ofG (.bind (ite_keeps _ _ _) fun h3 v hv => .bind (ite_keeps _ _ _) fun h4 c hc X hX v' ev ρ x hρ hx hsx => ?_)
      cases ev
      have h4X := h4.trans hX
      have h3X := h3.trans h4X
      obtain ⟨hm, harm⟩ := hmb X (by le_chain) ρ x hρ hx
      have hpick := fun y => picked (T := T) (M := M) hr (c := m.lift h2) (a := b.1.up h2) (b := o.1) (v := v.lift h4) h3X hX (hv X h4X M) y
      have hcond : X.Holds M c.tm ↔ (X.Holds M m.tm → X.Holds M b.2.tm) ∧ (¬ X.Holds M m.tm → X.Holds M o.2.tm) := holds_ite (hc X hX M)
      cases hpm : p.match x with
      | none =>
        have hm : ¬ X.Holds M m.tm := fun h => by have := hm.1 h; simp [hpm] at this
        simp only [clauses_eval_none T.look p body rest ρ x hsx hpm, clauses_fits_none T.look (T.fits L.count) p body rest ρ _ x _ hsx hpm]
        exact (ho X h3X o rfl ρ x hρ hx _).map ((hpick _).2 hm) ⟨fun h => (hcond.1 h).2 hm, fun h => hcond.2 ⟨fun h' => absurd h' hm, fun _ => h⟩⟩ (fun _ => .rfl)
          fun _ _ _ => frel_of_notFn (Ty.notFn_of_termCoded hr) _ _ _
      | some δ =>
        have hm : X.Holds M m.tm := hm.2 (by rw [hpm]; rfl)
        simp only [clauses_eval_some T.look p body rest ρ x hsx hpm, clauses_fits_some T.look (T.fits L.count) p body rest ρ _ x _ hsx hpm]
        exact (harm δ hpm).map ((hpick _).1 hm) ⟨fun h => (hcond.1 h).1 hm, fun h => hcond.2 ⟨fun _ => h, fun h' => absurd hm h'⟩⟩ (fun _ => .rfl)
          fun _ _ _ => frel_of_notFn (Ty.notFn_of_termCoded hr) _ _ _
  | .guarded p g body rest, gs, hg, σ, s => by
    rw [encodeClauses]
    refine bothE_keeps (P := fun X (o : TmIn _ .bool × CondIn L .bool _ × CondIn L r _) =>
        ArmOk M σ s p (ExprAt.eval T.look g) (ExprAt.fits L.count T.look (T.fits L.count) g) X o.1 o.2.1 ∧
        ArmOk M σ s p (ExprAt.eval T.look body) (ExprAt.fits L.count T.look (T.fits L.count) body) X o.1 o.2.2)
      (Q := ArmsOk M σ s (ClausesAt.eval T.look rest) (ClausesAt.fits L.count T.look (T.fits L.count) rest))
      (.bind (encodePat_keeps (M := M) p s) fun h1 m hm => bothE_keeps (encode_ok g (hg.lift h1) _)
        (fun h => KeepsOk.unlift (encode_ok body (GlobalsOk.lift (hg.lift h1) h) _)) fun h2 g' h3 b hg' hb => ?_)
      (fun h => (encodeClauses_ok rest (hg.lift h) (σ.lift h) (s.up h)).mono fun _ _ _ H => ArmsOk.lift H) fun h1 mgb h2 o hmgb ho => ?_
    · intro X hX o e
      cases e
      exact ⟨.of_pat hm (by le_chain) (hg' X (by le_chain)), .of_pat hm (by le_chain) (hb X hX)⟩
    obtain ⟨m, g', b⟩ := mgb
    match o with
    | ⟨none, hne⟩ =>
      refine .ofG (.bind (G.andT_holds _ _) fun h3 c _ X hX v ev ρ x hρ hx hsx => ?_)
      exact absurd hsx (by rw [shapes_nil rest (Bool.eq_false_iff.2 fun h => nomatch hne h)]; simp)
    | ⟨some o, _⟩ =>
      refine .needs fun hr => .ofG (.bind (and_keeps _ _) fun h3 mg hmg => .bind (ite_keeps _ _ _) fun h4 v hv => .bind (ite_keeps _ _ _) fun h5 i hi =>
        .bind (G.andT_holds _ _) fun h6 j hj => .bind (ite_keeps _ _ _) fun h7 c hc X hX v' ev ρ x hρ hx hsx => ?_)
      cases ev
      have h6X := h6.trans (h7.trans hX)
      have h4X := h4.trans (h5.trans h6X)
      have h3X := h3.trans h4X
      obtain ⟨⟨hm, hgd⟩, -, harm⟩ := hmgb X (by le_chain) |>.imp (· ρ x hρ hx) (· ρ x hρ hx)
      have hrest := ho X h3X o rfl ρ x hρ hx hsx
      have hpick := fun y => picked (T := T) (M := M) hr (c := mg) (a := b.1.up (h2.trans h3)) (b := o.1.up h3) (v := v.lift (h5.trans (h6.trans h7))) h4X hX (hv X (h5.trans h6X) M) y
      have hci : X.Holds M i.tm ↔ (X.Holds M (g'.1.term rfl : TmIn _ .bool).tm → X.Holds M b.2.tm) ∧ (¬ X.Holds M (g'.1.term rfl : TmIn _ .bool).tm → X.Holds M o.2.tm) :=
        holds_ite (hi X h6X M)
      have hcc : X.Holds M c.tm ↔ (X.Holds M m.tm → X.Holds M j.tm) ∧ (¬ X.Holds M m.tm → X.Holds M o.2.tm) := holds_ite (hc X hX M)
      have hjj : X.Holds M j.tm ↔ X.Holds M g'.2.tm ∧ X.Holds M i.tm := (hj X (by le_chain) M).trans (and_congr (Holds.at g'.2 (by le_chain) |>.trans (Holds.at g'.2 (by le_chain)).symm) .rfl)
      have hmg' : X.Holds M mg.tm ↔ X.Holds M m.tm ∧ X.Holds M (g'.1.term rfl : TmIn _ .bool).tm := by
        show (X.den M mg.id).toBool = true ↔ _
        rw [hmg X h4X M]; exact Bool.and_eq_true_iff
      cases hpm : p.match x with
      | none =>
        have hm : ¬ X.Holds M m.tm := fun h => by have := hm.1 h; simp [hpm] at this
        simp only [ClausesAt.eval, ClausesAt.fits, hpm]
        exact hrest.map ((hpick _).2 fun h => hm (hmg'.1 h).1) ⟨fun h => (hcc.1 h).2 hm, fun h => hcc.2 ⟨fun h' => absurd h' hm, fun _ => h⟩⟩ (fun _ => .rfl)
          fun _ _ _ => frel_of_notFn (Ty.notFn_of_termCoded hr) _ _ _
      | some δ =>
        have hm : X.Holds M m.tm := hm.2 (by rw [hpm]; rfl)
        have hci' : X.Holds M c.tm ↔ X.Holds M g'.2.tm ∧ X.Holds M i.tm :=
          ⟨fun h => hjj.1 ((hcc.1 h).1 hm), fun h => hcc.2 ⟨fun _ => hjj.2 h, fun h' => absurd hm h'⟩⟩
        by_cases hgt : Ty.toBool (ExprAt.eval T.look g (Dens.append δ ρ)) = true
        · simp only [ClausesAt.eval, ClausesAt.fits, hpm, hgt, ite_true]
          refine (hgd δ hpm).chain hci' fun hR => ?_
          have hvg : X.Holds M (g'.1.term rfl : TmIn _ .bool).tm := (holds_of_den ((relV_bool _ _).1 ((rel_term rfl _ (by le_chain)).1 hR))).2 hgt
          refine .under ?_
          exact (harm δ hpm).map ((hpick _).1 (hmg'.2 ⟨hm, hvg⟩)) ⟨fun h => (hci.1 h).1 hvg, fun h => hci.2 ⟨fun _ => h, fun h' => absurd hvg h'⟩⟩ (fun _ => .rfl)
            fun _ _ _ => frel_of_notFn (Ty.notFn_of_termCoded hr) _ _ _
        · simp only [ClausesAt.eval, ClausesAt.fits, hpm, hgt, Bool.false_eq_true, ite_false]
          refine (hgd δ hpm).chain hci' fun hR => ?_
          have hvg : ¬ X.Holds M (g'.1.term rfl : TmIn _ .bool).tm := fun h => hgt ((holds_of_den ((relV_bool _ _).1 ((rel_term rfl _ (by le_chain)).1 hR))).1 h)
          refine .under ?_
          exact hrest.map ((hpick _).2 fun h => hvg (hmg'.1 h).2) ⟨fun h => (hci.1 h).2 hvg, fun h => hci.2 ⟨fun h' => absurd h' hvg, fun _ => h⟩⟩ (fun _ => .rfl)
            fun _ _ _ => frel_of_notFn (Ty.notFn_of_termCoded hr) _ _ _
end
end
end Tazuna.Smt
