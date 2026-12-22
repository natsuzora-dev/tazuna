import Tazuna.Smt.Encode.Expr
import Tazuna.Smt.Encode.PrimRequests

/-! What the steps the expression encoder is made of claim, before the induction over expressions. -/

namespace Tazuna.Smt

open Tazuna.Ir GrownE G
variable {T : TypeTable} {M : SolverModel} {L : Layout} {t : TermTable}

/-- What a build under the condition `h` claims for values of fitting `f k` wherever `F k`: `R` where the condition holds,
which is exactly where they fit, and then `E` of the fitting. -/
def Stands {κ Φ : Type} (F : κ → Prop) (f : κ → Prop × Φ) (R : Prop) (E : Φ → Prop) (h : Prop) : Prop :=
  (h → R) ∧ ∀ k, F k → (h ↔ (f k).1) ∧ (h → E (f k).2)

namespace Stands
variable {κ Φ Φ' Ψ : Type} {F F' : κ → Prop} {f : κ → Prop × Φ} {R R' : Prop} {E : Φ → Prop} {E' : Φ' → Prop} {h h' h1 h2 : Prop}

theorem map (H : Stands F f R E h) {f' : κ → Prop × Φ'} (hR : R → R') (he : h' ↔ h) (hf : ∀ k, (f' k).1 ↔ (f k).1)
    (hE : ∀ k, R → E (f k).2 → E' (f' k).2) : Stands F f' R' E' h' :=
  ⟨fun p => hR (H.1 (he.1 p)), fun k hk => ⟨he.trans ((H.2 k hk).1.trans (hf k).symm), fun p => hE k (H.1 (he.1 p)) ((H.2 k hk).2 (he.1 p))⟩⟩

/-- The claim at the fittings `m` leads to. -/
theorem along {κ' : Type} {F' : κ' → Prop} (H : Stands F f R E h) (m : κ' → κ) (hF : ∀ k, F' k → F (m k)) : Stands F' (fun k => f (m k)) R E h :=
  ⟨H.1, fun k hk => H.2 _ (hF k hk)⟩

theorem under {P : κ → Prop} (H : Stands F f R E h) : Stands (fun k => F k ∧ P k) f R E h := H.along id fun _ => And.left

theorem always {f : κ → Prop × Φ} (hh : h) (hR : R) (hf : ∀ k, F k → (f k).1 ∧ E (f k).2) : Stands F f R E h :=
  ⟨fun _ => hR, fun k hk => ⟨iff_of_true hh (hf k hk).1, fun _ => (hf k hk).2⟩⟩

/-- A build after another, whose claim rests on what the first one's says. -/
theorem chain (H : Stands F f R E h1) {g : κ → Prop × Φ'} (hh : h ↔ h1 ∧ h2)
    (H' : R → Stands (fun k => F k ∧ E (f k).2) g R' E' h2) : Stands F (fun k => ((f k).1 ∧ (g k).1, (g k).2)) R' E' h :=
  ⟨fun p => (H' (H.1 (hh.1 p).1)).1 (hh.1 p).2, fun k hk =>
    have hf := H.2 k hk
    ⟨hh.trans ⟨fun ⟨p, q⟩ => ⟨hf.1.1 p, (((H' (H.1 p)).2 k ⟨hk, hf.2 p⟩).1).1 q⟩, fun ⟨p, q⟩ =>
      have p := hf.1.2 p; ⟨p, (((H' (H.1 p)).2 k ⟨hk, hf.2 p⟩).1).2 q⟩⟩,
    fun p => ((H' (H.1 (hh.1 p).1)).2 k ⟨hk, hf.2 (hh.1 p).1⟩).2 (hh.1 p).2⟩⟩

theorem and (H1 : Stands F f R E h1) {g : κ → Prop × Φ'} (H2 : Stands F g R' E' h2) (hh : h ↔ h1 ∧ h2) :
    Stands F (fun k => ((f k).1 ∧ (g k).1, (f k).2, (g k).2)) (R ∧ R') (fun p => E p.1 ∧ E' p.2) h :=
  ⟨fun p => ⟨H1.1 (hh.1 p).1, H2.1 (hh.1 p).2⟩, fun k hk => ⟨hh.trans (and_congr (H1.2 k hk).1 (H2.2 k hk).1),
    fun p => ⟨(H1.2 k hk).2 (hh.1 p).1, (H2.2 k hk).2 (hh.1 p).2⟩⟩⟩
end Stands

theorem bothE_keeps {F G H : TermTable → Type} {x : GrownE t F} {y : {u : TermTable} → t.Le u → GrownE u G}
    {k : {u v : TermTable} → t.Le u → F u → u.Le v → G v → GrownE v H} {P : {u : TermTable} → TermTable → F u → Prop}
    {Q : {u : TermTable} → TermTable → G u → Prop} {R : {u : TermTable} → TermTable → H u → Prop} (hx : KeepsOk x P)
    (hy : ∀ {u : TermTable} (h : t.Le u), KeepsOk (y h) Q)
    (hk : ∀ {u v : TermTable} (h : t.Le u) (a : F u) (h' : u.Le v) (b : G v), (∀ X, u.Le X → P X a) → (∀ X, v.Le X → Q X b) →
      KeepsOk (k h a h' b) R) : KeepsOk (bothE x y k) R := by
  refine Grown.Keeps.bind hx fun h r hr => Grown.Keeps.bind (hy h) fun h' r' hr' => ?_
  rcases r with e | a <;> rcases r' with e' | b
  · exact fun _ _ _ h => nomatch h
  · exact fun _ _ _ h => nomatch h
  · exact fun _ _ _ h => nomatch h
  · exact hk h a h' b (fun X hX => hr X hX a rfl) fun X hX => hr' X hX b rfl

theorem placed_keeps {F : TermTable → Type} {pl : SpecPlace} {x : GrownE t F} {Q : {u : TermTable} → TermTable → F u → Prop}
    (h : KeepsOk x Q) : KeepsOk (placed pl x) Q := by
  rcases x with ⟨u, hu, e | a⟩
  · exact fun _ _ _ h => nomatch h
  · exact h

/-- What a build under two conditions, then their conjunction, claims. -/
theorem and_then {F : TermTable → Type} {a b : TmIn t .bool} {k : {u : TermTable} → t.Le u → TmIn u .bool → F u}
    {Q : {u : TermTable} → TermTable → F u → Prop}
    (h : ∀ {u} (hu : t.Le u) c X, u.Le X → (X.Holds M c.tm ↔ X.Holds M a.tm ∧ X.Holds M b.tm) → Q X (k hu c)) :
    KeepsOk (ofG ((G.andT a b).bind fun hu c => .pure (k hu c))) Q :=
  .ofG (.bind (G.andT_holds a b) fun hu c hc X hX => h hu c X hX (hc X hX M))

theorem Holds.at {u X : TermTable} (c : TmIn u .bool) (h : u.Le X) : X.Holds M c.tm ↔ u.Holds M c.tm := TermTable.Holds.le h c.valid.1

theorem eqCode_keeps {a : Ty} (x y : CodeIn L a t) : KeepsOk (eqCode T a x y) fun X r => ∀ v w : a.den T,
    Rel M L t a v x.val → Rel M L t a w y.val → X.den M r.id = .bool (Ty.deq T a v w) := by
  refine .bind (eqFn_keeps (M := M) a) fun h eq heq => ?_
  refine termOf_keeps (T := T) (M := M) fun x' _ hx => termOf_keeps (T := T) (M := M) fun y' _ hy => .ofG fun X hX v w hv hw => ?_
  have hX' := (Grown.le _).trans hX
  exact (heq _ (.refl _)).2 _ x' y' X hX v w (hx X hX' v (hv.le (h.trans hX'))) (hy X hX' w (hw.le (h.trans hX')))

theorem int2_keeps {r : Ty} {op : TmIn t .int → TmIn t .int → Grown t (TmIn · (L.sort r))} {x y : CodeIn L .int t} {hr : r.termCoded = true}
    (g : Int → Int → r.den T) (h : (op (x.term rfl) (y.term rfl)).Keeps fun X z => ∀ v w : Int,
      X.den M (x.term rfl).id = .int v → X.den M (y.term rfl).id = .int w → RelV L r (g v w) (X.den M z.id)) :
    KeepsOk (encodeBin.int2 op x y hr) fun X c => ∀ v w : Int, Rel (T := T) M L t .int v x.val → Rel (T := T) M L t .int w y.val →
      Rel M L X r (g v w) c.val :=
  .ofG (.bind h fun hu _ hz X hX v w hv hw =>
    (rel_ofTerm (h := hr) hX).2 (hz X hX v w (Rel.int hv (hu.trans hX)) (Rel.int hw (hu.trans hX))))

theorem encodeBin_keeps {a b c : Ty} (op : BinOp T a b c) (x : CodeIn L a t) (y : CodeIn L b t) :
    KeepsOk (encodeBin op x y) fun X r => ∀ v w, Rel M L t a v x.val → Rel M L t b w y.val → Rel M L X c (op.eval v w) r.val := by
  cases op with
  | add => exact int2_keeps (T := T) (r := .int) (fun v w => (v + w : Int)) fun X hX v w hv hw => (RelWith_int L).2 (by rw [add_keeps _ _ X hX M, hv, hw]; rfl)
  | sub => exact int2_keeps (T := T) (r := .int) (fun v w => (v - w : Int)) fun X hX v w hv hw => (RelWith_int L).2 (by rw [sub_keeps _ _ X hX M, hv, hw]; rfl)
  | mul => exact int2_keeps (T := T) (r := .int) (fun v w => (v * w : Int)) fun X hX v w hv hw => (RelWith_int L).2 (by rw [mul_keeps _ _ X hX M, hv, hw]; rfl)
  | div => exact int2_keeps (T := T) (r := .int) (Gleam.div) fun X hX v w hv hw => (RelWith_int L).2 (tdivT_keeps _ _ X hX M v w hv hw)
  | mod => exact int2_keeps (T := T) (r := .int) (Gleam.mod) fun X hX v w hv hw => (RelWith_int L).2 (tmodT_keeps _ _ X hX M v w hv hw)
  | lt => exact int2_keeps (T := T) (r := .bool) (fun v w => Ty.ofBool (intLt v w)) fun X hX v w hv hw => (relV_bool _ _).2 (by rw [lt_keeps _ _ X hX M, hv, hw, toBool_ofBool]; rfl)
  | le => exact int2_keeps (T := T) (r := .bool) (fun v w => Ty.ofBool (intLe v w)) fun X hX v w hv hw => (relV_bool _ _).2 (by rw [le_keeps _ _ X hX M, hv, hw, toBool_ofBool]; rfl)
  | gt => exact (int2_keeps (T := T) (r := .bool) (x := y) (y := x) (fun v w => Ty.ofBool (intLt v w)) fun X hX v w hv hw => (relV_bool _ _).2 (by rw [lt_keeps _ _ X hX M, hv, hw, toBool_ofBool]; rfl)).mono fun _ _ _ h v w hv hw => h w v hw hv
  | ge => exact (int2_keeps (T := T) (r := .bool) (x := y) (y := x) (fun v w => Ty.ofBool (intLe v w)) fun X hX v w hv hw => (relV_bool _ _).2 (by rw [le_keeps _ _ X hX M, hv, hw, toBool_ofBool]; rfl)).mono fun _ _ _ h v w hv hw => h w v hw hv
  | and => exact .ofG (.bind (and_keeps _ _) fun hu _ hz X hX v w hv hw => (rel_ofTerm (h := rfl) hX).2 ((relV_bool _ _).2 (by
      rw [hz X hX M, Rel.bool hv (hu.trans hX), Rel.bool hw (hu.trans hX), BinOp.eval, toBool_ofBool]; rfl)))
  | or => exact .ofG (.bind (or_keeps _ _) fun hu _ hz X hX v w hv hw => (rel_ofTerm (h := rfl) hX).2 ((relV_bool _ _).2 (by
      rw [hz X hX M, Rel.bool hv (hu.trans hX), Rel.bool hw (hu.trans hX), BinOp.eval, toBool_ofBool]; rfl)))
  | concat => exact .ofG (.bind (cat_keeps _ _) fun hu _ hz X hX v w hv hw => (rel_ofTerm (h := rfl) hX).2 ((RelWith_str L).2 (by
      rw [hz X hX M, Rel.str hv (hu.trans hX), Rel.str hw (hu.trans hX)]; rfl)))
  | eq h =>
    refine .bind (eqCode_keeps (M := M) x y) fun _ _ hz X hX r e v w hv hw => ?_
    cases e
    exact (rel_ofTerm (h := rfl) hX).2 ((relV_bool _ _).2 (by rw [hz X hX v w hv hw, BinOp.eval_eq, toBool_ofBool]))
  | ne h =>
    refine .bind (eqCode_keeps (M := M) x y) fun _ _ hz => .ofG (.bind (not_keeps _) fun hu _ hn X hX v w hv hw => ?_)
    exact (rel_ofTerm (h := rfl) hX).2 ((relV_bool _ _).2 (by rw [hn X hX M, hz X (hu.trans hX) v w hv hw, BinOp.eval_ne, toBool_ofBool]; rfl))

section
variable {Gs : List Ty} (look : {a : Ty} → Var Gs a → a.den T) (gf : {a : Ty} → Var Gs a → Prop × Fitting T a)

/-- The globals' codes stand for their values, exactly where these fit. -/
def GlobalsOk (M : SolverModel) (gs : GlobalsIn L Gs t) : Prop :=
  ∀ {a : Ty} (v : Var Gs a) r, globalCode v gs = .ok r →
    Stands (fun _ : Unit => True) (fun _ => gf v) (Rel M L t a (look v) r.1.val) (FRel M L t a (look v) · r.1.val) (t.Holds M r.2.tm)

theorem globalCode_lift {u : TermTable} (h : t.Le u) : {G : List Ty} → {a : Ty} → (v : Var G a) → (gs : GlobalsIn L G t) →
    globalCode v (gs.lift h) = (globalCode v gs).map fun r => (r.1.up h, r.2.lift h)
  | _ :: _, _, .here, ⟨(.ok _, _), _⟩ => rfl
  | _ :: _, _, .here, ⟨(.error _, _), _⟩ => rfl
  | _ :: _, _, .there v, ⟨(_, gs), hv⟩ => globalCode_lift h v ⟨gs, hv.2⟩

variable {look gf}
theorem GlobalsOk.lift {gs : GlobalsIn L Gs t} (hg : GlobalsOk look gf M gs) {u : TermTable} (h : t.Le u) : GlobalsOk look gf M (gs.lift h) := by
  intro a v r e
  rw [globalCode_lift] at e
  cases e' : globalCode v gs with
  | error _ => rw [e'] at e; cases e
  | ok r' =>
    rw [e'] at e; cases e
    exact (hg v r' e').map (·.le h) (Holds.at r'.2 h) (fun _ => .rfl) fun _ _ => FRel.le h
end
end Tazuna.Smt
