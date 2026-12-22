import Tazuna.Smt.EncodeExact

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- Each rule's name and the definition of its function. -/
abbrev RulesCode (L : Layout) (t : Ty) := List (String × HandlerDef L [t] .bool)

def _root_.Tazuna.Ir.RuleV.codes (L : Layout) {t : Ty} (ht : t.termCoded = true) :
    List (RuleV T t) → EncM (RulesCode L t × Tm .bool)
  | [] => do pure ([], ← tt)
  | r :: rs => do
    let f ← r.holds.define L (by simp [ht]) rfl
    let (fs, c2) ← Tazuna.Ir.RuleV.codes L ht rs
    pure ((r.name.1, f) :: fs, ← B.andT f.fits c2)

noncomputable def brokenIn (X : TermTable) (M : SolverModel) (rules : List (String × Tm .bool)) : List String :=
  rules.filterMap fun (n, b) => if (X.den M b.id).toBool then none else some n

/-- Named rule conditions in `u`: the plain list with one proof. -/
abbrev RulesIn := In (α := List (String × Tm .bool)) (fun u x => ∀ p ∈ x, p.2.Valid u)

def _root_.Tazuna.Ir.RuleV.fits (S : Ty → Nat) {t : Ty} (rs : List (RuleV T t)) : Prop := ∀ r ∈ rs, (r.holds.fits S).1

def _root_.Tazuna.Ir.RuleV.appFits (S : Ty → Nat) {t : Ty} (rs : List (RuleV T t)) (x : t.den0 T) : Prop :=
  ∀ r ∈ rs, r.holds.appFits S (x, ())

/-- Each rule's definition, built in `X`, is its rule's by name and means its rule's function. -/
def RulesCode.Ok (X : TermTable) {L : Layout} {t : Ty} (rs : List (RuleV T t)) (fs : RulesCode L t) : Prop :=
  Forall2 (fun r f => r.name.1 = f.1 ∧ f.2.Ok X r.holds.toClosure) rs fs

section
variable {L : Layout}
open TermTable

theorem RulesCode.Ok.le {X X' : TermTable} {t : Ty} {rs : List (RuleV T t)} {fs : RulesCode L t}
    (h : RulesCode.Ok X rs fs) (hle : X.Le X') : RulesCode.Ok X' rs fs :=
  forall2_imp (fun _ _ h => ⟨h.1, h.2.le hle⟩) h

theorem rels1 {M : SolverModel} {X : TermTable} {a : Ty} (ha : a.isStructureFree T = true)
    (h : (Ty.tuple [a]).isStructureFree T = true) {x : a.den0 T} {cx : Code L a}
    (hx : Smt.Rel (T := T) M L X a (Ty.up a ha x) cx) :
    Smt.Rels (T := T) M L X [a] (Ty.up (.tuple [a]) h (x, ())) (cx, ()) := by
  show Smt.Rel M L X _ (Ty.up (.tuple [a]) h (x, ())).1 cx ∧ True
  erw [Ty.up_tuple _ _ _ ha rfl]; exact ⟨hx, trivial⟩

/-- The rules' definitions: each means its rule's function, and the condition is exact for all the rules' fittings. -/
theorem RuleV.codes_made {t : Ty} (ht : t.termCoded = true) :
    (rs : List (RuleV T t)) → (st : TermTable) →
    MadeOk st ((RuleV.codes L ht rs).run st) fun X a => RulesCode.Ok X rs a.1 ∧ a.2.Valid X ∧
      ∀ M, (X.Holds M a.2 ↔ RuleV.fits L.count rs)
  | [], st => MadeOk.bind (MadeOk.ofB tt_made) fun _ _ _ hc => MadeOk.pure fun X hX =>
    ⟨trivial, (hc X hX).1, fun M => iff_of_true (by simp [Holds, (hc X hX).2 M, Val.toBool])
      (fun _ h => nomatch h)⟩
  | r :: rs, st => by
    simp only [RuleV.codes]
    refine MadeOk.bind (r.holds.toClosure.define_made _ _ st) fun f st1 _ hf => ?_
    refine MadeOk.bind (RuleV.codes_made ht rs st1) fun fc st2 h2 hfc => ?_
    obtain ⟨fs, c2⟩ := fc
    have hf2 := hf _ h2
    have hc2 := hfc _ (Le.refl _)
    refine MadeOk.bind (MadeOk.ofB (B.andT_holds (hf2.1.2.1) hc2.2.1)) fun c st3 h3 hc =>
      MadeOk.pure fun X hX => ?_
    have l2X := h3.trans hX
    obtain ⟨hcv, hce⟩ := hc X hX
    refine ⟨⟨⟨rfl, hf2.le l2X⟩, (hfc X l2X).1⟩, hcv, fun M => ?_⟩
    rw [hce M, (hf2.le l2X).2 M |>.1, (hfc X l2X).2.2 M]
    simp [RuleV.fits]

theorem brokenIn_cons (X : TermTable) (M : SolverModel) (n : String) (b : Tm .bool)
    (rest : List (String × Tm .bool)) :
    brokenIn X M ((n, b) :: rest) = (if (X.den M b.id).toBool then [] else [n]) ++ brokenIn X M rest := by
  cases h : (X.den M b.id).toBool <;> simp [brokenIn, h]

theorem RulesCode.Ok.built {X : TermTable} {t : Ty} {rs : List (RuleV T t)} {fs : RulesCode L t}
    (h : RulesCode.Ok X rs fs) : ∀ f ∈ fs, f.2.Built X := fun f hf => by
  obtain ⟨_, -, hr⟩ := forall2_mem_right h f hf
  exact hr.2.1

/-- The rules applied to a code: each rule's condition by name, and their fitting condition. -/
def RulesCode.apply {a : Ty} {X0 t : TermTable} : (fs : RulesCode L a) → (∀ f ∈ fs, f.2.Built X0) → X0.Le t →
    CodeIn L a t → Grown t fun u => RulesIn u × TmIn u .bool
  | [], _, _, _ => (G.lit true).bind fun _ c => .pure (⟨[], fun _ h => nomatch h⟩, c)
  | (n, _) :: fs, hf, h0, x =>
    (HandlerDef.call (hf _ List.mem_cons_self) h0 x.single).bind fun h1 bc =>
    (RulesCode.apply fs (fun f h => hf f (List.mem_cons_of_mem _ h)) (h0.trans h1) (x.lift h1)).bind fun h2 rc =>
    (G.andT (bc.2.lift h2) rc.2).bind fun h3 c =>
    .pure (⟨(n, bc.1.val) :: rc.1.val, List.forall_mem_cons.2
      ⟨(bc.1.valid.le (h2.trans h3)) _ rfl, fun p hp => (rc.1.valid p hp).le h3⟩⟩, c)

/-- Where every rule's fitting holds, for a value related to the code, the condition is exact for the rules' fittings
at it and, where that holds, the rules each code reports broken are the rules broken at it. -/
theorem RulesCode.apply_keeps {X0 : TermTable} {a : Ty} (ha : a.isStructureFree T = true) : {rs : List (RuleV T a)} →
    {fs : RulesCode L a} → (hfs : RulesCode.Ok X0 rs fs) → {t : TermTable} → (h0 : X0.Le t) → (xc : CodeIn L a t) →
    (RulesCode.apply fs hfs.built h0 xc).Keeps fun X r =>
      ∀ M, RuleV.fits L.count rs → ∀ x, Smt.Rel M L t a (Ty.up a ha x) xc.val →
        (X.Holds M r.2.tm ↔ RuleV.appFits L.count rs x) ∧
        (X.Holds M r.2.tm → brokenIn X M r.1.val = Step.broken (rulesAt rs x))
  | [], [], _, _, _, _ => .bind (G.lit_holds true) fun _ _ hc X hX M _ _ _ =>
    ⟨iff_of_true ((hc X hX M).2 rfl) (fun _ h => nomatch h), fun _ => rfl⟩
  | r :: rs, (n, f) :: fs, ⟨⟨hn, hf⟩, hr⟩, t, h0, xc => by
    simp only [RulesCode.apply]
    refine .bind (HandlerDef.call_exact hf h0 xc.single) fun h1 bc hbc => ?_
    refine .bind (RulesCode.apply_keeps ha hr (h0.trans h1) (xc.lift h1)) fun h2 rc hrc => ?_
    refine .bind (G.andT_holds _ _) fun h3 c hc => fun X hX M hfits x hx => ?_
    have hargs : (Ty.tuple [a]).isStructureFree T = true := by simp [ha]
    obtain ⟨e1, e2⟩ := hbc X (h2.trans (h3.trans hX)) M (((hf.2 M).1).2 (hfits r List.mem_cons_self)) _
      (rels1 ha hargs hx)
    obtain ⟨e3, e4⟩ := hrc X (h3.trans hX) M (fun r' h' => hfits r' (List.mem_cons_of_mem _ h')) x (hx.le h1)
    have hb1v : X.Holds M bc.2.tm → X.den M (Tm.id (s := .bool) bc.1.val) = .bool (Ty.toBool (r.holds.fn (x, ()))) :=
      fun h => by
        have hb := e2 h
        rw [← Ty.up_down _ r.holds.ht r.holds.eval] at hb
        erw [Ty.up_fn _ Ty.bool _ hargs rfl] at hb
        exact (relV_bool _ _).1 hb.2
    dsimp only [Grown.pure]
    rw [hc X hX M, TmIn.lift_tm]
    refine ⟨?_, fun ⟨h1', h2'⟩ => ?_⟩
    · rw [e1, e3]
      simp only [RuleV.appFits, List.mem_cons, forall_eq_or_imp]
      rfl
    · rw [brokenIn_cons, e4 h2', Step.broken_rulesAt_eq, Step.broken_rulesAt_eq, hb1v h1']
      dsimp only at hn
      subst hn
      cases hv : Ty.toBool (r.holds.fn (x, ())) <;> simp [Val.toBool, hv]
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => h.elim

/-- `apply` on a term. -/
def RulesCode.applyIn {a : Ty} (hat : a.termCoded = true) {rs : List (RuleV T a)} {X0 : TermTable} {fs : RulesCode L a}
    (hfs : RulesCode.Ok X0 rs fs) {t : TermTable} (h0 : X0.Le t) (x : TmIn t (L.sort a)) :
    Grown t (fun u => RulesIn u × TmIn u .bool) :=
  RulesCode.apply fs hfs.built h0 (CodeIn.ofTerm hat x)

theorem RulesCode.applyIn_keeps {a : Ty} (ha : a.isStructureFree T = true) {hat : a.termCoded = true}
    {rs : List (RuleV T a)} {X0 : TermTable} {fs : RulesCode L a} (hfs : RulesCode.Ok X0 rs fs) {t : TermTable}
    (h0 : X0.Le t) (x : TmIn t (L.sort a)) :
    (RulesCode.applyIn hat hfs h0 x).Keeps fun X r =>
      ∀ M, RuleV.fits L.count rs → ∀ y, RelV (T := T) L a (Ty.up _ ha y) (X.den M x.id) →
        (X.Holds M r.2.tm ↔ RuleV.appFits L.count rs y) ∧
        (X.Holds M r.2.tm → brokenIn X M r.1.val = Step.broken (rulesAt rs y)) :=
  (RulesCode.apply_keeps ha hfs h0 _).mono fun X hX h M hf y hy => h M hf y ((CodeIn.ofTerm_rel x (.refl _)).2 (by
    rw [← TermTable.den_le ((Grown.le _).trans hX) M x.valid.1]; exact hy))

end

end Tazuna.Smt
