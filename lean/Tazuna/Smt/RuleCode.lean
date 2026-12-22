import Tazuna.Smt.Reports

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir BuildE

/-- Each rule's name and the definition of its function. -/
abbrev RulesCode (L : Layout) (t : Ty) := List (String × HandlerDef L [t] .bool)

noncomputable def brokenIn (X : TermTable) (M : SolverModel) (rules : List (String × Tm .bool)) : List String :=
  rules.filterMap fun (n, b) => if (X.den M b.id).toBool then none else some n

/-- The term of a condition named by an `α` is in `t`. -/
def RuleValid {α : Type} (t : TermTable) (p : α × Tm .bool) : Prop := p.2.Valid t

instance {α : Type} : Stays (RuleValid (α := α)) := ⟨fun h hle => Tm.Valid.le h hle⟩

/-- Named rule conditions in `u`: the plain list with one proof. -/
abbrev RulesIn := In (AllIn (RuleValid (α := String)))

/-- Whether every rule holds. -/
def RulesIn.all {t : TermTable} (r : RulesIn t) : Build t (TmIn · .bool) := G.allT (r.val.map (·.2)) fun _ h =>
  have ⟨p, hp, e⟩ := List.mem_map.1 h; e ▸ r.valid p hp

theorem RulesIn.all_holds {t : TermTable} (r : RulesIn t) :
    r.all.Keeps fun X a => ∀ M, X.Holds M a.tm ↔ ∀ p ∈ r.val, X.Holds M p.2 :=
  (G.allT_holds _ _).mono fun _ _ h M => (h M).trans List.forall_mem_map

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

theorem rels1 {M : SolverModel} {X t : TermTable} {a : Ty} (ha : a.isStructureFree T = true)
    (h : (Ty.tuple [a]).isStructureFree T = true) {x : a.den0 T} {cx : CodeIn L a t}
    (hx : Smt.Rel (T := T) M L X a (Ty.up a ha x) cx.val) :
    Smt.Rels (T := T) M L X [a] (Ty.up (.tuple [a]) h (x, ())) cx.single.val := by
  show Smt.Rel M L X _ (Ty.up (.tuple [a]) h (x, ())).1 cx.val ∧ True
  erw [Ty.up_tuple _ _ _ ha rfl]; exact ⟨hx, trivial⟩

instance {Γ ps : List Ty} {r : Ty} {f : StructureFreeSite T Γ (.fn ps r)} : Stays fun X (d : SiteDef T L Γ ps r) => SiteDef.Ok X f d := ⟨.le⟩

instance {ps : List Ty} {r : Ty} {f : Closure T (.fn ps r)} : Stays fun X (d : HandlerDef L ps r) => d.Ok X f := ⟨.le⟩

/-- The definition's condition, exact for its closure's fitting. -/
@[inline] def DefIn.fits {ps : List Ty} {r : Ty} {f : Closure T (.fn ps r)} {t : TermTable}
    (d : In (fun X (d : HandlerDef L ps r) => d.Ok X f) t) : Exact (f.fits L.count).1 t :=
  ⟨d.val.fits, d.valid.built.fits, fun M => (d.valid.means M).1⟩

/-- The rules' definitions, each its rule's function, with a condition exact for all the rules' fittings. -/
def _root_.Tazuna.Ir.RuleV.codes (L : Layout) {a : Ty} (ha : a.termCoded = true) : (rs : List (RuleV T a)) → {t : TermTable} →
    BuildE t (In fun X (r : RulesCode L a × Tm .bool) => RulesCode.Ok X rs r.1 ∧ Decides (RuleV.fits L.count rs) X r.2)
  | [], _ => ofG (Exact.true.bind fun _ c => .pure ⟨([], c.val), trivial, (c.of_iff (iff_of_true trivial fun _ h => nomatch h)).valid⟩)
  | r :: rs, _ => bindE (r.holds.define L (by simp [ha]) rfl) fun _ f => bindE (Tazuna.Ir.RuleV.codes L ha rs) fun h1 fs =>
    ofG (((DefIn.fits (f.lift h1)).and ⟨fs.val.2, fs.valid.2⟩).bind fun h2 c =>
      .pure ⟨((r.name.1, f.val) :: fs.val.1, c.val), ⟨⟨rfl, f.valid.le (by le_chain)⟩, fs.valid.1.le h2⟩,
        (c.of_iff (by simp only [RuleV.fits, List.mem_cons, forall_eq_or_imp])).valid⟩)

theorem brokenIn_cons (X : TermTable) (M : SolverModel) (n : String) (b : Tm .bool)
    (rest : List (String × Tm .bool)) :
    brokenIn X M ((n, b) :: rest) = (if (X.den M b.id).toBool then [] else [n]) ++ brokenIn X M rest := by
  cases h : (X.den M b.id).toBool <;> simp [brokenIn, h]

theorem RulesCode.Ok.built {X : TermTable} {t : Ty} {rs : List (RuleV T t)} {fs : RulesCode L t}
    (h : RulesCode.Ok X rs fs) : ∀ f ∈ fs, f.2.Built X := fun f hf => by
  obtain ⟨_, -, hr⟩ := forall2_mem_right h f hf
  exact hr.2.built

/-- The rules applied to a code: each rule's condition by name, and their fitting condition. -/
def RulesCode.apply {a : Ty} {X0 t : TermTable} : (fs : RulesCode L a) → (∀ f ∈ fs, f.2.Built X0) → X0.Le t →
    CodeIn L a t → Build t fun u => RulesIn u × TmIn u .bool
  | [], _, _, _ => (G.lit true).bind fun _ c => .pure (⟨[], fun _ h => nomatch h⟩, c)
  | (n, _) :: fs, hf, h0, x =>
    (HandlerDef.call (hf _ List.mem_cons_self) h0 x.single).bind fun h1 bc =>
    (RulesCode.apply fs (fun f h => hf f (List.mem_cons_of_mem _ h)) (by le_chain) (x.lift h1)).bind fun h2 rc =>
    (G.andT (bc.2.lift h2) rc.2).bind fun h3 c =>
    .pure (⟨(n, (bc.1.term rfl).tm) :: rc.1.val, List.forall_mem_cons.2
      ⟨(bc.1.term rfl).valid.le (by le_chain), fun p hp => (rc.1.valid p hp).le h3⟩⟩, c)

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
    refine .bind (RulesCode.apply_keeps ha hr (by le_chain) (xc.lift h1)) fun h2 rc hrc => ?_
    refine .bind (G.andT_holds _ _) fun h3 c hc => fun X hX M hfits x hx => ?_
    have hargs : (Ty.tuple [a]).isStructureFree T = true := by simp [ha]
    obtain ⟨e1, e2⟩ := hbc X (by le_chain) M (((hf.means M).1).2 (hfits r List.mem_cons_self)) _
      (rels1 ha hargs hx)
    obtain ⟨e3, e4⟩ := hrc X (by le_chain) M (fun r' h' => hfits r' (List.mem_cons_of_mem _ h')) x (hx.le h1)
    have hb1v : X.Holds M bc.2.tm → X.den M (bc.1.term rfl).id = .bool (Ty.toBool (r.holds.fn (x, ()))) :=
      fun h => by
        have hb := e2 h
        rw [← Ty.up_down _ r.holds.ht r.holds.eval] at hb
        erw [Ty.up_fn _ Ty.bool _ hargs rfl] at hb
        exact (relV_bool _ _).1 ((rel_term rfl _ (by le_chain)).1 hb)
    dsimp only [Build.pure]
    rw [hc X hX M, TmIn.lift_tm]
    refine ⟨?_, fun ⟨h1', h2'⟩ => ?_⟩
    · rw [e1, e3]
      simp only [RuleV.appFits, List.mem_cons, forall_eq_or_imp]
      rfl
    · rw [brokenIn_cons, e4 h2', Step.broken_rulesAt_eq, Step.broken_rulesAt_eq]
      erw [hb1v h1']
      dsimp only at hn
      subst hn
      cases hv : Ty.toBool (r.holds.fn (x, ())) <;> simp [Val.toBool, hv]
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => h.elim

/-- `apply` on a term. -/
def RulesCode.applyIn {a : Ty} (hat : a.termCoded = true) {rs : List (RuleV T a)} {X0 : TermTable} {fs : RulesCode L a}
    (hfs : RulesCode.Ok X0 rs fs) {t : TermTable} (h0 : X0.Le t) (x : TmIn t (L.sort a)) :
    Build t (fun u => RulesIn u × TmIn u .bool) :=
  RulesCode.apply fs hfs.built h0 (CodeIn.ofTerm hat x)

theorem RulesCode.applyIn_keeps {a : Ty} (ha : a.isStructureFree T = true) {hat : a.termCoded = true}
    {rs : List (RuleV T a)} {X0 : TermTable} {fs : RulesCode L a} (hfs : RulesCode.Ok X0 rs fs) {t : TermTable}
    (h0 : X0.Le t) (x : TmIn t (L.sort a)) :
    (RulesCode.applyIn hat hfs h0 x).Keeps fun X r =>
      ∀ M, RuleV.fits L.count rs → ∀ y, RelV (T := T) L a (Ty.up _ ha y) (X.den M x.id) →
        (X.Holds M r.2.tm ↔ RuleV.appFits L.count rs y) ∧
        (X.Holds M r.2.tm → brokenIn X M r.1.val = Step.broken (rulesAt rs y)) :=
  (RulesCode.apply_keeps ha hfs h0 _).mono fun X hX h M hf y hy => h M hf y ((rel_ofTerm (.refl _)).2 (by
    rw [← TermTable.den_le ((Build.le _).trans hX) M x.valid.1]; exact hy))

end

end Tazuna.Smt
