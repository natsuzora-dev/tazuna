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

def RulesCode.apply {L : Layout} {t : Ty} (x : Code L t) : RulesCode L t → B (List (String × Tm .bool) × Tm .bool)
  | [] => do pure ([], ← tt)
  | (n, f) :: fs => do
    let (b, c1) ← f.call (x, ())
    let (rest, c2) ← RulesCode.apply x fs
    pure ((n, b) :: rest, ← B.andT c1 c2)

noncomputable def brokenIn (X : TermTable) (M : SolverModel) (rules : List (String × Tm .bool)) : List String :=
  rules.filterMap fun (n, b) => if (X.den M b.id).toBool then none else some n

/-- Named rule conditions in `u`: the plain list with one proof. -/
structure RulesIn (u : TermTable) where
  val : List (String × Tm .bool)
  valid : ∀ p ∈ val, p.2.Valid u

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

/-- The rules applied to a code: where every rule's fitting holds, for a value related to the code, the condition is
exact for the rules' fittings at it and, where that holds, the rules each code reports broken are the rules broken
at it. -/
theorem RulesCode.apply_made {X : TermTable} {t : Ty} (ht : t.isStructureFree T = true) {rs : List (RuleV T t)}
    {fs : RulesCode L t} (hfs : RulesCode.Ok X rs fs) {st : TermTable} (hX : X.Le st) {xc : Code L t}
    (hxc : Code.Valid st t xc) :
    Made st (RulesCode.apply xc fs st) fun T' a => a.2.Valid T' ∧ (∀ p ∈ a.1, p.2.Valid T') ∧
      ∀ M, RuleV.fits L.count rs → ∀ x, Smt.Rel M L st t (Ty.up t ht x) xc →
        (T'.Holds M a.2 ↔ RuleV.appFits L.count rs x) ∧
        (T'.Holds M a.2 → brokenIn T' M a.1 = Step.broken (rulesAt rs x)) := by
  match rs, fs, hfs with
  | [], [], _ =>
    exact Made.bind' tt_made fun c _ _ hc => Made.pure' fun T' hT => ⟨(hc T' hT).1, fun _ h => (nomatch h),
      fun M _ x _ => ⟨iff_of_true (by simp [Holds, (hc T' hT).2 M, Val.toBool]) (fun _ h => nomatch h),
        fun _ => rfl⟩⟩
  | r :: rs, (n, f) :: fs, ⟨⟨hn, hf⟩, hr⟩ =>
    simp only [RulesCode.apply]
    have hcall := HandlerDef.call_exact hf hX (cs := (xc, ())) ⟨hxc, trivial⟩
    refine Made.bind' hcall fun bc st1 h1 hbc => ?_
    obtain ⟨b, c1⟩ := bc
    have hb1 := hbc _ (Le.refl _)
    refine Made.bind' (RulesCode.apply_made ht hr (hX.trans h1) (hxc.le h1)) fun rc st2 h2 hrc => ?_
    obtain ⟨rest, c2⟩ := rc
    have hr2 := hrc _ (Le.refl _)
    refine Made.bind' (B.andT_holds (hb1.2.1.le h2) hr2.1) fun c _ h3 hc => Made.pure' fun T' hT => ?_
    have l2T := h3.trans hT
    obtain ⟨hcv, hce⟩ := hc T' hT
    obtain ⟨hrv, hps, hre⟩ := hrc T' l2T
    obtain ⟨hbv, hcv1, hbe⟩ := hbc T' (h2.trans l2T)
    refine ⟨hcv, fun p hp => ?_, fun M hfits x hx => ?_⟩
    · rcases List.mem_cons.1 hp with e | hp
      · subst e; exact hbv b rfl
      · exact hps p hp
    have hargs : (Ty.tuple [t]).isStructureFree T = true := by simp [ht]
    have hfr : X.Holds M f.fits := ((hf.2 M).1).2 (hfits r List.mem_cons_self)
    obtain ⟨e1, e2⟩ := hbe M hfr _ (rels1 ht hargs hx)
    obtain ⟨e3, e4⟩ := hre M (fun r' h' => hfits r' (List.mem_cons_of_mem _ h')) x (hx.le h1)
    have hb1v : T'.Holds M c1 → T'.den M b.id = .bool (Ty.toBool (r.holds.fn (x, ()))) := fun h => by
      have hb := e2 h
      rw [← Ty.up_down _ r.holds.ht r.holds.eval] at hb
      erw [Ty.up_fn _ Ty.bool _ hargs rfl] at hb
      exact (relV_bool _ _).1 hb.2
    rw [hce M]
    refine ⟨?_, fun ⟨h1', h2'⟩ => ?_⟩
    · rw [e1, e3]
      simp only [RuleV.appFits, List.mem_cons, forall_eq_or_imp]
      rfl
    · rw [brokenIn_cons, e4 h2', Step.broken_rulesAt_eq, Step.broken_rulesAt_eq, hb1v h1']
      dsimp only at hn
      subst hn
      cases hv : Ty.toBool (r.holds.fn (x, ())) <;> simp [Val.toBool, hv]
  | [], _ :: _, h | _ :: _, [], h => exact h.elim

end

end Tazuna.Smt
