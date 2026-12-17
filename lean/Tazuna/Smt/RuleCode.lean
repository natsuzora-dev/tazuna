import Tazuna.Smt.EncodeExact

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- Each rule's name and the definition of its function. -/
abbrev RulesCode (L : Layout) (t : Ty) := List (String × HandlerDef L [t] .bool)

def _root_.Tazuna.Ir.RuleV.codes (L : Layout) {t : Ty} (ht : t.termCoded = true) :
    List (RuleV T t) → Except EncodeGap (RulesCode L t × Term .bool)
  | [] => .ok ([], tt)
  | r :: rs => do
    let f ← r.holds.define L (by simp [ht]) rfl
    let (fs, c2) ← Tazuna.Ir.RuleV.codes L ht rs
    pure ((r.name.1, f) :: fs, andT f.fits c2)

def RulesCode.apply {L : Layout} {t : Ty} (x : Code L t) : RulesCode L t → List (String × Term .bool) × Term .bool
  | [] => ([], tt)
  | (n, f) :: fs =>
    let (b, c1) := f.call (x, ())
    let (rest, c2) := RulesCode.apply x fs
    ((n, b) :: rest, andT c1 c2)

def brokenIn (M : SolverModel) (rules : List (String × Term .bool)) : List String :=
  rules.filterMap fun (n, b) => if (b.denote M).toBool then none else some n

def _root_.Tazuna.Ir.RuleV.fits (S : Ty → Nat) {t : Ty} (rs : List (RuleV T t)) : Prop := ∀ r ∈ rs, (r.holds.fits S).1

def _root_.Tazuna.Ir.RuleV.appFits (S : Ty → Nat) {t : Ty} (rs : List (RuleV T t)) (x : t.den0 T) : Prop :=
  ∀ r ∈ rs, r.holds.appFits S (x, ())

def RulesCode.Rel (M : SolverModel) (L : Layout) {t : Ty} (rs : List (RuleV T t)) (fs : RulesCode L t) : Prop :=
  Forall2 (fun r f => r.name.1 = f.1 ∧ Smt.Rel (T := T) M L _ (Ty.up _ r.holds.ht r.holds.fn) f.2.code) rs fs

section
variable {M : SolverModel} {L : Layout}

theorem rels1 {a : Ty} (ha : a.isStructureFree T = true) (h : (Ty.tuple [a]).isStructureFree T = true) {x : a.den0 T} {cx : Code L a}
    (hx : Smt.Rel (T := T) M L a (Ty.up a ha x) cx) : Smt.Rels (T := T) M L [a] (Ty.up (.tuple [a]) h (x, ())) (cx, ()) := by
  show Smt.Rel M L _ (Ty.up (.tuple [a]) h (x, ())).1 cx ∧ True
  erw [Ty.up_tuple _ _ _ ha rfl]; exact ⟨hx, trivial⟩

theorem RuleV.codes_rel {t : Ty} {ht : t.termCoded = true} : {rs : List (RuleV T t)} → {fs : RulesCode L t} → {c : Term .bool} →
    RuleV.codes L ht rs = .ok (fs, c) → Holds M c → RulesCode.Rel M L rs fs
  | [], _, _, h, _ => by cases h; trivial
  | r :: rs, _, _, h, hc => by
    obtain ⟨f, h1, h⟩ := bind_ok.1 h
    replace h1 := Closure.define_code _ h1
    obtain ⟨⟨fs, c2⟩, h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    obtain ⟨hc1, hc2⟩ := (holds_andT _ _).1 hc
    exact ⟨⟨rfl, r.holds.code_fn h1 hc1⟩, RuleV.codes_rel h2 hc2⟩

theorem RuleV.codes_exact {t : Ty} {ht : t.termCoded = true} : {rs : List (RuleV T t)} → {fs : RulesCode L t} → {c : Term .bool} →
    RuleV.codes L ht rs = .ok (fs, c) → (Holds M c ↔ RuleV.fits L.count rs)
  | [], _, _, h => by cases h; exact iff_of_true holds_tt (fun _ h => nomatch h)
  | r :: rs, _, _, h => by
    obtain ⟨f, h1, h⟩ := bind_ok.1 h
    replace h1 := Closure.define_code _ h1
    obtain ⟨⟨fs, c2⟩, h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    rw [holds_andT, (r.holds.code_exact (M := M) h1).1, RuleV.codes_exact h2]
    simp [RuleV.fits]

theorem brokenIn_cons (n : String) (b : Term .bool) (rest : List (String × Term .bool)) :
    brokenIn M ((n, b) :: rest) = (if (b.denote M).toBool then [] else [n]) ++ brokenIn M rest := by
  cases h : (b.denote M).toBool <;> simp [brokenIn, h]

theorem RulesCode.apply_broken {t : Ty} (ht : t.isStructureFree T = true) (x : t.den0 T) {xc : Code L t}
    (hx : Smt.Rel (T := T) M L t (Ty.up t ht x) xc) : {rs : List (RuleV T t)} → {fs : RulesCode L t} → RulesCode.Rel M L rs fs →
    {out : List (String × Term .bool)} → {c : Term .bool} → RulesCode.apply xc fs = (out, c) → Holds M c →
    brokenIn M out = Step.broken (rulesAt rs x)
  | [], [], _, _, _, h, _ => by cases h; rfl
  | r :: rs, (n, f) :: fs, ⟨⟨hn, hf⟩, hr⟩, _, _, h, hc => by
    simp only [RulesCode.apply] at h
    generalize h1' : f.call (xc, ()) = bc at h
    generalize h2 : RulesCode.apply xc fs = rc at h
    obtain ⟨b, c1⟩ := bc
    obtain ⟨rest, c2⟩ := rc
    have h1 : f.code (xc, ()) = .ok (b, c1) := congrArg Except.ok h1'
    cases h
    obtain ⟨hc1, hc2⟩ := (holds_andT _ _).1 hc
    have hargs : (Ty.tuple [t]).isStructureFree T = true := by simp [ht]
    have hb := hf _ (xc, ()) (rels1 ht hargs hx) b c1 h1 hc1
    erw [Ty.up_fn _ Ty.bool _ hargs rfl] at hb
    have hbv : b.denote M = .bool (Ty.toBool (r.holds.fn (x, ()))) := (rel_bool _ _).1 hb
    rw [brokenIn_cons, RulesCode.apply_broken ht x hx hr h2 hc2, Step.broken_rulesAt_eq, Step.broken_rulesAt_eq]
    dsimp only at hn
    subst hn
    rw [hbv]
    cases hv : Ty.toBool (r.holds.fn (x, ())) <;> simp [Val.toBool, hv]
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => h.elim

theorem RulesCode.apply_exact {t : Ty} (ht : t.isStructureFree T = true) (hnf : t.isFn = false) (x : t.den0 T) {xc : Code L t} {htc : t.termCoded = true}
    (hx : Smt.Rel (T := T) M L t (Ty.up t ht x) xc) : {rs : List (RuleV T t)} → {fs : RulesCode L t} → {c0 : Term .bool} →
    RuleV.codes L htc rs = .ok (fs, c0) → Holds M c0 →
    {out : List (String × Term .bool)} → {c : Term .bool} → RulesCode.apply xc fs = (out, c) →
    (Holds M c ↔ RuleV.appFits L.count rs x)
  | [], _, _, h0, _, _, _, h => by
    cases h0; cases h; exact iff_of_true holds_tt (fun _ h => nomatch h)
  | r :: rs, _, _, h0, hc0, _, _, h => by
    obtain ⟨f, h01, h0⟩ := bind_ok.1 h0
    replace h01 := Closure.define_code _ h01
    obtain ⟨⟨fs, c2⟩, h02, h0⟩ := bind_ok.1 h0
    cases pure_ok.1 h0
    obtain ⟨hc01, hc02⟩ := (holds_andT _ _).1 hc0
    simp only [RulesCode.apply] at h
    generalize h1' : f.call (xc, ()) = bc at h
    generalize h2 : RulesCode.apply xc fs = rc at h
    obtain ⟨b, c1'⟩ := bc
    obtain ⟨rest, c2'⟩ := rc
    have h1 : f.code (xc, ()) = .ok (b, c1') := congrArg Except.ok h1'
    cases h
    have hargs : (Ty.tuple [t]).isStructureFree T = true := by simp [ht]
    have e1 := r.holds.app_exact h01 hc01 (by simpa using hnf) (x, ()) (xc, ())
      (by erw [Ty.up_tuple _ _ _ ht rfl]; exact ⟨hx, trivial⟩) h1
    rw [holds_andT, e1, RulesCode.apply_exact ht hnf x hx h02 hc02 h2]
    simp [RuleV.appFits]

end

end Tazuna.Smt
