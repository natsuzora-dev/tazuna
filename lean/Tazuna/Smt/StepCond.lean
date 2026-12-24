import Tazuna.Smt.Admit

/-! A step's condition is kept with a second one, `free`, that leaves out what the invariants add to it: that their
functions fit after the step. It holds wherever the condition does, so a question under it speaks for the question
under the condition, and an invariant added to the spec leaves its text as it was. -/

namespace Tazuna.Smt

/-- A step's condition, and what is left of it without the invariants' side conditions. -/
structure StepCondIn (t : TermTable) where
  full : TmIn t .bool
  free : TmIn t .bool
  frees : ∀ X, t.Le X → ∀ M, X.Holds M full.tm → X.Holds M free.tm

namespace StepCondIn

variable {t : TermTable}

def lift {t' : TermTable} (k : StepCondIn t) (h : t.Le t') : StepCondIn t' :=
  ⟨k.full.lift h, k.free.lift h, fun X hX => k.frees X (h.trans hX)⟩

/-- `c`, and the invariants' side conditions `ri` and the instance checks' `rk`, which only the full condition keeps. -/
def withRules (rk ri c : TmIn t .bool) : Build t StepCondIn :=
  let a := G.andT rk c
  let b := G.andT (ri.lift a.le) a.val
  ⟨b.tab, a.le.trans b.le, b.val, c.lift (a.le.trans b.le), fun X hX M h =>
    ((G.andT_holds _ _ X (b.le.trans hX) M).1 ((G.andT_holds _ _ X hX M).1 h).2).2⟩

theorem withRules_holds (rk ri c : TmIn t .bool) :
    (withRules rk ri c).Keeps fun X r => ∀ M, X.Holds M r.full.tm ↔ X.Holds M ri.tm ∧ X.Holds M rk.tm ∧ X.Holds M c.tm :=
  fun X hX M => (G.andT_holds _ _ X hX M).trans
    (and_congr_right fun _ => G.andT_holds _ _ X ((G.andT (ri.lift _) _).le.trans hX) M)

/-- What an encoder puts a condition under: the term it builds of one, and `P`, what that says of it, which grows with
the condition. -/
structure Under (t : TermTable) where
  P : TermTable → SolverModel → Prop → Prop
  build : {u : TermTable} → t.Le u → TmIn u .bool → Build u (TmIn · .bool)
  mono : ∀ X M {p q}, (p → q) → P X M p → P X M q
  means : ∀ {u : TermTable} (h : t.Le u) (x : TmIn u .bool),
    (build h x).Keeps fun X r => ∀ M, X.Holds M r.tm ↔ P X M (X.Holds M x.tm)

/-- Both conditions put under `f`. -/
def under (k : StepCondIn t) (f : Under t) : Build t StepCondIn :=
  let a := f.build (.refl t) k.full
  let b := f.build a.le (k.free.lift a.le)
  ⟨b.tab, a.le.trans b.le, a.val.lift b.le, b.val, fun X hX M h =>
    (f.means _ _ X hX M).2 (f.mono X M (k.frees X (a.le.trans (b.le.trans hX)) M) ((f.means _ _ X (b.le.trans hX) M).1 h))⟩

theorem under_holds (k : StepCondIn t) (f : Under t) :
    (k.under f).Keeps fun X r => ∀ M, X.Holds M r.full.tm ↔ f.P X M (X.Holds M k.full.tm) :=
  fun X hX => f.means _ _ X ((f.build _ (k.free.lift _)).le.trans hX)

/-- `c`, and the condition. -/
def and (c : TmIn t .bool) (k : StepCondIn t) : Build t StepCondIn := k.under
  { P := fun X M p => X.Holds M c.tm ∧ p
    build := fun h x => G.andT (c.lift h) x
    mono := fun _ _ _ _ h => And.imp_right h
    means := fun _ _ => G.andT_holds _ _ }

theorem and_holds (c : TmIn t .bool) (k : StepCondIn t) :
    (k.and c).Keeps fun X r => ∀ M, X.Holds M r.full.tm ↔ X.Holds M c.tm ∧ X.Holds M k.full.tm :=
  under_holds _ _

/-- The condition where `c` holds. -/
def when (c : TmIn t .bool) (k : StepCondIn t) : Build t StepCondIn := k.under
  { P := fun X M p => X.Holds M c.tm → p
    build := fun h x => (G.lit true).bind fun h1 tt => G.ite (c.lift (h.trans h1)) (x.lift h1) tt
    mono := fun _ _ _ _ h g hc => h (g hc)
    means := fun _ _ => Build.Keeps.bind (G.lit_holds _) fun _ _ ht => (G.ite_holds _ _ _).mono fun X hX hr M => by
      rw [hr M]; simp [(ht X ((G.ite _ _ _).le.trans hX) M).2 rfl] }

theorem when_holds (c : TmIn t .bool) (k : StepCondIn t) :
    (k.when c).Keeps fun X r => ∀ M, X.Holds M r.full.tm ↔ (X.Holds M c.tm → X.Holds M k.full.tm) :=
  under_holds _ _

/-- The condition where `c` does not hold. -/
def whenNot (c : TmIn t .bool) (k : StepCondIn t) : Build t StepCondIn := k.under
  { P := fun X M p => ¬ X.Holds M c.tm → p
    build := fun h x => (G.lit true).bind fun h1 tt => G.ite (c.lift (h.trans h1)) tt (x.lift h1)
    mono := fun _ _ _ _ h g hc => h (g hc)
    means := fun _ _ => Build.Keeps.bind (G.lit_holds _) fun _ _ ht => (G.ite_holds _ _ _).mono fun X hX hr M => by
      rw [hr M]; simp [(ht X ((G.ite _ _ _).le.trans hX) M).2 rfl] }

theorem whenNot_holds (c : TmIn t .bool) (k : StepCondIn t) :
    (k.whenNot c).Keeps fun X r => ∀ M, X.Holds M r.full.tm ↔ (¬ X.Holds M c.tm → X.Holds M k.full.tm) :=
  under_holds _ _

/-- The condition behind an admission (`AdmitIn.gate`). -/
def gate (a : AdmitIn t) (c : TmIn t .bool) (k : StepCondIn t) : Build t StepCondIn := k.under
  { P := fun X M p => X.Holds M a.val.callerOk → X.Holds M c.tm ∧ (brokenIn X M a.val.rules = [] → p)
    build := fun h x => AdmitIn.gate (a.lift h) (c.lift h) x
    mono := fun _ _ _ _ h g hc => ⟨(g hc).1, fun hb => h ((g hc).2 hb)⟩
    means := fun _ _ => AdmitIn.gate_keeps _ _ _ }

theorem gate_holds (a : AdmitIn t) (c : TmIn t .bool) (k : StepCondIn t) :
    (k.gate a c).Keeps fun X r => ∀ M, X.Holds M r.full.tm ↔ (X.Holds M a.val.callerOk →
      X.Holds M c.tm ∧ (brokenIn X M a.val.rules = [] → X.Holds M k.full.tm)) :=
  under_holds _ _

end StepCondIn

end Tazuna.Smt
