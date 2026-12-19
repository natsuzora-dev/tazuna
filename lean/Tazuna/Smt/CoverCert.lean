import Tazuna.Smt.Break

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

inductive CoverCert where
  | unsat
  | settled
  | split (cs : List CoverCert)

mutual
def CoverCert.check (v : ServiceV T) (d : Nat) (settled asked : List (PickKind v) → Bool) :
    CoverCert → List (PickKind v) → Bool
  | .unsat, ps => decide (ps.length ≤ d) && asked ps
  | .settled, ps => decide (ps.length ≤ d) && settled ps
  | .split cs, ps => decide (ps.length < d) && cs.length == (PickKind.all v).length &&
    CoverCert.checkAll v d settled asked cs (PickKind.all v) ps

def CoverCert.checkAll (v : ServiceV T) (d : Nat) (settled asked : List (PickKind v) → Bool) :
    List CoverCert → List (PickKind v) → List (PickKind v) → Bool
  | c :: cs, k :: ks, ps => c.check v d settled asked (k :: ps) && CoverCert.checkAll v d settled asked cs ks ps
  | _, _, _ => true
end

mutual
def CoverCert.unsats (v : ServiceV T) : CoverCert → List (PickKind v) → List (List (PickKind v))
  | .unsat, ps => [ps]
  | .settled, _ => []
  | .split cs, ps => CoverCert.unsatsAll v cs (PickKind.all v) ps

def CoverCert.unsatsAll (v : ServiceV T) : List CoverCert → List (PickKind v) → List (PickKind v) →
    List (List (PickKind v))
  | c :: cs, k :: ks, ps => c.unsats v (k :: ps) ++ CoverCert.unsatsAll v cs ks ps
  | _, _, _ => []
end

section
variable {v : ServiceV T} {d : Nat} {Leaf : List (PickKind v) → Prop} {Dead : PickKind v → Prop}
  {settled asked : List (PickKind v) → Bool} {Answered : List (PickKind v) → Prop}

mutual
theorem CoverCert.cover (hs : ∀ ps, ps.length ≤ d → settled ps = true → Cover v d Leaf Dead ps)
    (ha : ∀ ps, ps.length ≤ d → asked ps = true → Answered ps → Cover v d Leaf Dead ps) :
    (c : CoverCert) → (ps : List (PickKind v)) → c.check v d settled asked ps = true →
    (∀ q ∈ c.unsats v ps, Answered q) → Cover v d Leaf Dead ps
  | .unsat, ps, h, hu => by
    simp only [CoverCert.check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ha ps h.1 h.2 (hu ps (by simp [CoverCert.unsats]))
  | .settled, ps, h, _ => by
    simp only [CoverCert.check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact hs ps h.1 h.2
  | .split cs, ps, h, hu => by
    simp only [CoverCert.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hlt, hn⟩, hall⟩ := h
    exact .split hlt fun k => CoverCert.coverAll hs ha cs (PickKind.all v) ps hn hall
      (fun q hq => hu q (by simpa [CoverCert.unsats] using hq)) k k.mem_all

theorem CoverCert.coverAll (hs : ∀ ps, ps.length ≤ d → settled ps = true → Cover v d Leaf Dead ps)
    (ha : ∀ ps, ps.length ≤ d → asked ps = true → Answered ps → Cover v d Leaf Dead ps) :
    (cs : List CoverCert) → (ks ps : List (PickKind v)) → cs.length = ks.length →
    CoverCert.checkAll v d settled asked cs ks ps = true →
    (∀ q ∈ CoverCert.unsatsAll v cs ks ps, Answered q) → ∀ k ∈ ks, Cover v d Leaf Dead (k :: ps)
  | [], [], _, _, _, _, _, hk => by cases hk
  | [], _ :: _, _, hl, _, _, _, _ | _ :: _, [], _, hl, _, _, _, _ => by simp at hl
  | c :: cs, k' :: ks, ps, hl, h, hu, k, hk => by
    simp only [CoverCert.checkAll, Bool.and_eq_true] at h
    simp only [CoverCert.unsatsAll, List.mem_append] at hu
    rcases List.mem_cons.1 hk with rfl | hk
    · exact CoverCert.cover hs ha c (k :: ps) h.1 fun q hq => hu q (.inl hq)
    · exact CoverCert.coverAll hs ha cs ks ps (by simpa using hl) h.2 (fun q hq => hu q (.inr hq)) k hk
end

end

/-- Search's run of each length it built. -/
abbrev DepthBases (L : Layout) (P : List (AnySite T)) (v : ServiceV T) [Runnable v] (chk : Checked P v)
    {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) :=
  (j : Nat) → Option {B : BaseIn L P v senv // depthChain L P v chk senv j = B}

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} [Runnable v] {chk : Checked P v} {lf : LayoutFacts v}
  {senv : ServiceEnv L P v lf}

inductive CubeLeaf where
  | missing
  | settled
  | asks (q : Tm .bool)

def cubeLeaf (cube : CubeFn L P v senv) (base : DepthBases L P v chk senv) (d : Nat)
    (ps : List (PickKind v)) : CubeLeaf :=
  match base (d - ps.length) with
  | none => .missing
  | some Bj =>
    match cube Bj.1 ps with
    | some C =>
      match C.goal with
      | none => .settled
      | some q => .asks q
    | _ => .missing

def depthOk (cube : CubeFn L P v senv) (dead : PickKind v → Bool) (base : DepthBases L P v chk senv) (d : Nat)
    (c : CoverCert) : Bool :=
  match base d with
  | some _ =>
    c.check v d (fun ps => ps.getLast?.any dead || cubeLeaf cube base d ps matches .settled)
      (fun ps => cubeLeaf cube base d ps matches .asks _) []
  | none => false

def certOk (cube : CubeFn L P v senv) (dead : PickKind v → Bool) (base : DepthBases L P v chk senv) :
    Nat → List CoverCert → Bool
  | _, [] => true
  | d, c :: cs => depthOk cube dead base d c && certOk cube dead base (d + 1) cs

def CubeAnswered (cube : CubeFn L P v senv) (base : DepthBases L P v chk senv) (d : Nat) (ps : List (PickKind v)) : Prop :=
  ∀ Bj Bd C q, base (d - ps.length) = some Bj → base d = some Bd →
    cube Bj.1 ps = some C → (h : C.goal = some q) → Unsat L lf.table (cubeAsk Bj.1.base Bd.1.base C.tab q (C.ask_valid h))

theorem depthOk_cover {Dead : PickKind v → Prop} {cube : CubeFn L P v senv} {dead : PickKind v → Bool}
    {base : DepthBases L P v chk senv} {d : Nat}
    (hdead : ∀ k, dead k = true → Dead k) {c : CoverCert} (hok : depthOk cube dead base d c = true)
    (hans : ∀ ps ∈ c.unsats v [], CubeAnswered cube base d ps) : Cover v d (CubeClosed L chk cube d) Dead [] := by
  unfold depthOk at hok
  split at hok
  case h_2 => cases hok
  rename_i Bd hBd
  have hread : ∀ ps l, cubeLeaf cube base d ps = l → l ≠ .missing → ∃ Bj C, base (d - ps.length) = some Bj ∧
      cube Bj.1 ps = some C ∧ (match C.goal with
        | none => .settled
        | some q => .asks q) = l := by
    intro ps l h hl
    subst h
    unfold cubeLeaf at hl ⊢
    split at hl
    · exact absurd rfl hl
    · rename_i Bj hBj
      split at hl
      · rename_i C hC
        exact ⟨Bj, C, hBj, hC, rfl⟩
      · exact absurd rfl hl
  have hleaf : ∀ ps (Bj : {B // depthChain L P v chk senv (d - ps.length) = B}) C,
      base (d - ps.length) = some Bj → cube Bj.1 ps = some C →
      (C.goal = none ∨ ∃ q, ∃ h : C.goal = some q, Unsat L lf.table (cubeAsk Bj.1.base Bd.1.base C.tab q (C.ask_valid h))) →
      CubeClosed L chk cube d ps := fun ps Bj C _ hC hq => ⟨Bj.1, Bd.1, C, Bj.2, Bd.2, hC, hq⟩
  refine CoverCert.cover (Answered := CubeAnswered cube base d) (fun ps hl hs => ?_) (fun ps hl ha hu => ?_) c []
    hok hans
  · rcases Bool.or_eq_true _ _ ▸ hs with hd | hs
    · obtain ⟨k, hk, hd⟩ := (Option.any_eq_true _ _).1 hd
      exact .dead hk (hdead k hd)
    · obtain ⟨Bj, C, hBj, hC, hg⟩ := hread ps _ rfl (by intro h; rw [h] at hs; cases hs)
      rw [← hg] at hs
      cases hgoal : C.goal with
      | some _ => rw [hgoal] at hs; cases hs
      | none => exact .leaf hl (hleaf ps Bj C hBj hC (.inl hgoal))
  · obtain ⟨Bj, C, hBj, hC, hg⟩ := hread ps _ rfl (by intro h; rw [h] at ha; cases ha)
    rw [← hg] at ha
    cases hgoal : C.goal with
    | none => rw [hgoal] at ha; cases ha
    | some q =>
      exact .leaf hl (hleaf ps Bj C hBj hC (.inr ⟨q, hgoal, hu Bj Bd C q hBj hBd hC hgoal⟩))

theorem certOk_cover {Dead : PickKind v → Prop} {cube : CubeFn L P v senv}
    {dead : PickKind v → Bool} {base : DepthBases L P v chk senv} (hdead : ∀ k, dead k = true → Dead k) :
    (d : Nat) → (cs : List CoverCert) → certOk cube dead base d cs = true →
    (∀ i c, cs[i]? = some c → ∀ ps ∈ c.unsats v [], CubeAnswered cube base (d + i) ps) →
    ∀ i < cs.length, Cover v (d + i) (CubeClosed L chk cube (d + i)) Dead []
  | _, [], _, _, i, hi => by simp at hi
  | d, c :: cs, h, hans, i, hi => by
    simp only [certOk, Bool.and_eq_true] at h
    cases i with
    | zero => exact depthOk_cover hdead h.1 (hans 0 c rfl)
    | succ i =>
      have := certOk_cover hdead (d + 1) cs h.2 (fun i c hc => by
        have := hans (i + 1) c (by simpa using hc); rwa [show d + (i + 1) = d + 1 + i by omega] at this) i
        (by simp at hi; omega)
      rwa [show d + 1 + i = d + (i + 1) by omega] at this

end

section
variable (L : Layout) (P : List (AnySite T)) (v : ServiceV T) [Runnable v] (chk : Checked P v) {lf : LayoutFacts v}
    (senv : ServiceEnv L P v lf) (coded : StateCoded L lf)

structure KindAsk where
  inp : SymInput L v lf senv.nT
  ask : StepAsk L v lf inp.stepKind
  eq : stepAsk L P v senv chk coded inp = ask

def kindAsks : List (KindAsk L P v chk senv coded) :=
  (stepInputs v lf senv.nT (stateWidth v)).map fun inp => ⟨inp, _, rfl⟩

variable {L P v chk senv coded}

def KindAsk.mayBreak (g : FaultTarget) (e : KindAsk L P v chk senv coded) (any brk : Bool) : Bool :=
  !any && !e.ask.breakFolds g && !brk

/-- `kindAsks`, built once, then for each whether its step breaks no target (`any`) and whether it breaks no target of
`g` (`brk`). -/
abbrev KindAnswers (L : Layout) (P : List (AnySite T)) (v : ServiceV T) [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (coded : StateCoded L lf) :=
  {xs : List (KindAsk L P v chk senv coded) // xs = kindAsks L P v chk senv coded} × List Bool × List Bool

def KindsAnswered (g : FaultTarget) : KindAnswers L P v chk senv coded → Prop
  | (xs, any, brk) => ∀ e a b, (e, a, b) ∈ xs.1.zip (any.zip brk) →
    (a = true → Unsat L lf.table (e.ask.script .breaksAny)) ∧ (b = true → Unsat L lf.table (e.ask.script (.breaks g)))

def breakDead (g : FaultTarget) : KindAnswers L P v chk senv coded → PickKind v → Bool
  | (xs, any, brk), k => xs.1.length == any.length && xs.1.length == brk.length &&
    (xs.1.zip (any.zip brk)).all fun (e, a, b) => e.inp.kind != k || !e.mayBreak g a b

theorem mem_zip_of_length {α β : Type} {a : α} {xs : List α} {ys : List β} (ha : a ∈ xs)
    (hl : xs.length = ys.length) : ∃ b, (a, b) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  exact ⟨ys[i]'(hl ▸ hi), List.mem_iff_getElem.2 ⟨i, by simp [hi, ← hl], by simp⟩⟩

theorem breakDead_dead (he : v.Equivariant) (hinit : Step.invariants (Step.State.init v) = [])
    (h0 : initFits L lf = true) {g : FaultTarget} {asks : KindAnswers L P v chk senv coded}
    (hans : KindsAnswered g asks) {k : PickKind v} (h : breakDead g asks k = true) :
    BreakDead L chk senv coded g k := by
  match asks, hans, h with
  | (⟨_, rfl⟩, any, brk), hans, h =>
    simp only [breakDead, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨hla, hlb⟩, hall⟩ := h
    refine ⟨he, hinit, h0, fun inp hinp => ?_⟩
    let e : KindAsk L P v chk senv coded := ⟨inp, _, rfl⟩
    have hex : e ∈ kindAsks L P v chk senv coded := List.mem_map_of_mem hinp
    refine ⟨e.ask, e.eq, fun (hk : e.inp.kind = k) => ?_⟩
    obtain ⟨⟨a, b⟩, hab⟩ := mem_zip_of_length (ys := any.zip brk) hex
      (by rw [List.length_zip, ← hla, ← hlb, Nat.min_self])
    have h1 := hall _ hab
    have h2 := hans e a b hab
    simp only [hk, bne_self_eq_false, Bool.false_or, KindAsk.mayBreak, Bool.not_eq_true', Bool.and_eq_false_iff,
      Bool.not_eq_false'] at h1
    rcases h1 with (ha | hf) | hb
    · exact .inr (.inl (h2.1 ha))
    · exact .inr (.inr hf)
    · exact .inl (h2.2 hb)

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem breakCube_some {lf : LayoutFacts v} [Runnable v] {chk : Checked P v} {senv : ServiceEnv L P v lf}
    {g : FaultTarget} {ps : List (PickKind v)} (hps : ps ≠ []) (Bj : BaseIn L P v senv) :
    ∃ C, breakCube L P v chk senv g Bj ps = some C := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 hps)
  rw [breakCube, hk]
  exact ⟨_, rfl⟩

theorem reachCert_sound {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf)
    {g : BehaviorTarget} {base : DepthBases L P v chk senv} {cs : List CoverCert}
    (hok : certOk (reachCube L P v chk senv g) (fun _ => false) base 1 cs = true)
    (hans : ∀ i c, cs[i]? = some c → ∀ ps ∈ c.unsats v [], CubeAnswered (reachCube L P v chk senv g) base (1 + i) ps)
    {xs : List (Input v)} (hlen : xs.length ≤ cs.length) (hin : RunIn L P v chk.callerStructureFree (Step.State.init v) xs)
    (has : ∀ a ∈ Step.Assumption.ofRuns, a.Holds (Step.State.init v) xs)
    {ys zs : List (Input v)} {x : Input v} (he : xs = ys ++ x :: zs) :
    ¬ Hits v g x (step v (run v (Step.State.init v) ys).1 x) := by
  have hc := certOk_cover (Dead := fun _ => False) (fun _ h => by cases h) 1 cs hok hans
  refine noModel_upto chk senv (fun d h1 h2 => ?_) hlen hin has he
  have := hc (d - 1) (by omega)
  rwa [show 1 + (d - 1) = d by omega] at this

theorem breakCert_sound {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf)
    {coded : StateCoded L lf} (hv : v.Equivariant) (hinit : Step.invariants (Step.State.init v) = [])
    (h0 : initFits L lf = true) {g : FaultTarget}
    {base : DepthBases L P v chk senv} {asks : KindAnswers L P v chk senv coded}
    (hkinds : KindsAnswered g asks) {cs : List CoverCert}
    (hok : certOk (breakCube L P v chk senv g) (breakDead g asks) base 1 cs = true)
    (hans : ∀ i c, cs[i]? = some c → ∀ ps ∈ c.unsats v [], CubeAnswered (breakCube L P v chk senv g) base (1 + i) ps)
    {ys : List (Input v)} {x : Input v} (hlen : ys.length + 1 ≤ cs.length)
    (hin : RunIn L P v chk.callerStructureFree (Step.State.init v) (ys ++ [x]))
    (has : ∀ a ∈ Step.Assumption.ofBreaks, a.Holds (Step.State.init v) (ys ++ [x])) {f : Fault}
    (hf : (step v (run v (Step.State.init v) ys).1 x).outcome = .halted (.fault f)) : g.covers f = false := by
  have hshown : Step.ShownRun [] (Step.State.init v) (ys ++ [x]) := has .idsShownBeforeUse (by simp [Step.Assumption.ofBreaks])
  have hno : Step.TakenRun (Step.State.init v) ys := by
    simpa [Step.Assumption.Holds] using has .stepsBeforeLastTaken (by simp [Step.Assumption.ofBreaks])
  have hc := certOk_cover (Dead := BreakDead L chk senv coded g)
    (fun _ h => breakDead_dead hv hinit h0 hkinds h) 1 cs hok hans
  refine noModel_breaks_upto chk senv (coded := coded) (fun d h1 h2 => ?_) hlen hin hshown hno hf
  have := hc (d - 1) (by omega)
  rwa [show 1 + (d - 1) = d by omega] at this

end

end Tazuna.Smt
