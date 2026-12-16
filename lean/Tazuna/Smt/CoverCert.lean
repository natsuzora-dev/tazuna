import Tazuna.Smt.Break

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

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

structure CubeRun (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) where
  steps : List (UnrollStep L v lf n)
  goal : Option (Term .bool)

/-- Search's run of each length it built, with no gap: each cube of that length then has none (`reachCube_gaps`,
`breakCube_gaps`). -/
abbrev DepthBases (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) :=
  (j : Nat) → Option {B : UnrollBase L v lf senv.nT // unrollBase L P v senv (List.replicate j none) = .ok B ∧ B.gaps = []}

abbrev CubeFn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) :=
  UnrollBase L v lf n → List (PickKind v) → Option (Except EncodeGap (CubeRun L v lf n))

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {senv : ServiceEnv L P v lf}

inductive CubeLeaf where
  | missing
  | settled
  | asks (q : Term .bool)

def cubeLeaf (cube : CubeFn L v lf senv.nT) (base : DepthBases L P v senv) (d : Nat)
    (ps : List (PickKind v)) : CubeLeaf :=
  match base (d - ps.length) with
  | none => .missing
  | some Bj =>
    match cube Bj.1 ps with
    | some (.ok C) =>
      match C.goal with
      | none => .settled
      | some q => .asks q
    | _ => .missing

def depthOk (cube : CubeFn L v lf senv.nT) (dead : PickKind v → Bool) (base : DepthBases L P v senv) (d : Nat)
    (c : CoverCert) : Bool :=
  match base d with
  | some _ =>
    c.check v d (fun ps => ps.getLast?.any dead || cubeLeaf cube base d ps matches .settled)
      (fun ps => cubeLeaf cube base d ps matches .asks _) []
  | none => false

def certOk (cube : CubeFn L v lf senv.nT) (dead : PickKind v → Bool) (base : DepthBases L P v senv) :
    Nat → List CoverCert → Bool
  | _, [] => true
  | d, c :: cs => depthOk cube dead base d c && certOk cube dead base (d + 1) cs

def CubeAnswered (cube : CubeFn L v lf senv.nT) (base : DepthBases L P v senv) (d : Nat) (ps : List (PickKind v)) : Prop :=
  ∀ Bj Bd C q, base (d - ps.length) = some Bj → base d = some Bd →
    cube Bj.1 ps = some (.ok C) → C.goal = some q → Unsat L (layoutTable v) (cubeAsk Bj.1 Bd.1 q)

theorem depthOk_cover {Leaf : List (PickKind v) → Prop} {Dead : PickKind v → Prop} {cube : CubeFn L v lf senv.nT} {dead : PickKind v → Bool}
    {base : DepthBases L P v senv} {d : Nat}
    (hleaf : ∀ ps Bj Bd C, ps.length ≤ d →
      base (d - ps.length) = some Bj → base d = some Bd → cube Bj.1 ps = some (.ok C) →
      (C.goal = none ∨ ∃ q, C.goal = some q ∧ Unsat L (layoutTable v) (cubeAsk Bj.1 Bd.1 q)) → Leaf ps)
    (hdead : ∀ k, dead k = true → Dead k) {c : CoverCert} (hok : depthOk cube dead base d c = true)
    (hans : ∀ ps ∈ c.unsats v [], CubeAnswered cube base d ps) : Cover v d Leaf Dead [] := by
  unfold depthOk at hok
  split at hok
  case h_2 => cases hok
  rename_i Bd hBd
  have hread : ∀ ps l, cubeLeaf cube base d ps = l → l ≠ .missing → ∃ Bj C, base (d - ps.length) = some Bj ∧
      cube Bj.1 ps = some (.ok C) ∧ (match C.goal with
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
  refine CoverCert.cover (Answered := CubeAnswered cube base d) (fun ps hl hs => ?_) (fun ps hl ha hu => ?_) c []
    hok hans
  · rcases Bool.or_eq_true _ _ ▸ hs with hd | hs
    · obtain ⟨k, hk, hd⟩ := (Option.any_eq_true _ _).1 hd
      exact .dead hk (hdead k hd)
    · obtain ⟨Bj, C, hBj, hC, hg⟩ := hread ps _ rfl (by intro h; rw [h] at hs; cases hs)
      rw [← hg] at hs
      cases hgoal : C.goal with
      | some _ => rw [hgoal] at hs; cases hs
      | none => exact .leaf hl (hleaf ps Bj Bd C hl hBj hBd hC (.inl hgoal))
  · obtain ⟨Bj, C, hBj, hC, hg⟩ := hread ps _ rfl (by intro h; rw [h] at ha; cases ha)
    rw [← hg] at ha
    cases hgoal : C.goal with
    | none => rw [hgoal] at ha; cases ha
    | some q =>
      exact .leaf hl (hleaf ps Bj Bd C hl hBj hBd hC (.inr ⟨q, hgoal, hu Bj Bd C q hBj hBd hC hgoal⟩))

theorem certOk_cover {Leaf : Nat → List (PickKind v) → Prop} {Dead : PickKind v → Prop} {cube : CubeFn L v lf senv.nT}
    {dead : PickKind v → Bool} {base : DepthBases L P v senv}
    (hleaf : ∀ d ps Bj Bd C, ps.length ≤ d →
      base (d - ps.length) = some Bj → base d = some Bd → cube Bj.1 ps = some (.ok C) →
      (C.goal = none ∨ ∃ q, C.goal = some q ∧ Unsat L (layoutTable v) (cubeAsk Bj.1 Bd.1 q)) → Leaf d ps)
    (hdead : ∀ k, dead k = true → Dead k) :
    (d : Nat) → (cs : List CoverCert) → certOk cube dead base d cs = true →
    (∀ i c, cs[i]? = some c → ∀ ps ∈ c.unsats v [], CubeAnswered cube base (d + i) ps) →
    ∀ i < cs.length, Cover v (d + i) (Leaf (d + i)) Dead []
  | _, [], _, _, i, hi => by simp at hi
  | d, c :: cs, h, hans, i, hi => by
    simp only [certOk, Bool.and_eq_true] at h
    cases i with
    | zero => exact depthOk_cover (hleaf d) hdead h.1 (hans 0 c rfl)
    | succ i =>
      have := certOk_cover hleaf hdead (d + 1) cs h.2 (fun i c hc => by
        have := hans (i + 1) c (by simpa using hc); rwa [show d + (i + 1) = d + 1 + i by omega] at this) i
        (by simp at hi; omega)
      rwa [show d + 1 + i = d + (i + 1) by omega] at this

end

section
variable (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (coded : StateCoded L v)

def reachGoal (g : BehaviorTarget) (Bj B : UnrollBase L v lf senv.nT) : Option (Term .bool) :=
  if B.steps.getLast?.any fun st => st.kinds.all fun k => !mayShow P g k.1 then none
  else
    let q := cubeGoal Bj B (searchGoal L g B.steps)
    if q.isFalse then none else some q

def reachCube (g : BehaviorTarget) : CubeFn L v lf senv.nT := fun Bj ps =>
  some do
    let B ← extendBase L P v senv Bj (ps.map some)
    pure ⟨B.steps, reachGoal L P v senv g Bj B⟩

def breakCube (g : FaultTarget) : CubeFn L v lf senv.nT := fun Bj ps =>
  ps.getLast?.map fun k => do
    let B ← extendBase L P v senv Bj (ps.dropLast.map some)
    let brk := breakAfter L P v senv B k g
    let q := breakGoal Bj B brk.asserts
    pure ⟨B.steps ++ [brk.step], if q.isFalse then none else some q⟩

structure KindAsk where
  inp : SymInput L v lf senv.nT
  ask : StepAsk L v lf inp.stepKind
  eq : stepAsk L P v senv coded inp = .ok ask

def kindAsks : Option (List (KindAsk L P v senv coded)) :=
  (stepInputs v lf senv.nT (stateWidth v)).mapM fun inp =>
    match h : stepAsk L P v senv coded inp with
    | .ok a => some ⟨inp, a, h⟩
    | .error _ => none

variable {L P v senv coded}

def KindAsk.mayBreak (g : FaultTarget) (e : KindAsk L P v senv coded) (any brk : Bool) : Bool :=
  !any && !(breakT g e.inp e.ask.t.out).isFalse && !brk

abbrev KindAnswers (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (coded : StateCoded L v) :=
  Option ({xs : List (KindAsk L P v senv coded) // kindAsks L P v senv coded = some xs} × List Bool × List Bool)

def breakDead (g : FaultTarget) : KindAnswers L P v senv coded → PickKind v → Bool
  | some (xs, any, brk), k => xs.1.length == any.length && xs.1.length == brk.length &&
    (xs.1.zip (any.zip brk)).all fun (e, a, b) => e.inp.kind != k || !e.mayBreak g a b
  | none, _ => false

def KindsAnswered (g : FaultTarget) : KindAnswers L P v senv coded → Prop
  | some (xs, any, brk) => ∀ e a b, (e, a, b) ∈ xs.1.zip (any.zip brk) →
    (a = true → Unsat L (layoutTable v) (e.ask.ask (breakAnyT e.inp e.ask.t.out))) ∧
      (b = true → Unsat L (layoutTable v) (e.ask.ask (breakT g e.inp e.ask.t.out)))
  | none => True

theorem mem_zip_of_length {α β : Type} {a : α} {xs : List α} {ys : List β} (ha : a ∈ xs)
    (hl : xs.length = ys.length) : ∃ b, (a, b) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  exact ⟨ys[i]'(hl ▸ hi), List.mem_iff_getElem.2 ⟨i, by simp [hi, ← hl], by simp⟩⟩

theorem breakDead_dead (he : v.Equivariant) (hinit : Step.invariants (Step.State.init v) = [])
    (h0 : initFits L v = true) {g : FaultTarget} {asks : KindAnswers L P v senv coded}
    (hans : KindsAnswered g asks) {k : PickKind v} (h : breakDead g asks k = true) : BreakDead (P := P) senv coded g k := by
  match asks, hans, h with
  | some (⟨xs, hxs⟩, any, brk), hans, h =>
    simp only [breakDead, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨hla, hlb⟩, hall⟩ := h
    simp only [kindAsks] at hxs
    refine ⟨he, hinit, h0, fun inp hinp => ?_⟩
    obtain ⟨e, hex, hfe⟩ := forall2_mem_left (mapM_forall2 hxs) inp hinp
    have hei : e.inp = inp := by
      split at hfe
      · cases hfe; rfl
      · cases hfe
    subst hei
    refine ⟨e.ask, e.eq, fun hk => ?_⟩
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

theorem reachCube_encodes {lf : LayoutFacts v} {senv : ServiceEnv L P v lf} {g : BehaviorTarget} {j : Nat} {ps : List (PickKind v)}
    {Bj : UnrollBase L v lf senv.nT} (hj : unrollBase L P v senv (List.replicate j none) = .ok Bj)
    (hd : ∀ n ≤ ps.length, ∃ Bd, unrollBase L P v senv (List.replicate (j + n) none) = .ok Bd) :
    ∃ C, reachCube L P v senv g Bj ps = some (.ok C) := by
  obtain ⟨Bd, hBd⟩ := hd ps.length (Nat.le_refl _)
  obtain ⟨B, hB⟩ := extendBase_encodes (fs := ps.map some) hj (by simpa using hBd)
  exact ⟨_, by simp only [reachCube, hB]; rfl⟩

theorem breakCube_encodes {lf : LayoutFacts v} {senv : ServiceEnv L P v lf} {g : FaultTarget} {j : Nat} {ps : List (PickKind v)}
    (hps : ps ≠ []) {Bj : UnrollBase L v lf senv.nT} (hj : unrollBase L P v senv (List.replicate j none) = .ok Bj)
    (hd : ∀ n ≤ ps.length, ∃ Bd, unrollBase L P v senv (List.replicate (j + n) none) = .ok Bd) :
    ∃ C, breakCube L P v senv g Bj ps = some (.ok C) := by
  obtain ⟨Bd, hBd⟩ := hd (ps.length - 1) (Nat.sub_le _ _)
  obtain ⟨B, hB⟩ := extendBase_encodes (fs := ps.dropLast.map some) hj (by simpa using hBd)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 hps)
  exact ⟨_, by simp only [breakCube, hk, hB, Option.map_some]; rfl⟩

theorem breakAfter_gaps {lf : LayoutFacts v} {senv : ServiceEnv L P v lf} {g : FaultTarget} {j : Nat} {fs : List (Option (PickKind v))}
    {k : PickKind v} {Bj Bd B : UnrollBase L v lf senv.nT} (hj : unrollBase L P v senv (List.replicate j none) = .ok Bj)
    (hd : unrollBase L P v senv (List.replicate (j + fs.length + 1) none) = .ok Bd) (hg : Bd.gaps = [])
    (hB : extendBase L P v senv Bj fs = .ok B) : B.gaps = [] ∧ (breakAfter L P v senv B k g).gaps = [] := by
  rw [List.replicate_succ'] at hd
  obtain ⟨Bm, hBm, hgm, hstep⟩ := unrollBase_snoc hd hg
  have hBg := extendBase_gaps hj hBm hgm hB
  have hBu := extendBase_ok hj hB
  have hi : B.steps.length = Bm.steps.length := by
    rw [unrollBase_steps_length hBu, unrollBase_steps_length hBm]; simp
  have hb : B.tys = Bm.tys := unrollBase_tys hBu hBm (by simp)
  refine ⟨hBg, ?_⟩
  unfold breakAfter
  rw [hi, hb]
  exact unrollOne_gaps hstep

theorem reachCube_leaf {lf : LayoutFacts v} {senv : ServiceEnv L P v lf} {g : BehaviorTarget} (d : Nat) (ps : List (PickKind v))
    (hps : ps.length ≤ d)
    (Bj : {B // unrollBase L P v senv (List.replicate (d - ps.length) none) = .ok B ∧ B.gaps = []})
    (Bd : {B // unrollBase L P v senv (List.replicate d none) = .ok B ∧ B.gaps = []}) (C : CubeRun L v lf senv.nT)
    (hC : reachCube L P v senv g Bj.1 ps = some (.ok C))
    (hq : C.goal = none ∨ ∃ q, C.goal = some q ∧ Unsat L (layoutTable v) (cubeAsk Bj.1 Bd.1 q)) :
    ReachLeaf (P := P) senv g d ps := by
  simp only [reachCube, Option.some.injEq] at hC
  obtain ⟨B, hB, hC⟩ := bind_ok.1 hC
  cases pure_ok.1 hC
  have hr := (extendBase_gaps (fs := ps.map some) Bj.2.1 (by simpa [Nat.sub_add_cancel hps] using Bd.2.1) Bd.2.2 hB)
  simp only at hq
  unfold reachGoal at hq
  split at hq
  case isTrue hrule =>
    refine .inr ⟨Bj.1, B, Bj.2.1, hB, hr, fun st hst k hk => ?_⟩
    rw [hst] at hrule
    simp only [Option.any_some, List.all_eq_true, Bool.not_eq_true'] at hrule
    exact hrule k hk
  case isFalse =>
    dsimp only at hq
    split at hq
    case isTrue hf => exact .inl ⟨Bj.1, Bd.1, B, Bj.2.1, Bd.2.1, hB, hr, .inr hf⟩
    case isFalse =>
      rcases hq with hq | ⟨q, hq, hu⟩
      · cases hq
      · cases hq
        exact .inl ⟨Bj.1, Bd.1, B, Bj.2.1, Bd.2.1, hB, hr, .inl hu⟩

theorem breakCube_leaf {lf : LayoutFacts v} {senv : ServiceEnv L P v lf} {g : FaultTarget} (d : Nat) (ps : List (PickKind v))
    (hps : ps.length ≤ d)
    (Bj : {B // unrollBase L P v senv (List.replicate (d - ps.length) none) = .ok B ∧ B.gaps = []})
    (Bd : {B // unrollBase L P v senv (List.replicate d none) = .ok B ∧ B.gaps = []}) (C : CubeRun L v lf senv.nT)
    (hC : breakCube L P v senv g Bj.1 ps = some (.ok C))
    (hq : C.goal = none ∨ ∃ q, C.goal = some q ∧ Unsat L (layoutTable v) (cubeAsk Bj.1 Bd.1 q)) :
    BreakLeaf (P := P) senv g d ps := by
  simp only [breakCube, Option.map_eq_some_iff] at hC
  obtain ⟨k, hk, hC⟩ := hC
  obtain ⟨B, hB, hC⟩ := bind_ok.1 hC
  cases pure_ok.1 hC
  have hne : ps ≠ [] := fun h => by simp [h] at hk
  have hlen : d - ps.length + (ps.dropLast.map some).length + 1 = d := by
    rw [List.length_map, List.length_dropLast]; have := List.length_pos_iff.2 hne; omega
  have hr := breakAfter_gaps (k := k) (g := g) Bj.2.1 (by rw [hlen]; exact Bd.2.1) Bd.2.2 hB
  simp only at hq
  refine ⟨k, Bj.1, Bd.1, B, hk, Bj.2.1, Bd.2.1, hB, hr.1, hr.2, ?_⟩
  split at hq
  case isTrue hf => exact .inr hf
  case isFalse =>
    rcases hq with hq | ⟨q, hq, hu⟩
    · cases hq
    · cases hq
      exact .inl hu

theorem reachCert_sound {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) (hL : SortedLayout L (layoutTable v))
    {g : BehaviorTarget} {base : DepthBases L P v senv} {cs : List CoverCert}
    (hok : certOk (reachCube L P v senv g) (fun _ => false) base 1 cs = true)
    (hans : ∀ i c, cs[i]? = some c → ∀ ps ∈ c.unsats v [], CubeAnswered (reachCube L P v senv g) base (1 + i) ps)
    {xs : List (Input v)} (hlen : xs.length ≤ cs.length) (hin : RunIn L P v chk.callerStructureFree (Step.State.init v) xs)
    (has : ∀ a ∈ Step.Assumption.ofRuns, a.Holds (Step.State.init v) xs)
    {ys zs : List (Input v)} {x : Input v} (he : xs = ys ++ x :: zs) :
    ¬ Hits v g x (step v (run v (Step.State.init v) ys).1 x) := by
  have hc := certOk_cover (Leaf := ReachLeaf (P := P) senv g)
    (Dead := fun _ => False)
    (fun d ps Bj Bd C hps _ _ hC hq => reachCube_leaf d ps hps Bj Bd C hC hq)
    (fun _ h => by cases h) 1 cs hok hans
  refine noModel_upto chk senv hL (fun d h1 h2 => ?_) hlen hin has he
  have := hc (d - 1) (by omega)
  rwa [show 1 + (d - 1) = d by omega] at this

theorem breakCert_sound {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) {coded : StateCoded L v}
    (hL : SortedLayout L (layoutTable v))
    (hv : v.Equivariant) (hinit : Step.invariants (Step.State.init v) = []) (h0 : initFits L v = true) {g : FaultTarget}
    {base : DepthBases L P v senv} {asks : KindAnswers L P v senv coded}
    (hkinds : KindsAnswered g asks) {cs : List CoverCert}
    (hok : certOk (breakCube L P v senv g) (breakDead g asks) base 1 cs = true)
    (hans : ∀ i c, cs[i]? = some c → ∀ ps ∈ c.unsats v [], CubeAnswered (breakCube L P v senv g) base (1 + i) ps)
    {ys : List (Input v)} {x : Input v} (hlen : ys.length + 1 ≤ cs.length)
    (hin : RunIn L P v chk.callerStructureFree (Step.State.init v) (ys ++ [x]))
    (has : ∀ a ∈ Step.Assumption.ofBreaks, a.Holds (Step.State.init v) (ys ++ [x])) {f : Fault}
    (hf : (step v (run v (Step.State.init v) ys).1 x).outcome = .halted (.fault f)) : g.covers f = false := by
  have hshown : Step.ShownRun [] (Step.State.init v) (ys ++ [x]) := has .idsShownBeforeUse (by simp [Step.Assumption.ofBreaks])
  have hno : Step.TakenRun (Step.State.init v) ys := by
    simpa [Step.Assumption.Holds] using has .stepsBeforeLastTaken (by simp [Step.Assumption.ofBreaks])
  have hc := certOk_cover (Leaf := BreakLeaf (P := P) senv g) (Dead := BreakDead
    (P := P) senv coded g)
    (fun d ps Bj Bd C hps _ _ hC hq => breakCube_leaf d ps hps Bj Bd C hC hq)
    (fun _ h => breakDead_dead hv hinit h0 hkinds h) 1 cs hok hans
  refine noModel_breaks_upto chk senv (coded := coded) hL (fun d h1 h2 => ?_) hlen hin hshown hno hf
  have := hc (d - 1) (by omega)
  rwa [show 1 + (d - 1) = d by omega] at this

end

end Tazuna.Smt
