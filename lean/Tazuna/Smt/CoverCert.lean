import Tazuna.Smt.Break

namespace Tazuna.Smt

open Tazuna.Ir

inductive CoverCert where
  | unsat
  | settled
  | split (cs : List CoverCert)

mutual
def CoverCert.check (v : ServiceV) (d : Nat) (settled asked : List (PickKind v) → Bool) :
    CoverCert → List (PickKind v) → Bool
  | .unsat, ps => decide (ps.length ≤ d) && asked ps
  | .settled, ps => decide (ps.length ≤ d) && settled ps
  | .split cs, ps => decide (ps.length < d) && cs.length == (PickKind.all v).length &&
    CoverCert.checkAll v d settled asked cs (PickKind.all v) ps

def CoverCert.checkAll (v : ServiceV) (d : Nat) (settled asked : List (PickKind v) → Bool) :
    List CoverCert → List (PickKind v) → List (PickKind v) → Bool
  | c :: cs, k :: ks, ps => c.check v d settled asked (k :: ps) && CoverCert.checkAll v d settled asked cs ks ps
  | _, _, _ => true
end

mutual
def CoverCert.unsats (v : ServiceV) : CoverCert → List (PickKind v) → List (List (PickKind v))
  | .unsat, ps => [ps]
  | .settled, _ => []
  | .split cs, ps => CoverCert.unsatsAll v cs (PickKind.all v) ps

def CoverCert.unsatsAll (v : ServiceV) : List CoverCert → List (PickKind v) → List (PickKind v) →
    List (List (PickKind v))
  | c :: cs, k :: ks, ps => c.unsats v (k :: ps) ++ CoverCert.unsatsAll v cs ks ps
  | _, _, _ => []
end

section
variable {v : ServiceV} {d : Nat} {Leaf : List (PickKind v) → Prop} {Dead : PickKind v → Prop}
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

structure CubeRun (L : Layout) (v : ServiceV) (n : Nat) where
  gaps : List (SymInput L v (shapes v) n × EncodeGap)
  steps : List (UnrollStep L v n)
  goal : Option (Term .bool)

abbrev DepthBases (L : Layout) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v)) :=
  (j : Nat) → Option {B : UnrollBase L v senv.nT // unrollBase L P v senv (List.replicate j none) = .ok B}

abbrev CubeFn (L : Layout) (v : ServiceV) (n : Nat) := UnrollBase L v n → List (PickKind v) → Option (Except EncodeGap (CubeRun L v n))

section
variable {L : Layout} {T : List TypeDecl} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L v (shapes v)}

inductive CubeLeaf where
  | missing
  | settled
  | asks (q : Term .bool)

def cubeLeaf (cube : CubeFn L v senv.nT) (base : DepthBases L P v senv) (d : Nat)
    (ps : List (PickKind v)) : CubeLeaf :=
  match base (d - ps.length) with
  | none => .missing
  | some Bj =>
    match cube Bj.1 ps with
    | some (.ok C) =>
      if C.gaps.isEmpty then
        match C.goal with
        | none => .settled
        | some q => .asks q
      else .missing
    | _ => .missing

def depthOk (cube : CubeFn L v senv.nT) (dead : PickKind v → Bool) (base : DepthBases L P v senv) (d : Nat)
    (c : CoverCert) : Bool :=
  match base d with
  | some _ =>
    c.check v d (fun ps => ps.getLast?.any dead || cubeLeaf cube base d ps matches .settled)
      (fun ps => cubeLeaf cube base d ps matches .asks _) []
  | none => false

def certOk (cube : CubeFn L v senv.nT) (dead : PickKind v → Bool) (base : DepthBases L P v senv) :
    Nat → List CoverCert → Bool
  | _, [] => true
  | d, c :: cs => depthOk cube dead base d c && certOk cube dead base (d + 1) cs

def CubeAnswered (cube : CubeFn L v senv.nT) (base : DepthBases L P v senv) (d : Nat) (ps : List (PickKind v)) : Prop :=
  ∀ Bj Bd C q, base (d - ps.length) = some Bj → base d = some Bd →
    cube Bj.1 ps = some (.ok C) → C.goal = some q → Unsat L (cubeAsk Bj.1 Bd.1 q)

theorem depthOk_cover {Leaf : List (PickKind v) → Prop} {Dead : PickKind v → Prop} {cube : CubeFn L v senv.nT} {dead : PickKind v → Bool}
    {base : DepthBases L P v senv} {d : Nat}
    (hleaf : ∀ ps Bj Bd C, ps.length ≤ d →
      base (d - ps.length) = some Bj → base d = some Bd → cube Bj.1 ps = some (.ok C) → C.gaps = [] →
      (C.goal = none ∨ ∃ q, C.goal = some q ∧ Unsat L (cubeAsk Bj.1 Bd.1 q)) → Leaf ps)
    (hdead : ∀ k, dead k = true → Dead k) {c : CoverCert} (hok : depthOk cube dead base d c = true)
    (hans : ∀ ps ∈ c.unsats v [], CubeAnswered cube base d ps) : Cover v d Leaf Dead [] := by
  unfold depthOk at hok
  split at hok
  case h_2 => cases hok
  rename_i Bd hBd
  have hread : ∀ ps l, cubeLeaf cube base d ps = l → l ≠ .missing → ∃ Bj C, base (d - ps.length) = some Bj ∧
      cube Bj.1 ps = some (.ok C) ∧ C.gaps = [] ∧ (match C.goal with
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
        split at hl
        · rename_i hr
          refine ⟨Bj, C, hBj, hC, List.isEmpty_iff.1 hr, ?_⟩
          simp only [hr, ite_true]
        · exact absurd rfl hl
      · exact absurd rfl hl
  refine CoverCert.cover (Answered := CubeAnswered cube base d) (fun ps hl hs => ?_) (fun ps hl ha hu => ?_) c []
    hok hans
  · rcases Bool.or_eq_true _ _ ▸ hs with hd | hs
    · obtain ⟨k, hk, hd⟩ := (Option.any_eq_true _ _).1 hd
      exact .dead hk (hdead k hd)
    · obtain ⟨Bj, C, hBj, hC, hr, hg⟩ := hread ps _ rfl (by intro h; rw [h] at hs; cases hs)
      rw [← hg] at hs
      cases hgoal : C.goal with
      | some _ => rw [hgoal] at hs; cases hs
      | none => exact .leaf hl (hleaf ps Bj Bd C hl hBj hBd hC hr (.inl hgoal))
  · obtain ⟨Bj, C, hBj, hC, hr, hg⟩ := hread ps _ rfl (by intro h; rw [h] at ha; cases ha)
    rw [← hg] at ha
    cases hgoal : C.goal with
    | none => rw [hgoal] at ha; cases ha
    | some q =>
      exact .leaf hl (hleaf ps Bj Bd C hl hBj hBd hC hr (.inr ⟨q, hgoal, hu Bj Bd C q hBj hBd hC hgoal⟩))

theorem certOk_cover {Leaf : Nat → List (PickKind v) → Prop} {Dead : PickKind v → Prop} {cube : CubeFn L v senv.nT}
    {dead : PickKind v → Bool} {base : DepthBases L P v senv}
    (hleaf : ∀ d ps Bj Bd C, ps.length ≤ d →
      base (d - ps.length) = some Bj → base d = some Bd → cube Bj.1 ps = some (.ok C) → C.gaps = [] →
      (C.goal = none ∨ ∃ q, C.goal = some q ∧ Unsat L (cubeAsk Bj.1 Bd.1 q)) → Leaf d ps)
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
variable (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v))
    (coded : StateCoded L v)

def reachGoal (g : BehaviorTarget) (Bj B : UnrollBase L v senv.nT) : Option (Term .bool) :=
  if B.steps.getLast?.any fun st => st.kinds.all fun k => !mayShow P g k.1 then none
  else
    let q := cubeGoal Bj B (searchGoal L g B.steps)
    if q.isFalse then none else some q

def reachCube (g : BehaviorTarget) : CubeFn L v senv.nT := fun Bj ps =>
  some do
    let B ← extendBase L P v senv Bj (ps.map some)
    pure ⟨B.gaps, B.steps, reachGoal L P v senv g Bj B⟩

def breakCube (g : FaultTarget) : CubeFn L v senv.nT := fun Bj ps =>
  ps.getLast?.map fun k => do
    let B ← extendBase L P v senv Bj (ps.dropLast.map some)
    let brk := breakAfter L P v senv B k g
    let q := breakGoal Bj B brk.asserts
    pure ⟨B.gaps ++ brk.gaps, B.steps ++ [brk.step], if q.isFalse then none else some q⟩

structure KindAsk where
  inp : SymInput L v (shapes v) senv.nT
  ask : StepAsk L v inp.stepKind
  eq : stepAsk L P v senv coded inp = .ok ask

def kindAsks : Option (List (KindAsk L P v senv coded)) :=
  if (Step.invariants (Step.State.init v)).isEmpty then
    (stepInputs v (shapes v) senv.nT (stateWidth v)).mapM fun inp =>
      match h : stepAsk L P v senv coded inp with
      | .ok a => some ⟨inp, a, h⟩
      | .error _ => none
  else none

variable {L T P v senv coded}

def KindAsk.mayBreak (g : FaultTarget) (e : KindAsk L P v senv coded) (any brk : Bool) : Bool :=
  !any && !(breakT g e.inp e.ask.t.out).isFalse && !brk

abbrev KindAnswers (L : Layout) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v))
    (coded : StateCoded L v) :=
  Option ({xs : List (KindAsk L P v senv coded) // kindAsks L P v senv coded = some xs} × List Bool × List Bool)

def breakDead (g : FaultTarget) : KindAnswers L P v senv coded → PickKind v → Bool
  | some (xs, any, brk), k => xs.1.length == any.length && xs.1.length == brk.length &&
    (xs.1.zip (any.zip brk)).all fun (e, a, b) => e.inp.kind != k || !e.mayBreak g a b
  | none, _ => false

def KindsAnswered (g : FaultTarget) : KindAnswers L P v senv coded → Prop
  | some (xs, any, brk) => ∀ e a b, (e, a, b) ∈ xs.1.zip (any.zip brk) →
    (a = true → Unsat L (e.ask.ask (breakAnyT e.inp e.ask.t.out))) ∧
      (b = true → Unsat L (e.ask.ask (breakT g e.inp e.ask.t.out)))
  | none => True

theorem mem_zip_of_length {α β : Type} {a : α} {xs : List α} {ys : List β} (ha : a ∈ xs)
    (hl : xs.length = ys.length) : ∃ b, (a, b) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  exact ⟨ys[i]'(hl ▸ hi), List.mem_iff_getElem.2 ⟨i, by simp [hi, ← hl], by simp⟩⟩

theorem breakDead_dead (he : v.Equivariant) (h0 : initFits L v = true) {g : FaultTarget} {asks : KindAnswers L P v senv coded}
    (hans : KindsAnswered g asks) {k : PickKind v} (h : breakDead g asks k = true) : BreakDead (P := P) senv coded g k := by
  match asks, hans, h with
  | some (⟨xs, hxs⟩, any, brk), hans, h =>
    simp only [breakDead, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨hla, hlb⟩, hall⟩ := h
    simp only [kindAsks] at hxs
    split at hxs
    case isFalse => cases hxs
    rename_i hc
    simp only [List.isEmpty_iff] at hc
    refine ⟨he, hc, h0, fun inp hinp => ?_⟩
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
variable {L : Layout} {T : List TypeDecl} {P : List AnySite} {v : ServiceV}

theorem reachCube_encodes {senv : ServiceEnv L v (shapes v)} {g : BehaviorTarget} {j : Nat} {ps : List (PickKind v)}
    {Bj : UnrollBase L v senv.nT} (hj : unrollBase L P v senv (List.replicate j none) = .ok Bj)
    (hd : ∀ n ≤ ps.length, ∃ Bd, unrollBase L P v senv (List.replicate (j + n) none) = .ok Bd) :
    ∃ C, reachCube L P v senv g Bj ps = some (.ok C) := by
  obtain ⟨Bd, hBd⟩ := hd ps.length (Nat.le_refl _)
  obtain ⟨B, hB⟩ := extendBase_encodes (fs := ps.map some) hj (by simpa using hBd)
  exact ⟨_, by simp only [reachCube, hB]; rfl⟩

theorem breakCube_encodes {senv : ServiceEnv L v (shapes v)} {g : FaultTarget} {j : Nat} {ps : List (PickKind v)}
    (hps : ps ≠ []) {Bj : UnrollBase L v senv.nT} (hj : unrollBase L P v senv (List.replicate j none) = .ok Bj)
    (hd : ∀ n ≤ ps.length, ∃ Bd, unrollBase L P v senv (List.replicate (j + n) none) = .ok Bd) :
    ∃ C, breakCube L P v senv g Bj ps = some (.ok C) := by
  obtain ⟨Bd, hBd⟩ := hd (ps.length - 1) (Nat.sub_le _ _)
  obtain ⟨B, hB⟩ := extendBase_encodes (fs := ps.dropLast.map some) hj (by simpa using hBd)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 hps)
  exact ⟨_, by simp only [breakCube, hk, hB, Option.map_some]; rfl⟩

theorem reachCube_leaf {senv : ServiceEnv L v (shapes v)} {g : BehaviorTarget} (d : Nat) (ps : List (PickKind v))
    (Bj : {B // unrollBase L P v senv (List.replicate (d - ps.length) none) = .ok B})
    (Bd : {B // unrollBase L P v senv (List.replicate d none) = .ok B}) (C : CubeRun L v senv.nT)
    (hC : reachCube L P v senv g Bj.1 ps = some (.ok C))
    (hr : C.gaps = []) (hq : C.goal = none ∨ ∃ q, C.goal = some q ∧ Unsat L (cubeAsk Bj.1 Bd.1 q)) :
    ReachLeaf (P := P) senv g d ps := by
  simp only [reachCube, Option.some.injEq] at hC
  obtain ⟨B, hB, hC⟩ := bind_ok.1 hC
  cases pure_ok.1 hC
  simp only at hr hq
  unfold reachGoal at hq
  split at hq
  case isTrue hrule =>
    refine .inr ⟨Bj.1, B, Bj.2, hB, hr, fun st hst k hk => ?_⟩
    rw [hst] at hrule
    simp only [Option.any_some, List.all_eq_true, Bool.not_eq_true'] at hrule
    exact hrule k hk
  case isFalse =>
    dsimp only at hq
    split at hq
    case isTrue hf => exact .inl ⟨Bj.1, Bd.1, B, Bj.2, Bd.2, hB, hr, .inr hf⟩
    case isFalse =>
      rcases hq with hq | ⟨q, hq, hu⟩
      · cases hq
      · cases hq
        exact .inl ⟨Bj.1, Bd.1, B, Bj.2, Bd.2, hB, hr, .inl hu⟩

theorem breakCube_leaf {senv : ServiceEnv L v (shapes v)} {g : FaultTarget} (d : Nat) (ps : List (PickKind v))
    (Bj : {B // unrollBase L P v senv (List.replicate (d - ps.length) none) = .ok B})
    (Bd : {B // unrollBase L P v senv (List.replicate d none) = .ok B}) (C : CubeRun L v senv.nT)
    (hC : breakCube L P v senv g Bj.1 ps = some (.ok C))
    (hr : C.gaps = []) (hq : C.goal = none ∨ ∃ q, C.goal = some q ∧ Unsat L (cubeAsk Bj.1 Bd.1 q)) :
    BreakLeaf (P := P) senv g d ps := by
  simp only [breakCube, Option.map_eq_some_iff] at hC
  obtain ⟨k, hk, hC⟩ := hC
  obtain ⟨B, hB, hC⟩ := bind_ok.1 hC
  cases pure_ok.1 hC
  simp only [List.append_eq_nil_iff] at hr hq
  refine ⟨k, Bj.1, Bd.1, B, hk, Bj.2, Bd.2, hB, hr.1, hr.2, ?_⟩
  split at hq
  case isTrue hf => exact .inr hf
  case isFalse =>
    rcases hq with hq | ⟨q, hq, hu⟩
    · cases hq
    · cases hq
      exact .inl hu

theorem reachCert_sound (chk : Checked P v) (senv : ServiceEnv L v (shapes v)) (hL : SortedLayout L)
    {g : BehaviorTarget} {base : DepthBases L P v senv} {cs : List CoverCert}
    (hok : certOk (reachCube L P v senv g) (fun _ => false) base 1 cs = true)
    (hans : ∀ i c, cs[i]? = some c → ∀ ps ∈ c.unsats v [], CubeAnswered (reachCube L P v senv g) base (1 + i) ps)
    {xs : List (Input v)} (hlen : xs.length ≤ cs.length) (hin : RunIn L P v chk.callerData (Step.State.init v) xs)
    (has : ∀ a ∈ Step.Assumption.ofRuns, a.Holds (Step.State.init v) xs)
    {ys zs : List (Input v)} {x : Input v} (he : xs = ys ++ x :: zs) :
    ¬ Hits v g x (step v (run v (Step.State.init v) ys).1 x) := by
  have hc := certOk_cover (Leaf := ReachLeaf (P := P) senv g)
    (Dead := fun _ => False)
    (fun d ps Bj Bd C _ _ _ hC hr hq => reachCube_leaf d ps Bj Bd C hC hr hq)
    (fun _ h => by cases h) 1 cs hok hans
  refine noModel_upto chk senv hL (fun d h1 h2 => ?_) hlen hin has he
  have := hc (d - 1) (by omega)
  rwa [show 1 + (d - 1) = d by omega] at this

theorem breakCert_sound (chk : Checked P v) (senv : ServiceEnv L v (shapes v)) {coded : StateCoded L v}
    (hL : SortedLayout L)
    (hv : v.Equivariant) (h0 : initFits L v = true) {g : FaultTarget} {base : DepthBases L P v senv} {asks : KindAnswers L P v senv coded}
    (hkinds : KindsAnswered g asks) {cs : List CoverCert}
    (hok : certOk (breakCube L P v senv g) (breakDead g asks) base 1 cs = true)
    (hans : ∀ i c, cs[i]? = some c → ∀ ps ∈ c.unsats v [], CubeAnswered (breakCube L P v senv g) base (1 + i) ps)
    {ys : List (Input v)} {x : Input v} (hlen : ys.length + 1 ≤ cs.length)
    (hin : RunIn L P v chk.callerData (Step.State.init v) (ys ++ [x]))
    (has : ∀ a ∈ Step.Assumption.ofBreaks, a.Holds (Step.State.init v) (ys ++ [x])) {f : Fault}
    (hf : (step v (run v (Step.State.init v) ys).1 x).outcome = .halted (.fault f)) : g.covers f = false := by
  have hshown : Step.ShownRun [] (Step.State.init v) (ys ++ [x]) := has .idsShownBeforeUse (by simp [Step.Assumption.ofBreaks])
  have hno : Step.TakenRun (Step.State.init v) ys := by
    simpa [Step.Assumption.Holds] using has .stepsBeforeLastTaken (by simp [Step.Assumption.ofBreaks])
  have hc := certOk_cover (Leaf := BreakLeaf (P := P) senv g) (Dead := BreakDead
    (P := P) senv coded g)
    (fun d ps Bj Bd C _ _ _ hC hr hq => breakCube_leaf d ps Bj Bd C hC hr hq)
    (fun _ h => breakDead_dead hv h0 hkinds h) 1 cs hok hans
  refine noModel_breaks_upto chk senv (coded := coded) hL (fun d h1 h2 => ?_) hlen hin hshown hno hf
  have := hc (d - 1) (by omega)
  rwa [show 1 + (d - 1) = d by omega] at this

end

end Tazuna.Smt
