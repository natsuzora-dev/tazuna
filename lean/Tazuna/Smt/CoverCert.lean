import Tazuna.Smt.Break

/-! search's verdict that no run within the steps reaches or breaks a target rests on a certificate its driver writes
and a small checker reads, as a SAT solver's unsat answer rests on a DRAT or LRAT proof a checker reads, not on the
solver's code: a tree per depth that says how each cube was settled (`CoverCert`). The checker (`certOk`) recomputes
each cube with the same pure function the driver asked it with (`reachCube`, `breakCube`), takes the depth's runs with
their equations, and returns the depth's `Cover` from the solver's unsat answers alone (`certOk_cover`); a driver that
skips a cube or splits it wrongly writes a tree that does not check. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- How search settled a cube of a depth, as its driver reports it: the solver answered its question unsat; it needed
no question (its last pick is dead, the code rules out the target at its last step, or its goal is false by its shape),
which the checker recomputes; or it split on the step before its fixed ones, one cube per pick in pick order. -/
inductive CoverCert where
  | unsat
  | settled
  | split (cs : List CoverCert)

mutual
/-- Whether the tree settles the cube `ps` of a depth `d`, where `settled` says a cube needs no question and `asked`
that its question is one the checker reads. -/
def CoverCert.check (v : ServiceV) (d : Nat) (settled asked : List (PickKind v) → Bool) :
    CoverCert → List (PickKind v) → Bool
  | .unsat, ps => decide (ps.length ≤ d) && asked ps
  | .settled, ps => decide (ps.length ≤ d) && settled ps
  | .split cs, ps => decide (ps.length < d) && cs.length == (PickKind.all v).length &&
    CoverCert.checkAll v d settled asked cs (PickKind.all v) ps

/-- Whether the trees settle the cubes `k :: ps` for the picks `k` of `ks`, one tree each in order. -/
def CoverCert.checkAll (v : ServiceV) (d : Nat) (settled asked : List (PickKind v) → Bool) :
    List CoverCert → List (PickKind v) → List (PickKind v) → Bool
  | c :: cs, k :: ks, ps => c.check v d settled asked (k :: ps) && CoverCert.checkAll v d settled asked cs ks ps
  | _, _, _ => true
end

mutual
/-- The cubes the tree of the cube `ps` says the solver answered unsat. -/
def CoverCert.unsats (v : ServiceV) : CoverCert → List (PickKind v) → List (List (PickKind v))
  | .unsat, ps => [ps]
  | .settled, _ => []
  | .split cs, ps => CoverCert.unsatsAll v cs (PickKind.all v) ps

/-- The cubes the trees of the cubes `k :: ps` for the picks `k` of `ks` say the solver answered unsat. -/
def CoverCert.unsatsAll (v : ServiceV) : List CoverCert → List (PickKind v) → List (PickKind v) →
    List (List (PickKind v))
  | c :: cs, k :: ks, ps => c.unsats v (k :: ps) ++ CoverCert.unsatsAll v cs ks ps
  | _, _, _ => []
end

section
variable {v : ServiceV} {d : Nat} {Leaf : List (PickKind v) → Prop} {Dead : PickKind v → Prop}
  {settled asked : List (PickKind v) → Bool} {Answered : List (PickKind v) → Prop}

mutual
/-- A tree that checks covers its cube, where a cube that needs no question is covered, and so is one whose question
the checker reads and the solver answered unsat. -/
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

/-- Trees that check cover the cubes `k :: ps` they stand for. -/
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

/-- What search makes of a cube from the runs it is built on: the gaps of its fixed steps' encoding, the steps a model of
its question decodes from, and the goal it asks after the run of its unfixed steps (`cubeAsk`), none where it needs no
question. -/
structure CubeRun (L : Layout) (v : ServiceV) (n : Nat) where
  gaps : List (SymInput L v (shapes v) n × EncodeGap)
  steps : List (UnrollStep L v n)
  goal : Option (TTerm .bool)

/-- The runs of a search's depths from the initial state, each with its equation: none where a depth has none. -/
abbrev DepthBases (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v)) :=
  (j : Nat) → Option {B : UnrollBase L v senv.nT // unrollBase L T P v senv (List.replicate j none) = .ok B}

/-- How a search builds a cube from the run `Bj` of its unfixed steps: none where it fixes no step it needs, or its
fixed steps' encoding has a gap. The driver asks the cube this gives, and the checker recomputes it. -/
abbrev CubeFn (L : Layout) (v : ServiceV) (n : Nat) := UnrollBase L v n → List (PickKind v) → Option (Except EncodeGap (CubeRun L v n))

section
variable {L : Layout} {T : List TypeDecl} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L v (shapes v)}

/-- What the checker reads of a cube: it is missing (its runs are missing or fail, or its encoding has a gap), needs no
question, or asks the question with goal `q`. -/
inductive CubeLeaf where
  | missing
  | settled
  | asks (q : TTerm .bool)

/-- What the checker reads of the cube `ps` of a depth `d`. -/
def cubeLeaf (cube : CubeFn L v senv.nT) (base : DepthBases L T P v senv) (d : Nat)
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

/-- Whether a depth `d`'s tree checks: its run exists, and the tree settles the cube that fixes no step, where a cube
whose last pick is `dead` needs no question. -/
def depthOk (cube : CubeFn L v senv.nT) (dead : PickKind v → Bool) (base : DepthBases L T P v senv) (d : Nat)
    (c : CoverCert) : Bool :=
  match base d with
  | some _ =>
    c.check v d (fun ps => ps.getLast?.any dead || cubeLeaf cube base d ps matches .settled)
      (fun ps => cubeLeaf cube base d ps matches .asks _) []
  | none => false

/-- Whether the trees of the depths `d`, `d + 1`, ... check. -/
def certOk (cube : CubeFn L v senv.nT) (dead : PickKind v → Bool) (base : DepthBases L T P v senv) :
    Nat → List CoverCert → Bool
  | _, [] => true
  | d, c :: cs => depthOk cube dead base d c && certOk cube dead base (d + 1) cs

/-- The solver answered unsat to the question of the cube `ps` of a depth `d`: its goal after the run of its unfixed
steps, with the depth's declarations (`cubeAsk`). This is what search trusts of the solver. -/
def CubeAnswered (cube : CubeFn L v senv.nT) (base : DepthBases L T P v senv) (d : Nat) (ps : List (PickKind v)) : Prop :=
  ∀ Bj Bd C q, base (d - ps.length) = some Bj → base d = some Bd →
    cube Bj.1 ps = some (.ok C) → C.goal = some q → Unsat L (cubeAsk Bj.1 Bd.1 q)

/-- A depth's tree that checks covers the depth, where a cube with no encoding gap that needs no question or was
answered unsat is a leaf, and a dead pick is dead. -/
theorem depthOk_cover {Leaf : List (PickKind v) → Prop} {Dead : PickKind v → Prop} {cube : CubeFn L v senv.nT} {dead : PickKind v → Bool}
    {base : DepthBases L T P v senv} {d : Nat}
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

/-- Trees that check cover their depths `d`, `d + 1`, ..., one depth each, from the solver's unsat answers. -/
theorem certOk_cover {Leaf : Nat → List (PickKind v) → Prop} {Dead : PickKind v → Prop} {cube : CubeFn L v senv.nT}
    {dead : PickKind v → Bool} {base : DepthBases L T P v senv}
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

/-- A reach cube's goal after the run `Bj` of its unfixed steps, where `B` is its run: none where the code rules out
that any kind its last step takes shows the target (`mayShow`), or where the goal is false by its shape. -/
def reachGoal (g : BehaviorTarget) (Bj B : UnrollBase L v senv.nT) : Option (TTerm .bool) :=
  if B.steps.getLast?.any fun st => st.kinds.all fun k => !mayShow P T g k.1 then none
  else
    let q := cubeGoal Bj B (searchGoal L T g B.steps)
    if q.raw.falsy then none else some q

/-- A cube of the search for a run to the target (`CubesCover`): the run of its unfixed steps, then one step per pick
it fixes (`extendBase`), and its goal (`reachGoal`). -/
def reachCube (g : BehaviorTarget) : CubeFn L v senv.nT := fun Bj ps =>
  some do
    let B ← extendBase L T P v senv Bj (ps.map some)
    pure ⟨B.gaps, B.steps, reachGoal L T P v senv g Bj B⟩

/-- A cube of the search for a run that breaks `g` (`BreakCover`): the run of its unfixed steps, one step per pick it
fixes before its last, then the break step of its last pick (`breakAfter`), and its goal (`breakGoal`), none where it
is false by its shape; none where it fixes no step. -/
def breakCube (g : FaultTarget) : CubeFn L v senv.nT := fun Bj ps =>
  ps.getLast?.map fun k => do
    let B ← extendBase L T P v senv Bj (ps.dropLast.map some)
    let brk := breakAfter L T P v senv B k g
    let q := breakGoal Bj B brk.asserts
    pure ⟨B.gaps ++ brk.gaps, B.steps ++ [brk.step], if q.raw.falsy then none else some q⟩

/-- An input kind's step question (`stepAsk`), with its equation. -/
structure KindAsk where
  inp : SymInput L v (shapes v) senv.nT
  ask : StepAsk L v inp.stepKind
  eq : stepAsk L T P v senv coded inp = .ok ask

/-- Each input kind's step question; none where the initial state breaks an invariant or does not fit the slots, or a
kind's question has a gap, as `BreakDead` rests on every kind's question, the initial state's invariants and its
fit. -/
def kindAsks : Option (List (KindAsk L T P v senv coded)) :=
  if (Step.invariants (Step.State.init v)).isEmpty && initFits L v then
    (stepInputs v (shapes v) senv.nT (stateWidth v)).mapM fun inp =>
      match h : stepAsk L T P v senv coded inp with
      | .ok a => some ⟨inp, a, h⟩
      | .error _ => none
  else none

variable {L T P v senv coded}

/-- Whether the step of a kind may break `g`: no unsat answer with `breakAnyT` (`any`) or with `breakT` (`brk`) rules it
out, and `breakT` is not false by its terms. -/
def KindAsk.mayBreak (g : FaultTarget) (e : KindAsk L T P v senv coded) (any brk : Bool) : Bool :=
  !any && (breakT g e.inp e.ask.t.out).raw.const?.map Val.toBool != some false && !brk

/-- The kinds' step questions as search's break targets read them: every kind's (`kindAsks`), with each kind's answers
with `breakAnyT` and with `breakT`, in kind order; none where `kindAsks` has none. -/
abbrev KindAnswers (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v))
    (coded : StateCoded L v) :=
  Option ({xs : List (KindAsk L T P v senv coded) // kindAsks L T P v senv coded = some xs} × List Bool × List Bool)

/-- Whether no kind of the pick `k` has a step that may break `g` (`BreakDead`); false where the kinds' questions are
missing. -/
def breakDead (g : FaultTarget) : KindAnswers L T P v senv coded → PickKind v → Bool
  | some (xs, any, brk), k => xs.1.length == any.length && xs.1.length == brk.length &&
    (xs.1.zip (any.zip brk)).all fun (e, a, b) => e.inp.kind != k || !e.mayBreak g a b
  | none, _ => false

/-- The solver answered unsat to each kind's step question with `breakAnyT` and with `breakT` where the kinds' answers
say it did. -/
def KindsAnswered (g : FaultTarget) : KindAnswers L T P v senv coded → Prop
  | some (xs, any, brk) => ∀ e a b, (e, a, b) ∈ xs.1.zip (any.zip brk) →
    (a = true → Unsat L (e.ask.ask (breakAnyT e.inp e.ask.t.out))) ∧
      (b = true → Unsat L (e.ask.ask (breakT g e.inp e.ask.t.out)))
  | none => True

theorem mapM_some_exists {α β : Type} {f : α → Option β} :
    (l : List α) → {xs : List β} → l.mapM f = some xs → ∀ a ∈ l, ∃ b ∈ xs, f a = some b
  | [], _, _, _, ha => by cases ha
  | a :: l, xs, h, x, hx => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, by simp, hb⟩
    · obtain ⟨c, hc, hfc⟩ := mapM_some_exists l hbs x hx
      exact ⟨c, List.mem_cons_of_mem _ hc, hfc⟩

theorem mem_zip_of_length {α β : Type} {a : α} {xs : List α} {ys : List β} (ha : a ∈ xs)
    (hl : xs.length = ys.length) : ∃ b, (a, b) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  exact ⟨ys[i]'(hl ▸ hi), List.mem_iff_getElem.2 ⟨i, by simp [hi, ← hl], by simp⟩⟩

/-- A pick the kinds' answers read as dead is dead (`BreakDead`), where the solver answered as they say. -/
theorem breakDead_dead (he : v.Equivariant) {g : FaultTarget} {asks : KindAnswers L T P v senv coded}
    (hans : KindsAnswered g asks) {k : PickKind v} (h : breakDead g asks k = true) : BreakDead (T := T) (P := P) senv coded g k := by
  match asks, hans, h with
  | some (⟨xs, hxs⟩, any, brk), hans, h =>
    simp only [breakDead, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨hla, hlb⟩, hall⟩ := h
    simp only [kindAsks] at hxs
    split at hxs
    case isFalse => cases hxs
    rename_i hc
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    refine ⟨he, hc.1, hc.2, fun inp hinp => ?_⟩
    obtain ⟨e, hex, hfe⟩ := mapM_some_exists _ hxs inp hinp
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
      Bool.not_eq_false', bne_eq_false_iff_eq] at h1
    rcases h1 with (ha | hf) | hb
    · exact .inr (.inl (h2.1 ha))
    · exact .inr (.inr hf)
    · exact .inl (h2.2 hb)

end

section
variable {L : Layout} {T : List TypeDecl} {P : List AnySite} {v : ServiceV}

/-- A reach cube the checker reads as settled or answered unsat is a leaf of `CubesCover`. -/
theorem reachCube_leaf {senv : ServiceEnv L v (shapes v)} {g : BehaviorTarget} (d : Nat) (ps : List (PickKind v))
    (Bj : {B // unrollBase L T P v senv (List.replicate (d - ps.length) none) = .ok B})
    (Bd : {B // unrollBase L T P v senv (List.replicate d none) = .ok B}) (C : CubeRun L v senv.nT)
    (hC : reachCube L T P v senv g Bj.1 ps = some (.ok C))
    (hr : C.gaps = []) (hq : C.goal = none ∨ ∃ q, C.goal = some q ∧ Unsat L (cubeAsk Bj.1 Bd.1 q)) :
    ReachLeaf (T := T) (P := P) senv g d ps := by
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

/-- A break cube the checker reads as settled or answered unsat is a leaf of `BreakCover`. -/
theorem breakCube_leaf {senv : ServiceEnv L v (shapes v)} {g : FaultTarget} (d : Nat) (ps : List (PickKind v))
    (Bj : {B // unrollBase L T P v senv (List.replicate (d - ps.length) none) = .ok B})
    (Bd : {B // unrollBase L T P v senv (List.replicate d none) = .ok B}) (C : CubeRun L v senv.nT)
    (hC : breakCube L T P v senv g Bj.1 ps = some (.ok C))
    (hr : C.gaps = []) (hq : C.goal = none ∨ ∃ q, C.goal = some q ∧ Unsat L (cubeAsk Bj.1 Bd.1 q)) :
    BreakLeaf (T := T) (P := P) senv g d ps := by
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

/-- search's "unreached within k steps" (Search.unreached): where the trees of the depths 1 to k check (`certOk` with
`reachCube`) and the solver answered unsat to every cube they say it did, no run from the initial state of at most `k`
inputs within the bounds, on which the line's `assumes` hold, shows the target's class at any step (`noModel_upto`). -/
theorem reachCert_sound (chk : Checked P T v) (senv : ServiceEnv L v (shapes v)) (hL : SortedLayout L)
    {g : BehaviorTarget} {base : DepthBases L T P v senv} {cs : List CoverCert}
    (hok : certOk (reachCube L T P v senv g) (fun _ => false) base 1 cs = true)
    (hans : ∀ i c, cs[i]? = some c → ∀ ps ∈ c.unsats v [], CubeAnswered (reachCube L T P v senv g) base (1 + i) ps)
    {xs : List (Input v)} (hlen : xs.length ≤ cs.length) (hin : RunIn L T P v chk.callerData (Step.State.init v) xs)
    (has : ∀ a ∈ Step.Assumption.ofRuns, a.Holds T (Step.State.init v) xs)
    {ys zs : List (Input v)} {x : Input v} (he : xs = ys ++ x :: zs) :
    ¬ Hits T v g x (step T v (run T v (Step.State.init v) ys).1 x) := by
  have hc := certOk_cover (Leaf := ReachLeaf (T := T) (P := P) senv g)
    (Dead := fun _ => False)
    (fun d ps Bj Bd C _ _ _ hC hr hq => reachCube_leaf d ps Bj Bd C hC hr hq)
    (fun _ h => by cases h) 1 cs hok hans
  refine noModel_upto chk senv hL (fun d h1 h2 => ?_) hlen hin has he
  have := hc (d - 1) (by omega)
  rwa [show 1 + (d - 1) = d by omega] at this

/-- search's "unsettled within k steps" (Search.unsettled): where the trees of the depths 1 to k check (`certOk` with
`breakCube`, a pick dead as the kinds' answers say, `breakDead`) and the solver answered unsat to every cube and kind's
question they say it did, no run from the initial state of at most `k` inputs within the bounds on which
`Step.Assumption.ofBreaks` holds faults at its last step by a fault the target covers (`noModel_breaks_upto`). -/
theorem breakCert_sound (chk : Checked P T v) (senv : ServiceEnv L v (shapes v)) {coded : StateCoded L v}
    (hL : SortedLayout L)
    (hv : v.Equivariant) {g : FaultTarget} {base : DepthBases L T P v senv} {asks : KindAnswers L T P v senv coded}
    (hkinds : KindsAnswered g asks) {cs : List CoverCert}
    (hok : certOk (breakCube L T P v senv g) (breakDead g asks) base 1 cs = true)
    (hans : ∀ i c, cs[i]? = some c → ∀ ps ∈ c.unsats v [], CubeAnswered (breakCube L T P v senv g) base (1 + i) ps)
    {ys : List (Input v)} {x : Input v} (hlen : ys.length + 1 ≤ cs.length)
    (hin : RunIn L T P v chk.callerData (Step.State.init v) (ys ++ [x]))
    (has : ∀ a ∈ Step.Assumption.ofBreaks, a.Holds T (Step.State.init v) (ys ++ [x])) {f : Fault}
    (hf : (step T v (run T v (Step.State.init v) ys).1 x).outcome = .halted (.fault f)) : g.covers f = false := by
  have hshown : Step.ShownRun T [] (Step.State.init v) (ys ++ [x]) := has .validInputs (by simp [Step.Assumption.ofBreaks])
  have hno : Step.TakenRun T (Step.State.init v) ys := by
    simpa [Step.Assumption.Holds] using has .noFaultBeforeLast (by simp [Step.Assumption.ofBreaks])
  have hc := certOk_cover (Leaf := BreakLeaf (T := T) (P := P) senv g) (Dead := BreakDead (T := T)
    (P := P) senv coded g)
    (fun d ps Bj Bd C _ _ _ hC hr hq => breakCube_leaf d ps Bj Bd C hC hr hq)
    (fun _ h => breakDead_dead hv hkinds h) 1 cs hok hans
  refine noModel_breaks_upto chk senv (coded := coded) hL (fun d h1 h2 => ?_) hlen hin hshown hno hf
  have := hc (d - 1) (by omega)
  rwa [show 1 + (d - 1) = d by omega] at this

end

end Tazuna.Smt
