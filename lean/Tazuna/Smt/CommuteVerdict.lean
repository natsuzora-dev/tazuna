import Tazuna.Smt.FaultVerdict
import Tazuna.Smt.Runs

/-! How `prove` reads a commute target's verdict. Kinds of one content share their names, so a target has one place
per two of their kinds, and `run_lines` rests on every place of the service and on every input kind's encoding, not on
one line. The verdict reads each place's statuses and each kind's (`commuteVerdict`), and `commuteVerdict_lines` says
that a reading within the bounds names exactly the hypotheses `run_lines` takes. A commute line never reads proved:
`run_lines` holds where every order of the cascade stays within the bounds, which no question proves. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- What one commute place's lines said: no question (`Layout.commuteAsk` gives none), or its bound question's
status and its target question's, the target's unsat where the two kinds are alone and it is not asked. -/
inductive PairStatus where
  | unasked
  | asked (bound target : Status)
deriving DecidableEq, Repr

def PairStatus.bound : PairStatus → Status
  | .unasked => .unsat
  | .asked b _ => b

def PairStatus.target : PairStatus → Status
  | .unasked => .unsat
  | .asked _ t => t

/-- The verdict of a commute target, as `prove`'s answers give it. -/
inductive CommuteVerdict where
  | withinBounds
  /-- A target question of one of its places has a model: a counterexample to induction. -/
  | unproved
  /-- A question of a commute place, a kind's bound question, or a kind's encoding, has no answer. -/
  | undecided
  /-- `--only` left out a commute place's questions. -/
  | skipped
  /-- Another commute target's line has a model, and `run_lines` rests on every place, so no theorem speaks for this
  target. -/
  | othersUnproved
deriving DecidableEq, Repr

/-- The verdict of a commute target from the statuses of its own places `mine`, of every commute place of the service
`all`, and of each input kind, in the order of `proveInputs`: none for a kind whose encoding has a gap. -/
def commuteVerdict (mine all : List PairStatus) (ks : List (Option KindStatus)) : CommuteVerdict :=
  if mine.any (·.target == .sat) then .unproved
  else if ks.any Option.isNone || boundUndecided ks ||
      all.any (fun p => p.target == .undecided || p.bound == .undecided) then .undecided
  else if all.any (·.target == .skipped) then .skipped
  else if all.any (·.target == .sat) then .othersUnproved
  else .withinBounds

section
variable {L : Layout} {T : List TypeDecl} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L v (shapes v)}
  {coded : StateCoded L v}

/-- The status reads the place `p`'s questions: unasked only where `Layout.commuteAsk` gives none, and a target status
unsat only where the questions were built and the target question is unsat or the two kinds are alone. -/
def PairStatus.Reads (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV)
    (senv : ServiceEnv L v (shapes v)) (coded : StateCoded L v)
    (p : OwnPlace L v.event × OwnPlace L v.event) : PairStatus → Prop
  | .unasked => L.commuteAsk P v senv p.1 p.2 = .none
  | .asked _ t => t = .unsat → ∃ bq tq, commuteQuestions L T P v senv coded p.1 p.2 = .ok (bq, tq) ∧
      (Unsat L tq ∨ L.alone P v senv p.1 p.2 = true)

/-- The statuses read the service's commute places: every place has one that reads its questions. -/
def PairsRead (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v))
    (coded : StateCoded L v) (ps : List ((OwnPlace L v.event × OwnPlace L v.event) × PairStatus)) : Prop :=
  ∀ p ∈ L.commutePlaces v.event, ∃ st, (p, st) ∈ ps ∧ st.Reads L T P v senv coded p

/-- A within-the-bounds reading names `run_lines`' hypotheses: every input kind's step question was built, and every
commute place's line holds (`CommuteOk`) where the codes of its two kinds and `apply` fit and `F` holds. -/
theorem commuteVerdict_lines {mine : List PairStatus}
    {ps : List ((OwnPlace L v.event × OwnPlace L v.event) × PairStatus)}
    {ks : List (SymInput L v (shapes v) senv.nT × Option KindStatus)} (hp : PairsRead L T P v senv coded ps)
    (hr : StatusesRead L T P v senv coded ks) (h : commuteVerdict mine (ps.map (·.2)) (ks.map (·.2)) = .withinBounds)
    {F : Prop} (hcf : ∀ p ∈ L.commutePlaces v.event, CommuteCodesFit L P v p.1 p.2 ∧ F) :
    (∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v), ∃ a, stepAsk L T P v senv coded inp = .ok a) ∧
      ∀ p ∈ L.commutePlaces v.event, CommuteOk L T P v senv coded F p := by
  unfold commuteVerdict at h
  split at h
  · cases h
  rename_i hmine
  split at h
  · cases h
  rename_i hund
  split at h
  · cases h
  rename_i hskip
  split at h
  · cases h
  rename_i hsat
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.any_eq_false, beq_iff_eq] at hund hskip hsat
  refine ⟨fun inp hinp => ?_, fun p hpl => ?_⟩
  · rw [← hr.1] at hinp
    obtain ⟨⟨inp', k?⟩, hq, rfl⟩ := List.mem_map.1 hinp
    cases k? with
    | none => exact absurd (hund.1.1 none (List.mem_map_of_mem hq)) (by decide)
    | some k =>
      obtain ⟨gs, qs, hqs, -⟩ := hr.2 _ hq k rfl
      obtain ⟨a, ha, -⟩ := questions_bound hqs
      exact ⟨a, ha⟩
  · obtain ⟨st, hst, hreads⟩ := hp p hpl
    have hm : st ∈ ps.map (·.2) := List.mem_map.2 ⟨_, hst, rfl⟩
    cases st with
    | unasked => exact .inr hreads
    | asked b t =>
      have ht : t = .unsat := by
        have h1 := (hund.2 _ hm).1
        have h2 := hskip _ hm
        have h3 := hsat _ hm
        simp only [PairStatus.target] at h1 h2 h3
        cases t <;> simp_all
      obtain ⟨bq, tq, hq, htq⟩ := hreads ht
      exact .inl ⟨bq, tq, hq, htq, .inr (hcf p hpl)⟩

/-- `run_lines` behind a commute target's within-the-bounds verdict: where `commuteVerdict` reads it within the bounds from
statuses that read the service's questions, take a run from the initial state on valid inputs. Every cascade a step of
the run starts, at a state and an input within the bounds where the step fits, ends in every order as `settle` does, up
to renaming the names the cascade made, or both fault, wherever the codes of every commute place's two kinds and
`apply` fit, every order of the cascade runs within the bounds (`CascadeFits`), and every step in progress it reaches
fits them (`cascade_lines`). -/
theorem commuteVerdict_within (c : CheckedSpec) (hv : v ∈ c.spec.services) (hL : SortedLayout L)
    (senv : ServiceEnv L v (shapes v)) {coded : StateCoded L v} (hinit : Step.invariants (Step.State.init v) = [])
    {mine : List PairStatus}
    {ps : List ((OwnPlace L v.event × OwnPlace L v.event) × PairStatus)}
    {ks : List (SymInput L v (shapes v) senv.nT × Option KindStatus)} (hp : PairsRead L c.T c.P v senv coded ps)
    (hr : StatusesRead L c.T c.P v senv coded ks) (h : commuteVerdict mine (ps.map (·.2)) (ks.map
    (·.2)) = .withinBounds)
    {xs : List (Input v)} (hxs : ∀ a ∈ Step.Assumption.ofSteps, a.Holds c.T (Step.State.init v) xs) {x : Input v}
    (hx : x.Valid (run c.T v (Step.State.init v) xs).1) (hW : Within L (shapes v) (run c.T v (Step.State.init v) xs).1)
    (hvals : (inputVals L (c.checked v hv).callerData x).isSome) (hxb : L.written.input x = true)
    (hstep : StepFits L c.T c.P v (run c.T v (Step.State.init v) xs).1 x)
    {a : Step.Acc v} (ha : Step.begins c.T (run c.T v (Step.State.init v) xs).1 x = some a)
    (hcodes : ∀ p ∈ L.commutePlaces v.event, CommuteCodesFit L c.P v p.1 p.2) (hcasc : CascadeFits L c.T a)
    (hfit : ∀ b, Diamond.Reach (Step.ownSys c.T v) a b → Within L (shapes v) b.state) :
    ∀ fuel {r}, Diamond.Runs (Step.ownSys c.T v) fuel a r →
      Diamond.Agree (Step.Same a.state.fresh a.state.nextId) r (Step.settle c.T fuel a) := by
  obtain ⟨hasks, hpairs⟩ := commuteVerdict_lines hp hr h (F := CascadeFits L c.T a) fun p hpl => ⟨hcodes p hpl, hcasc⟩
  have hsteps : ∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v),
      BoundLine L c.T c.P v senv coded (StepFits L c.T c.P v (run c.T v
        (Step.State.init v) xs).1 x) inp := fun inp hinp =>
    let ⟨a', ha'⟩ := hasks inp hinp
    ⟨a', ha', .inr hstep⟩
  obtain ⟨hinv, hs, hk⟩ := run_keeps c hv (Step.ShownRun.valid c.T (hxs .idsShownBeforeUse (by simp [Step.Assumption.ofSteps])))
  exact cascade_lines c hv hL senv (begins_keeps c hv hinv hs hk hx ha) (begins_coded (c.checked v hv) senv hsteps hinv
    hs (Tazuna.Ir.run_invariants c.T _ xs hinit) hk hW hvals hxb ha) (begins_live (c.checked v hv) senv hinv hk hW hvals ha)
    hpairs hfit

end

end Tazuna.Smt
