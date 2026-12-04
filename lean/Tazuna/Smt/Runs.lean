import Tazuna.Smt.Lines
import Tazuna.Smt.Cover

/-! `run_lines` for runs: the cascades `cascade_lines` speaks about are every cascade a run from the initial state on valid
inputs starts. Each step of such a run keeps the run's invariants (wire ids below the next, names below the counter,
the program's sites, instances in the step's form), and a cascade starts (`Step.begins`) with what a commute question
assumes of its state (`begins_keeps`). Its waiting own effects are coded wherever the step that starts it is within
the bounds (`begins_coded`): the step's encoding relates each own effect its events or timers queue to a value, and a
step line that reads proved, or within the bounds where the step fits, makes the encoding speak for the step. A clock
line fires one timer, the one it names, so its timers leave no order to check. -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {L : Layout} {v : ServiceV}

/-- A cascade a step on a valid input starts keeps what a commute question assumes of its state, where the state the step
starts from keeps the run's invariants. -/
theorem begins_keeps (c : CheckedSpec) (hv : v ∈ c.spec.services) {s : State v} (hinv : Step.PendingInv c.P s)
    (hs : Step.StateBelowCounter s) (hk : Step.KeysOk c.T s) {x : Input v} (hx : x.Valid s) {a : Step.Acc v}
    (h : Step.begins c.T s x = some a) : CascadeKeeps c.T c.P a := by
  have hr := (c.checked v hv).reach
  have hP := (c.checked v hv).sites
  have hsupp := Step.begins_supp c.T (c.equivariant v hv) hs hx h
  exact ⟨hsupp, Step.begins_stepInv c.T hP hr hinv h, Step.begins_queue c.T hP hr hinv h, Step.begins_keys c.T hk h⟩

/-- The state a run on valid inputs reaches from the initial state keeps the run's invariants. -/
theorem run_keeps (c : CheckedSpec) (hv : v ∈ c.spec.services) {xs : List (Input v)}
    (hxs : Step.ValidRun c.T (Step.State.init v) xs) :
    Step.PendingInv c.P (run c.T v (Step.State.init v) xs).1 ∧ Step.StateBelowCounter (run c.T v (Step.State.init v) xs).1 ∧
      Step.KeysOk c.T (run c.T v (Step.State.init v) xs).1 := by
  have he := c.equivariant v hv
  have hr := (c.checked v hv).reach
  have hP := (c.checked v hv).sites
  exact ⟨run_inv c.T hP hr _ Step.init_inv xs,
    Step.run_supp c.T he hP hr _ Step.init_inv (Step.init_supp he) xs hxs,
    run_keys c.T _ (Step.init_keys c.T (fun m hm => ((c.checked v hv).keys m hm).2) (c.checked v hv).idle) xs⟩

/-- Every own effect a cascade starts with is coded, where the step that starts it begins at a state and an input
within the bounds and its input kind's step line reads proved, or reads within the bounds and the step stays within
them (`StepFits`): the bound question or the scope makes the step stay within the bounds, and there its encoding
relates each own effect its events or timers queue to a value. -/
theorem begins_coded {P : List AnySite} {T : List TypeDecl} (chk : Checked P T v)
    (senv : ServiceEnv L v (shapes v)) {coded : StateCoded L v} {s : State v} {x : Input v}
    (hq : ∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v),
      BoundLine L T P v senv coded (StepFits L T P v s x) inp)
    (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hheld : Step.invariants s = []) (hkeys : Step.KeysOk T s)
    (hW : Within L (shapes v) s) (hx : (inputVals L chk.callerData x).isSome) (hxb : L.written.input x = true)
    {a : Step.Acc v} (hb : Step.begins T s x = some a) : QueueCoded L a := by
  obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 hx
  rcases reached_kind chk senv hinv hsupp hheld hkeys hW x hivs hxb with ⟨inp, hmem, M, r⟩ | h
  · obtain ⟨ask, hask, hor⟩ := hq inp hmem
    rw [← Step.begins_front] at hb
    rcases hor.imp_right (stepFits_front (L := L) (P := P)).2 with hun | hfit
    · obtain ⟨t, ht, hcodes, hsites, hcond⟩ := bound_cond chk senv inp hask r.state r.inv r.supp r.keys r.held r.input
        r.case r.bounded r.inBounds (r.ask hask hun)
      exact ((step_encode chk senv (decode_state r.state) r.inv r.input ht).2 hcodes hsites (r.case t ht)).2.2 hcond a hb
    · have ht := (stepAsk_ok hask).step
      have henc := step_encode chk senv (decode_state r.state) r.inv r.input ht
      have hcodes := henc.1.2 (codesFit_of_decode r.input hfit.1)
      have hsites := sites_of_decode senv ht r.input hfit.2.1
      have E := henc.2 hcodes hsites (r.case _ ht)
      exact E.2.2 (E.1.2 hfit.2.2.2.2.2) _ hb
  · simp [h.2.1] at hb

/-- The cascade a step starts begins as its input's kind reads (`SymInput.ownSites`). -/
theorem begins_keepsQueue {M : Model} {T : List TypeDecl} {P : List AnySite} (hv : v.Reach P)
    {shs : List (PendingShape v.event)} {n : Nat} {s : State v} {inp : SymInput L v shs n} {hc}
    {x : Input v} (hx : inp.decode M L hc = some x) {a : Step.Acc v} (hb : Step.begins T s x = some a) : inp.KeepsQueue P a := by
  cases inp with
  | event k sv =>
    obtain ⟨value, rfl, -⟩ := decode_event hx
    exact keepsQueue_event T hv k _ value (Step.begins_inv T hb)
  | clock st tm =>
    obtain ⟨time, t, rfl, -, -⟩ := decode_clock hx
    obtain ⟨s', effs, -, hf, h⟩ := Step.begins_inv T hb
    exact keepsQueue_clock _ _ hf h
  | _ =>
    intro c hc
    obtain ⟨_, _, _, _, _, he⟩ := ownSites_some hc
    rcases he with ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩ <;> cases he

/-- The cascade a step of a run starts has its own effects among those the input's kind can queue
(`begins_liveJ`), and as the kind reads them together (`begins_keepsQueue`). -/
theorem begins_live {P : List AnySite} {T : List TypeDecl} (chk : Checked P T v)
    (senv : ServiceEnv L v (shapes v)) {s : State v} {x : Input v} (hinv : Step.PendingInv P s) (hkeys : Step.KeysOk T s)
    (hW : Within L (shapes v) s) (hx : (inputVals L chk.callerData x).isSome) {a : Step.Acc v}
    (hb : Step.begins T s x = some a) :
    ∃ inp ∈ stepInputs (L := L) v (shapes v) senv.nT (stateWidth v), inp.LiveJ P a ∧ inp.KeepsQueue P a := by
  obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 hx
  rcases covered chk senv hkeys hW x hivs with ⟨inp, hmem, _, M, -, -, -, hxd, -, -⟩ | h
  · exact ⟨inp, hmem, begins_liveJ chk.reach hinv hxd hb, begins_keepsQueue chk.reach hxd hb⟩
  · simp [h.2.1] at hb

/-- Commute targets for runs, scoped to the slots: in a checked spec's service whose initial state keeps its invariants, and a layout
whose datatypes have sorts (as the service's, `sorted_ofService`), take a run from the initial state on valid inputs. Every cascade a step of the run starts, at a state and an input within the
slots, ends in every order as `settle` does, up to renaming the names the cascade made, or both fault, wherever every
step in progress it reaches in any order fits the slots, every input kind's step line reads proved or within the
bounds where the step fits (`BoundLine`), and every listed commute target's bound question is unsat or its codes fit
and the cascade fits (`CommuteLine`, `CascadeFits`), or no input kind's cascade has the two waiting together (`CommuteOk`,
`Layout.alone`). -/
theorem run_lines (c : CheckedSpec) (hv : v ∈ c.spec.services) (hL : SortedLayout L) (senv : ServiceEnv L v
    (shapes v)) {coded : StateCoded L v}
    (hinit : Step.invariants (Step.State.init v) = [])
    {xs : List (Input v)} (hxs : ∀ a ∈ Step.Assumption.ofSteps, a.Holds c.T (Step.State.init v) xs) :
    (∀ {x : Input v}, x.Valid (run c.T v (Step.State.init v) xs).1 →
      Within L (shapes v) (run c.T v (Step.State.init v) xs).1 →
      (inputVals L (c.checked v hv).callerData x).isSome → L.written.input x = true →
      (∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v),
        BoundLine L c.T c.P v senv coded (StepFits L c.T c.P v (run c.T v (Step.State.init v) xs).1 x) inp) →
      ∀ {a : Step.Acc v}, Step.begins c.T (run c.T v (Step.State.init v) xs).1 x = some a →
      (∀ p ∈ L.commutePlaces v.event, CommuteOk L c.T c.P v senv coded (CascadeFits L c.T a) p) →
      (∀ b, Diamond.Reach (Step.ownSys c.T v) a b → Within L (shapes v) b.state) →
      ∀ fuel {r}, Diamond.Runs (Step.ownSys c.T v) fuel a r →
        Diamond.Agree (Step.Same a.state.fresh a.state.nextId) r (Step.settle c.T fuel a)) := by
  obtain ⟨hinv, hs, hk⟩ := run_keeps c hv (Step.ShownRun.valid c.T (hxs .idsShownBeforeUse (by simp [Step.Assumption.ofSteps])))
  intro x hx hW hvals hxb hsteps a ha hpairs hfit
  exact cascade_lines c hv hL senv (begins_keeps c hv hinv hs hk hx ha) (begins_coded (c.checked v hv) senv hsteps hinv hs
    (Tazuna.Ir.run_invariants c.T _ xs hinit) hk hW hvals hxb ha) (begins_live (c.checked v hv) senv hinv hk hW hvals ha)
    hpairs hfit

end

end Tazuna.Smt
