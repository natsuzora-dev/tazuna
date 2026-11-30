import Tazuna.Smt.Lines
import Tazuna.Smt.Cover

/-! T5 for runs: the cascades `cascade_lines` speaks about are every cascade a run from the initial state on valid
inputs starts. Each step of such a run keeps the run's invariants (wire ids below the next, names below the counter,
the program's sites, instances in the step's form), and a cascade starts (`Step.Begins`) with what a commute question
assumes of its state (`begins_keeps`). Its waiting own effects are coded wherever the step that starts it is within
the slots (`begins_coded`): the step's encoding relates each own effect its events or timers queue to a value, and a
step line that reads proved, or within the bounds where the step fits, makes the encoding speak for the step. A clock
line fires one timer, the one it names, so its timers leave no order to check. -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {L : Layout} {v : ServiceV}

/-- A cascade a step on a valid input starts keeps what a commute question assumes of its state, where the state the step
starts from keeps the run's invariants. -/
theorem begins_keeps (c : CheckedSpec) (hv : v ∈ c.spec.services) {s : State v} (hinv : Step.Inv c.P s)
    (hs : Step.StateSupp s) (hk : Step.KeysOk c.T s) {x : Input v} (hx : x.Valid s) {a : Step.Acc v}
    (h : Step.Begins c.T s x a) : CascadeKeeps c.T c.P a := by
  have hr := (c.checked v hv).reach
  have hsupp := Step.begins_supp c.T (c.equivariant v hv) hs hinv.below hx h
  have hnil : ∀ s' : State v, Step.QueueOk c.P ({ state := s' } : Step.Acc v) := fun _ x hx => nomatch hx
  refine ⟨hsupp, ?_, ?_, ?_⟩
  · cases h with
    | command i caller input a h => exact Step.execCommand_inv c.T hr _ hinv _ _ _ h a (.inl rfl)
    | answer to value p h a hp _ happ =>
      refine Step.applyEvents_inv c.T hr _ _ ?_ happ
      refine ⟨fun p hp => hinv.below p (List.mem_filter.1 hp).1, ?_, fun p hp => hinv.reach p (List.mem_filter.1 hp).1,
        fun p hp => hinv.shaped p (List.mem_filter.1 hp).1⟩
      exact (List.filter_sublist.map _).nodup hinv.nodup
    | event i value a h => exact Step.applyEvents_inv c.T hr _ _ hinv h
    | clock time t s' effs a _ hf h =>
      have hf' := Step.fire_inv hr.1 { s with now := time } (Step.Inv.congr hinv rfl rfl) _ hf
      exact Step.start_inv { state := s' } effs hf'.1 hf'.2.1 hf'.2.2 h
  · cases h with
    | command i caller input a h =>
      rcases Step.execCommand_acc c.T _ _ _ _ h a (.inl rfl) with rfl | ⟨evs, he⟩
      · exact hnil _
      · exact Step.applyEvents_queue c.T hr evs _ he (Step.Inv.congr hinv rfl rfl) (hnil _)
    | answer to value p h a hp _ happ =>
      refine Step.applyEvents_queue c.T hr _ _ happ ?_ (hnil _)
      refine ⟨fun p hp => hinv.below p (List.mem_filter.1 hp).1, ?_, fun p hp => hinv.reach p (List.mem_filter.1 hp).1,
        fun p hp => hinv.shaped p (List.mem_filter.1 hp).1⟩
      exact (List.filter_sublist.map _).nodup hinv.nodup
    | event i value a h => exact Step.applyEvents_queue c.T hr _ _ h hinv (hnil _)
    | clock time t s' effs a _ hf h =>
      have hf' := Step.fire_inv hr.1 { s with now := time } (Step.Inv.congr hinv rfl rfl) _ hf
      exact Step.start_queue { state := s' } effs h (hnil _) hf'.2.1
  · cases h with
    | command i caller input a h => exact Step.execCommand_keys c.T _ hk _ _ _ h a (.inl rfl)
    | answer to value p h a hp _ happ => exact Step.applyEvents_keys c.T _ _ hk happ
    | event i value a h => exact Step.applyEvents_keys c.T _ _ hk h
    | clock time t s' effs a _ hf h =>
      exact (Step.fire_keys c.T { s with now := time } hk t hf).congr c.T (Step.start_machines { state := s' } effs h)
        (Step.start_records { state := s' } effs h)

/-- The state a run on valid inputs reaches from the initial state keeps the run's invariants. -/
theorem run_keeps (c : CheckedSpec) (hv : v ∈ c.spec.services) {xs : List (Input v)}
    (hxs : Step.ValidRun c.T (Step.State.init v) xs) :
    Step.Inv c.P (run c.T v (Step.State.init v) xs).1 ∧ Step.StateSupp (run c.T v (Step.State.init v) xs).1 ∧
      Step.KeysOk c.T (run c.T v (Step.State.init v) xs).1 := by
  have he := c.equivariant v hv
  have hr := (c.checked v hv).reach
  exact ⟨run_inv c.T hr _ Step.init_inv xs,
    Step.run_supp c.T he hr _ Step.init_inv (Step.init_supp he) xs hxs,
    run_keys c.T _ (Step.init_keys c.T (fun m hm => ((c.checked v hv).keys m hm).2) (c.checked v hv).idle) xs⟩

/-- What a step line's answers say, whichever verdict it reads: the input kind's questions are built, and its bound
question is unsat (`Prove.proved`) or `F` holds, the fit of the step the line's scope names (`Prove.withinBounds`). -/
def StepLine (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v)) (F : Prop)
    (inp : SymInput v (shapes v) senv.nT) : Prop :=
  ∃ gs qs, questions L T P v senv inp = .ok (gs, qs) ∧
    ((∀ q ∈ qs, q.target = none → Unsat L q.ask) ∨ F)

/-- Every own effect a cascade starts with is coded, where the step that starts it begins at a state and an input
within the slots and its input kind's step line reads proved, or within the bounds and the step stays within the slots
(`StepFits`): the bound question or the scope makes the step stay within the slots, and there its encoding relates each
own effect its events or timers queue to a value. -/
theorem begins_coded {P : List AnySite} {E : List AnyEffectSite} {T : List TypeDecl} (chk : Checked P E T v)
    (senv : ServiceEnv L v (shapes v)) {s : State v} {x : Input v}
    (hq : ∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v),
      StepLine L T P v senv (StepFits L T P v s x) inp)
    (hinv : Step.Inv P s) (hsupp : Step.StateSupp s) (hheld : Step.invariants s = []) (hkeys : Step.KeysOk T s)
    (hW : Within L (shapes v) s) (hx : (inputVals L chk.callerData x).isSome) {a : Step.Acc v}
    (hb : Step.Begins T s x a) : QueueCoded L a := by
  obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 hx
  have hord : ∀ m ∈ v.machines, m.key.ordered T = true := fun m hm => (chk.keys m hm).2
  rcases covered_front chk senv hkeys hW x hivs with ⟨inp, hmem, _, M, hM, hsel, hS, hxd, hcase, -⟩ | h
  · simp only [List.append_nil] at hM hsel
    obtain ⟨gs, qs, hqs, hor⟩ := hq inp hmem
    obtain ⟨hr, hm, -⟩ := Step.front_fields s x
    replace hb := Step.begins_front.2 hb
    replace hfit' := hor.imp_right (stepFits_front (L := L) (P := P)).2
    clear hor
    replace hinv := Step.front_inv hinv x
    replace hsupp := Step.front_supp hsupp x
    replace hkeys := Step.KeysOk.congr T hkeys hm hr
    replace hheld : Step.invariants (s.front x) = [] := by rw [Step.front_invariants]; exact hheld
    rcases hfit' with hun | hfit
    · obtain ⟨t, ht, hcodes, hsites, hcond⟩ := bound_cond chk senv inp hqs hS hinv hsupp hkeys hheld hxd hcase
        fun q hq' hn => (hun q hq' hn).noModel_at (questions_tys L T P v senv hqs q hq') (questions_dts L T P v senv hqs q hq')
          (questions_vars L T P v senv hqs q hq') M
          (fun n h => varSorted_of_sorted (hM n h)) hsel
      exact ((step_encode chk senv (decode_state hS) hinv hxd ht).2 hcodes hsites (hcase t ht)).2.2 hcond a hb
    · obtain ⟨a, ha, -⟩ := bind_ok.1 hqs
      have ht := stepAsk_t ha
      have henc := step_encode chk senv (decode_state hS) hinv hxd ht
      have hcodes := henc.1.2 (codesFit_of_decode hxd hfit.1)
      have hsites := sites_of_decode senv ht hxd hfit.2.1
      have E := henc.2 hcodes hsites (hcase _ ht)
      exact E.2.2 (E.1.2 hfit.2.2.2.2.2) _ hb
  · exact (h.2.1 a hb).elim

/-- The cascade a step starts begins as its input's kind reads (`SymInput.co`). -/
theorem begins_coJ {M : Model} {T : List TypeDecl} {P : List AnySite} {E : List AnyEffectSite} (hv : v.Reach P E)
    {shs : List (PendingShape v.event)} {n : Nat} {s : State v} {inp : SymInput v shs n} {hc}
    {x : Input v} (hx : inp.decode M L hc = some x) {a : Step.Acc v} (hb : Step.Begins T s x a) : inp.CoJ P a := by
  cases inp with
  | event k sv =>
    obtain ⟨value, rfl, -⟩ := decode_event hx
    cases hb with
    | event _ _ _ h => exact coJ_event T hv k _ value h
  | clock st tm =>
    obtain ⟨time, t, rfl, -, -⟩ := decode_clock hx
    cases hb with
    | clock _ _ s' effs _ _ hf h => exact coJ_clock hv _ _ hf h
  | _ =>
    intro c hc
    obtain ⟨_, _, _, _, _, he⟩ := co_some hc
    rcases he with ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩ <;> cases he

/-- The cascade a step of a run starts has its own effects among those the input's kind can queue
(`begins_liveJ`), and as the kind reads them together (`begins_coJ`). -/
theorem begins_live {P : List AnySite} {E : List AnyEffectSite} {T : List TypeDecl} (chk : Checked P E T v)
    (senv : ServiceEnv L v (shapes v)) {s : State v} {x : Input v} (hinv : Step.Inv P s) (hkeys : Step.KeysOk T s)
    (hW : Within L (shapes v) s) (hx : (inputVals L chk.callerData x).isSome) {a : Step.Acc v}
    (hb : Step.Begins T s x a) :
    ∃ inp ∈ stepInputs v (shapes v) senv.nT (stateWidth v), inp.LiveJ P a ∧ inp.CoJ P a := by
  obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 hx
  rcases covered chk senv hkeys hW x hivs with ⟨inp, hmem, _, M, -, -, -, hxd, -, -⟩ | h
  · exact ⟨inp, hmem, begins_liveJ chk.reach hinv hxd hb, begins_coJ chk.reach hxd hb⟩
  · exact (h.2.1 a hb).elim

/-- T5 for runs, scoped to the slots: in a checked spec's service whose initial state keeps its invariants, and a layout
whose datatypes have sorts (as the service's, `sorted_ofParts`), take a run from the initial state on valid inputs. Every cascade a step of the run starts, at a state and an input within the
slots, ends in every order as `settle` does, up to renaming the names the cascade made, or both fault, wherever every
step in progress it reaches in any order fits the slots, every input kind's step line reads proved or within the
bounds where the step fits (`StepLine`), and every listed commute target reads proved or within the bounds where
the cascade fits (`CommuteLine`, `CascadeFits`), or no input kind's cascade has the two waiting together (`CommuteOk`,
`Layout.apart`, `Layout.alone`). -/
theorem run_lines (c : CheckedSpec) (hv : v ∈ c.spec.services) (hL : SortedLayout L) (senv : ServiceEnv L v (shapes v))
    (hinit : Step.invariants (Step.State.init v) = [])
    {xs : List (Input v)} (hxs : Step.Assumption.validInputs.Holds c.T (Step.State.init v) xs) :
    (∀ {x : Input v}, x.Valid (run c.T v (Step.State.init v) xs).1 →
      Within L (shapes v) (run c.T v (Step.State.init v) xs).1 →
      (inputVals L (c.checked v hv).callerData x).isSome →
      (∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v),
        StepLine L c.T c.P v senv (StepFits L c.T c.P v (run c.T v (Step.State.init v) xs).1 x) inp) →
      ∀ {a : Step.Acc v}, Step.Begins c.T (run c.T v (Step.State.init v) xs).1 x a →
      (∀ p ∈ L.commutePlaces v.event, CommuteOk L c.T c.P v senv (CascadeFits L c.T a) p) →
      (∀ b, Diamond.Reach (Step.ownSys c.T v) a b → Within L (shapes v) b.state) →
      ∀ fuel {r}, Diamond.Runs (Step.ownSys c.T v) fuel a r →
        Diamond.Agree (Step.Same a.state.fresh a.state.nextId) r (Step.settle c.T fuel a)) := by
  obtain ⟨hinv, hs, hk⟩ := run_keeps c hv (Step.ShownRun.valid c.T hxs)
  intro x hx hW hvals hsteps a ha hpairs hfit
  exact cascade_lines c hv hL senv (begins_keeps c hv hinv hs hk hx ha) (begins_coded (c.checked v hv) senv hsteps hinv hs
    (Tazuna.Ir.run_invariants c.T _ xs hinit) hk hW hvals ha) (begins_live (c.checked v hv) senv hinv hk hW hvals ha)
    hpairs hfit

end

end Tazuna.Smt
