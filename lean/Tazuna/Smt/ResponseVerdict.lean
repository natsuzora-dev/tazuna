import Tazuna.Smt.FaultVerdict
import Tazuna.Smt.RespStepThm

/-! How `prove` reads a response's lines. Each input kind asks two questions about a response, its bound question and
its target question (`respQuestions`). A kind's line rests on its own target question (`resp_line_within`,
`resp_line_proved`); the response's verdict reads every kind's two statuses and every kind's step encoding
(`responseVerdict`), and `responseVerdict_lines` and `responseVerdict_proved_lines` say that a proved or within-the-bounds
reading names exactly the hypotheses `response_holds` and `response_scoped` take. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- What one input kind's questions about a response said: its bound question's status and its target question's. A
encoding gap of either is no answer. -/
structure RespStatus where
  bound : Status
  target : Status
deriving DecidableEq, Repr

/-- The verdict of a response, as `prove`'s answers give it. -/
inductive ResponseVerdict where
  | proved
  | withinBounds
  /-- A kind's target question has a model: a counterexample to induction. -/
  | unproved
  /-- A question about it, a kind's bound question, or a kind's encoding, has no answer. -/
  | undecided
  /-- `--only` left out a kind's questions about it. -/
  | skipped
deriving DecidableEq, Repr

/-- The verdict of a response from each input kind's statuses about it `rs` and each kind's statuses `ks` (none for a
kind whose encoding has a gap), both in the order of `proveInputs`. `fits` says every input and the initial state fit
the slots. A bound question with no answer leaves the verdict undecided, as `faultVerdict` does. -/
def responseVerdict (rs : List RespStatus) (fits : Bool) (ks : List (Option KindStatus)) : ResponseVerdict :=
  if rs.any (·.target == .sat) then .unproved
  else if ks.any Option.isNone || boundUndecided ks ||
      rs.any (fun r => r.bound == .undecided || r.target == .undecided) then .undecided
  else if rs.any (·.target == .skipped) then .skipped
  else if fits && ks.all (fun k => k.any (·.bound == .unsat)) && rs.all (·.bound == .unsat) then .proved
  else .withinBounds

section
variable {L : Layout} {T : List TypeDecl} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L v (shapes v)}
  {resp : ResponseV v.records v.event} {coded : StateCoded L v}

/-- The statuses read one kind's response questions: an unsat target status is its target question's unsat answer,
and an unsat bound status its bound question's. -/
def RespStatus.Reads (L : Layout) (T : List TypeDecl) (P : List AnySite) (senv : ServiceEnv L v (shapes v))
    (coded : StateCoded L v)
    (resp : ResponseV v.records v.event) (inp : SymInput L v (shapes v) senv.nT) (r : RespStatus) : Prop :=
  (r.target = .unsat → RespLine L T P senv coded resp inp) ∧
    (r.bound = .unsat → RespBoundUnsat L T P senv coded resp inp)

/-- The statuses read the service's questions about the response: one per input kind, in the order of
`proveInputs`, each reading its kind's questions. -/
def RespStatusesRead (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV)
    (senv : ServiceEnv L v (shapes v)) (coded : StateCoded L v) (resp : ResponseV v.records v.event)
    (rs : List (SymInput L v (shapes v) senv.nT × RespStatus)) : Prop :=
  rs.map (·.1) = proveInputs v (shapes v) senv.nT (stateWidth v) ∧ ∀ p ∈ rs, p.2.Reads L T P senv coded resp p.1

/-- A proved or within-the-bounds verdict reads every kind's encoding as built, no bound question as unanswered, and
every kind's target status about the response as unsat. -/
theorem responseVerdict_open {rs : List RespStatus} {fits : Bool} {ks : List (Option KindStatus)}
    (h : responseVerdict rs fits ks = .proved ∨ responseVerdict rs fits ks = .withinBounds) :
    (∀ k ∈ ks, k.isSome = true) ∧ boundUndecided ks = false ∧ ∀ r ∈ rs, r.target = .unsat := by
  unfold responseVerdict at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i hsat hund hskip
  have hbound : boundUndecided ks = false := by simp at hund; exact hund.1.2
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.any_eq_false, beq_iff_eq] at hsat hund hskip
  refine ⟨fun k hk => ?_, hbound, fun r hr => ?_⟩
  · cases k with
    | none => exact absurd (hund.1.1 none hk) (by decide)
    | some _ => rfl
  · have h2 := (hund.2 r hr).2
    have h1 := hsat r hr
    have h3 := hskip r hr
    cases ht : r.target <;> simp_all

/-- A proved or within-the-bounds verdict reads every kind's target question about the response as unsat. -/
theorem responseVerdict_lines {rs : List (SymInput L v (shapes v) senv.nT × RespStatus)} {fits : Bool}
    {ks : List (Option KindStatus)} (hr : RespStatusesRead L T P v senv coded resp rs)
    (h : responseVerdict (rs.map (·.2)) fits ks = .proved ∨ responseVerdict (rs.map (·.2)) fits ks = .withinBounds) :
    ∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v), RespLine L T P senv coded resp inp := by
  obtain ⟨-, -, hall⟩ := responseVerdict_open h
  intro inp hinp
  rw [← hr.1] at hinp
  obtain ⟨⟨inp', r⟩, hp, rfl⟩ := List.mem_map.1 hinp
  exact (hr.2 _ hp).1 (hall r (List.mem_map_of_mem hp))

/-- A proved verdict reads every input and the initial state as fitting the slots, every kind's bound question as
unsat, and every kind's response bound question as unsat. -/
theorem responseVerdict_proved_lines {rs : List (SymInput L v (shapes v) senv.nT × RespStatus)} {fits : Bool}
    {ks : List (SymInput L v (shapes v) senv.nT × Option KindStatus)} (hk : StatusesRead L T P v senv coded ks)
    (hr : RespStatusesRead L T P v senv coded resp rs) (h : responseVerdict (rs.map (·.2)) fits (ks.map
    (·.2)) = .proved) :
    fits = true ∧ (∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v), BoundLine L T P v senv coded False inp) ∧
      ∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v), RespBoundUnsat L T P senv coded resp inp := by
  have hb : fits = true ∧ (ks.map (·.2)).all (fun k => k.any (·.bound == .unsat)) = true ∧
      (rs.map (·.2)).all (·.bound == .unsat) = true := by
    unfold responseVerdict at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · rename_i hp; simp only [Bool.and_eq_true] at hp; exact ⟨hp.1.1, hp.1.2, hp.2⟩
    · cases h
  refine ⟨hb.1, fun inp hinp => ?_, fun inp hinp => ?_⟩
  · rw [← hk.1] at hinp
    obtain ⟨⟨inp', k?⟩, hp, rfl⟩ := List.mem_map.1 hinp
    have hk' := List.all_eq_true.1 hb.2.1 _ (List.mem_map_of_mem (f := (·.2)) hp)
    cases k? with
    | none => simp at hk'
    | some k =>
      have hbu : k.bound = .unsat := by simpa using hk'
      obtain ⟨gs, qs, hq, hreads⟩ := hk.2 _ hp k rfl
      obtain ⟨a, ha, q, hq', hn, e⟩ := questions_bound hq
      exact ⟨a, ha, .inl (e ▸ hreads.1 hbu q hq' hn)⟩
  · rw [← hr.1] at hinp
    obtain ⟨⟨inp', r⟩, hp, rfl⟩ := List.mem_map.1 hinp
    have hbu : r.bound = .unsat := by simpa using List.all_eq_true.1 hb.2.2 _ (List.mem_map_of_mem (f := (·.2)) hp)
    exact (hr.2 _ hp).2 hbu

/-- Of the inputs `prove` asks about, the step from `s` on `x` is of `inp`'s kind alone (`ofKind_unique`). -/
theorem ofKind_alone {senv : ServiceEnv L v (shapes v)} {inp : SymInput L v (shapes v) senv.nT} {s : State v}
    {x : Input v} (hm : inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v)) (hk : inp.OfKind s x) :
    ∀ inp' ∈ proveInputs v (shapes v) senv.nT (stateWidth v), inp'.OfKind s x → inp' = inp :=
  fun _ hm' hk' => ofKind_unique (dedupBy_pairwise _ _) hm' hm hk' hk

/-- Behind one input kind's within-the-bounds response line: where the kind's response target question is unsat,
a step of its kind (`SymInput.OfKind`), from a state a run on valid inputs reaches from an initial state whose
invariants hold, keeps what `ResponseV.Keeps` asks of one step, wherever the state is within the bounds, the input fits
them (or is an answer that names no request), the step fits them (or the kind's bound question is unsat) and the
response's functions fit them at the step (or the kind's response bound question is unsat). -/
theorem resp_line_within (chk : Checked P T v) (he : v.Equivariant) (senv : ServiceEnv L v (shapes v))
    {coded : StateCoded L v}
    {resp : ResponseV v.records v.event} (hinit : Step.invariants (Step.State.init v) = []) (is : List (Input v))
    (hvalid : Step.ValidRun T (Step.State.init v) is) (x : Input v) (inp : SymInput L v (shapes v) senv.nT)
    (hm : inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v)) (hq : RespLine L T P senv coded resp inp)
    (hk : inp.OfKind ((run T v (Step.State.init v) is).1.front x) x)
    (hW : Within L (shapes v) (run T v (Step.State.init v) is).1) (hxb : L.written.input x = true)
    (hx : (inputVals L chk.callerData x).isSome ∨
      step T v (run T v (Step.State.init v) is).1 x =
        ⟨(run T v (Step.State.init v) is).1, .halted (.refused .unmatched), [], []⟩)
    (hfit : StepFits L T P v (run T v (Step.State.init v) is).1 x ∨ BoundLine L T P v senv coded False inp)
    (hrf : (∀ tr, (embedV L v.event (Ty.up _ v.event_data tr)).isSome →
      RespFits L T resp (run T v (Step.State.init v) is).1 x tr) ∨ RespBoundUnsat L T P senv coded resp inp) :
    resp.Keeps T (instFitsAt L.count v.machines) (fun tr => (embedV L v.event (Ty.up _ v.event_data tr)).isSome)
      (run T v (Step.State.init v) is).1 x :=
  let ⟨hinv, hsupp, hkeys, hheld⟩ := run_state chk he hinit is hvalid
  have halone := ofKind_alone hm hk
  state_keeps chk senv (fun inp' hm hc => halone inp' hm hc ▸ hq) hinv hsupp hheld hkeys hW hxb hx
    (hfit.imp_right fun h inp' hm hc => halone inp' hm hc ▸ h) (hrf.imp_right fun h inp' hm hc => halone inp' hm hc ▸ h)

/-- Behind one input kind's proved response line: where every input kind's bound question has no model and every
input and the initial state fit the slots, every state a run on valid inputs reaches from an initial state whose
invariants hold is within the bounds (`run_within`); where the kind's response target question and response bound
question are unsat too, a step of its kind (`SymInput.OfKind`), from such a state, keeps what `ResponseV.Keeps` asks
of one step. -/
theorem resp_line_proved (chk : Checked P T v) (he : v.Equivariant) (senv : ServiceEnv L v (shapes v))
    {coded : StateCoded L v}
    {resp : ResponseV v.records v.event} (hinit : Step.invariants (Step.State.init v) = [])
    (h0 : initFits L v = true) (hin : inputsFit L v = true)
    (hb : ∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v), BoundLine L T P v senv coded False inp)
    (inp : SymInput L v (shapes v) senv.nT) (hm : inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v))
    (hq : RespLine L T P senv coded resp inp) (hrb : RespBoundUnsat L T P senv coded resp inp) (is : List (Input v))
    (hvalid : Step.ValidRun T (Step.State.init v) is) (hib : ∀ y ∈ is, L.written.input y = true) :
    Within L (shapes v) (run T v (Step.State.init v) is).1 ∧
      ∀ x, L.written.input x = true → inp.OfKind ((run T v (Step.State.init v) is).1.front x) x →
        resp.Keeps T (instFitsAt L.count v.machines) (fun tr => (embedV L v.event (Ty.up _ v.event_data tr)).isSome)
          (run T v (Step.State.init v) is).1 x := by
  obtain ⟨hinv, hsupp, hkeys, hheld⟩ := run_state chk he hinit is hvalid
  have hW := run_within chk he senv hin hb hinit h0 is hvalid hib
  refine ⟨hW, fun x hxb hk => ?_⟩
  have halone := ofKind_alone hm hk
  exact state_keeps chk senv (fun inp' hm hc => halone inp' hm hc ▸ hq) hinv hsupp hheld hkeys
    hW hxb (inputs_fit chk hin hW x hxb) (.inr fun inp' hm _ => hb inp' hm) (.inr fun inp' hm hc => halone inp' hm hc ▸ hrb)

/-- Behind a proved response (Target.final's proved): where `responseVerdict` reads the response as proved from
statuses that read the service's questions, with `inputsFit` and `initFits` the fit it reads, no run on valid inputs
within the written bounds from an initial state whose invariants hold violates the response, at any length
(`response_holds`). -/
theorem responseVerdict_proved (chk : Checked P T v) (he : v.Equivariant) {resp : ResponseV v.records v.event}
    {rs : List (SymInput L v (shapes v) senv.nT × RespStatus)}
    {ks : List (SymInput L v (shapes v) senv.nT × Option KindStatus)} (hk : StatusesRead L T P v senv coded ks)
    (hr : RespStatusesRead L T P v senv coded resp rs)
    (h : responseVerdict (rs.map (·.2)) (inputsFit L v && initFits L v) (ks.map (·.2)) = .proved)
    (hinit : Step.invariants (Step.State.init v) = []) (xs : List (Input v))
    (hvalid : Step.ValidRun T (Step.State.init v) xs) (hib : ∀ y ∈ xs, L.written.input y = true) :
    ¬ resp.Violated ((run T v (Step.State.init v) xs).2.map Result.moment) := by
  obtain ⟨hfits, hb, hrb⟩ := responseVerdict_proved_lines hk hr h
  simp only [Bool.and_eq_true] at hfits
  exact response_holds chk he senv (responseVerdict_lines hr (.inl h)) hrb hb hinit hfits.2 hfits.1 xs hvalid hib

/-- Behind a response within the bounds (Target.final's within the bounds): where `responseVerdict` reads the
response as proved or within the bounds from statuses that read the service's questions about it, no run on valid
inputs from an initial state whose invariants hold violates the response, as long as every step of the run stays
within the bounds (`RespScope`, `response_scoped`). -/
theorem responseVerdict_within (chk : Checked P T v) (he : v.Equivariant) {resp : ResponseV v.records v.event}
    {rs : List (SymInput L v (shapes v) senv.nT × RespStatus)} {fits : Bool} {ks : List (Option KindStatus)}
    (hr : RespStatusesRead L T P v senv coded resp rs)
    (h : responseVerdict (rs.map (·.2)) fits ks = .proved ∨ responseVerdict (rs.map (·.2)) fits ks = .withinBounds)
    (hinit : Step.invariants (Step.State.init v) = []) (xs : List (Input v))
    (hvalid : Step.ValidRun T (Step.State.init v) xs)
    (hscope : Step.EachStep T (RespScope L T P senv coded chk.callerData resp) (Step.State.init v) xs) :
    ¬ resp.Violated ((run T v (Step.State.init v) xs).2.map Result.moment) :=
  response_scoped chk he senv (responseVerdict_lines hr h) hinit xs hvalid hscope

end

end Tazuna.Smt
