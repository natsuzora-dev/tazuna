import Tazuna.Semantics.Unit
import Tazuna.Smt.WithinRel
import Tazuna.Smt.Safe
import Tazuna.Smt.Dead
import Tazuna.Smt.DeadlineStepThm
import Tazuna.Semantics.BehaviorTargetRel
import Tazuna.Smt.UnitLayout
import Tazuna.Semantics.DeadlineRel

/-! What a kind of step does in the service that has only it, it does in the whole service. -/

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir Step

variable {K : Closed T} {v : ServiceV T}

theorem responseTy_within {N : DeclaredName → Bool} {x : ExternalHandle} (h : ∀ t ∈ x.types, t.within N = true) :
    (responseTy x.result x.rejection).within N = true := by
  obtain ⟨n, i, o, _ | j⟩ := x
  · exact h _ (by simp [ExternalHandle.types])
  · exact Ty.within_result.2 ⟨h _ (by simp [ExternalHandle.types]), h _ (by simp [ExternalHandle.types])⟩

theorem of_front {k : StepKind v} {s : State v} {x : Input v} : k.Of (s.front x) x ↔ k.Of s x := by
  cases k with
  | response k =>
    refine exists_congr fun to => exists_congr fun a => exists_congr fun fx => and_congr_right fun hx => ?_
    subst hx
    cases hf : s.pending.find? (·.id == to) with
    | none => rw [front_none hf, hf]
    | some p => rw [(front_find hf).1]
  | _ => exact .rfl

theorem find_cut {e : Ty} {to : Nat} : {ps : List (Pending T e)} → (hk : ∀ p ∈ ps, p.KeptBy K) → {p : Pending T e} →
    ps.find? (·.id == to) = some p → ∃ hp, (ps.pmap Pending.cut hk).find? (·.id == to) = some (p.cut hp)
  | q :: ps, hk, p, h => by
    rw [List.find?_cons] at h
    rw [List.pmap_cons, List.find?_cons]
    rw [show (q.cut (hk _ List.mem_cons_self)).id = q.id from rfl]
    cases hq : q.id == to with
    | true => rw [hq] at h; cases h; exact ⟨hk _ List.mem_cons_self, rfl⟩
    | false => rw [hq] at h; exact find_cut (fun p hp => hk p (List.mem_cons_of_mem _ hp)) h

section
variable {k : StepKind v} (h : (v.only k).KeptBy K)

/-- The state as one of the service that has only the kind: the two have the same machines. -/
def _root_.Tazuna.Ir.State.only (k : StepKind v) (s : State v) : State (v.only k) :=
  { data := s.data, machines := s.machines, pending := s.pending, now := s.now, fresh := s.fresh, nextId := s.nextId,
    pending_lt := s.pending_lt, pending_nodup := s.pending_nodup }

theorem kept_only {s : State v} (hs : Kept s) : Kept (s.only k) := ⟨hs.below, hs.keys, hs.pending, hs.held⟩

/-- The state of the service that has only the kind, over the program it runs. -/
def unitState {s : State v} (hs : Kept s) : State ((v.only k).cut h) := (s.only k).cut h ((kept_only hs).pending.keeps h)

theorem unit_rel (chk : Checked v) {s : State v} (hs : Kept s) :
    StateRen (b := v.toServiceBody) (b' := ((v.only k).cut h).toServiceBody) ⟨ValRen.refl, PartialBijection.refl⟩ s (unitState h hs) :=
  have r := State.cut_rel h (chk.only k) (kept_only hs).below ((kept_only hs).pending.keeps h)
  ⟨r.data, r.machines, r.requests, r.now, r.fresh, r.nextId⟩

theorem input_unit (chk : Checked v) (he : v.Equivariant) {s : State v} (hs : Kept s) {x : Input v} (hof : k.Of s x)
    (hw : ∀ to a, x = .response to a → a.1.comparable T = true ∧ a.1.within K.types.has = true) :
    ∃ x' : Input ((v.only k).cut h), (k.unit h).Of (unitState h hs) x' ∧
      Input.Rel (b := v.toServiceBody) (b' := ((v.only k).cut h).toServiceBody) (ds := v.declared) ⟨ValRen.refl, PartialBijection.refl⟩ s.now s.now x x' := by
  have hcw : v.caller.within K.types.has = true := h.tys.decl.caller
  have wire {t : Ty} (ht : t ∈ v.wireTys) : t.comparable T = true := chk.wireComparable ht
  cases k with
  | command i =>
    obtain ⟨c, y, rfl⟩ := hof
    have hr : Forall2 (CommandEntry.Rel ValRen.refl) (v.only (.command i)).commands ((v.only (.command i)).cut h).commands :=
      (ServiceV.commands_cut h).symm ▸ forall2_pmap _ fun x hx hk => CommandEntry.cut_rel hk ((he.only _).command _ hx)
    rw [ServiceV.commands_only_command] at hr
    obtain ⟨c', hc', hr⟩ := forall2_getElem? hr (i := 0) rfl
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hc'
    obtain ⟨y', hy⟩ := hr.payload_cut (h.tys.command ((ServiceV.commands_only_command i).symm ▸ List.mem_cons_self)).1 (wire (ServiceIn.wire_of_line (what := (v.commands.get i).name ++ " payload") (by
      simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]
      exact .inl (.inl (.inl (.inr ⟨_, List.get_mem _ i, List.mem_cons_self⟩)))))) y
    exact ⟨.command ⟨0, hl⟩ (Ty.pushV K.le hcw c) y', ⟨_, y', rfl⟩, .command hr (Ty.rel0_push hcw he.caller c) hy⟩
  | query i =>
    obtain ⟨c, y, rfl⟩ := hof
    have hr : Forall2 (QueryEntry.Rel ValRen.refl) (v.only (.query i)).queries ((v.only (.query i)).cut h).queries :=
      (ServiceV.queries_cut h).symm ▸ forall2_pmap _ fun x hx hk => QueryEntry.cut_rel hk ((he.only _).query _ hx)
    rw [ServiceV.queries_only_query] at hr
    obtain ⟨c', hc', hr⟩ := forall2_getElem? hr (i := 0) rfl
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hc'
    obtain ⟨y', hy⟩ := hr.payload_cut (h.tys.query ((ServiceV.queries_only_query i).symm ▸ List.mem_cons_self)).1 (wire (ServiceIn.wire_of_line (what := (v.queries.get i).name ++ " payload") (by
      simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]
      exact .inl (.inl (.inr ⟨_, List.get_mem _ i, List.mem_cons_self⟩))))) y
    exact ⟨.query ⟨0, hl⟩ (Ty.pushV K.le hcw c) y', ⟨_, y', rfl⟩, .query hr (Ty.rel0_push hcw he.caller c) hy⟩
  | response k =>
    obtain ⟨to, ⟨t, a⟩, fx, rfl, hf⟩ := hof
    have ha := hw _ _ rfl
    refine ⟨.response to (WireVal.cut K ⟨t, a⟩ ha.2), ?_, .response rfl (.mk (Ty.rel0_push ha.2 ha.1 a))⟩
    obtain ⟨hk, e⟩ := find_cut (fun p hp => (kept_only hs).pending.keeps h p hp) hf
    obtain ⟨sh, hsh, hr⟩ := forall2_getElem? (shapes_cut h) (List.getElem?_eq_getElem k.2)
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hsh
    obtain ⟨y, hy⟩ := hr.pending_cut hk rfl
    exact ⟨to, _, Ty.up _ (PendingShape.fields_isStructureFree _) y, rfl, e.trans (congrArg some (hy.trans (PendingShape.pending_up _ _ y).symm))⟩
  | event i =>
    obtain ⟨y, rfl⟩ := hof
    have hyw : (v.subscriptions.get i).event.within K.types.has = true := h.tys.decl.subscriptions _ List.mem_cons_self
    exact ⟨.event ⟨0, Nat.one_pos⟩ (Ty.pushV K.le hyw y), ⟨_, rfl⟩, .event
      (.mk (Closure.cut_rel (h.funs _ (root_subscribe List.mem_cons_self))
        ((SubscriptionDecl.rel_self _).1 (forall2_self (he.self _).subscriptions _ (List.get_mem _ i)))))
      (.mk (Ty.rel0_push hyw (wire (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.get_mem _ i)))))) y))⟩
  | clock =>
    obtain ⟨n, rfl⟩ := hof
    exact ⟨.clock n, ⟨n, rfl⟩, .clock (PartialBijection.point_of_eq rfl)⟩
  | timer j ht =>
    obtain ⟨⟨j, y⟩, rfl, rfl⟩ := hof
    obtain ⟨hk, e⟩ := ServiceV.machine_at_cut h j.1 j.2
    obtain ⟨y', hy⟩ : ∃ y' : (((v.only (.timer j ht)).cut h).machines.get ⟨j.1, Nat.lt_of_lt_of_eq j.2 (ServiceV.machines_length_cut h).symm⟩).key.den0 K.program,
        WireVal.Rel ValRen.refl ⟨_, y⟩ ⟨_, y'⟩ := by
      rw [e]; exact ⟨Ty.pushV K.le hk.tys.1 y, .mk (Ty.rel0_push hk.tys.1 (he.keys _ (List.get_mem _ _)) y)⟩
    exact ⟨.timer ⟨_, y'⟩, ⟨_, rfl, rfl⟩, .timer (.some rfl hy)⟩

/-- A step of the service and one of the unit, from related states on related inputs. -/
structure UnitStep [Runnable v] [Runnable ((v.only k).cut h)] (s : State v) (x : Input v) (s' : State ((v.only k).cut h)) (x' : Input ((v.only k).cut h)) :
    Prop where
  state : StateRen (b := v.toServiceBody) (b' := ((v.only k).cut h).toServiceBody) (ds := v.declared) ⟨ValRen.refl, PartialBijection.refl⟩ s s'
  input : Input.Rel (b := v.toServiceBody) (b' := ((v.only k).cut h).toServiceBody) (ds := v.declared) ⟨ValRen.refl, PartialBijection.refl⟩ s.now s'.now x x'
  step : SteppedBut (b := v.toServiceBody) (b' := ((v.only k).cut h).toServiceBody) (ds := v.declared) ⟨ValRen.refl, PartialBijection.refl⟩ []
    (step v s x) (step ((v.only k).cut h) s' x')

theorem _root_.Tazuna.Ir.Input.fits_rel (S : Ty → Nat) {τ : ServiceTys} {T' : Ir.Program} {b : ServiceBody T (SubscriptionV T String) Nat τ}
    {b' : ServiceBody T' (SubscriptionV T' String) Nat τ} {ds : List (String × ExternalHandle)} {R : Renaming} {now now' : Int}
    {x : Input ⟨⟨τ, b⟩, ds⟩} {x' : Input ⟨⟨τ, b'⟩, ds⟩} (hx : Input.Rel R now now' x x') : x.Fits S ↔ x'.Fits S := by
  have wire {t t' : Ty} {y : t.den0 T} {y' : t'.den0 T'} (h : WireVal.Rel R.ctr ⟨t, y⟩ ⟨t', y'⟩) : FitsV S t y ↔ FitsV S t' y' := by
    cases h with | mk h => exact FitsV_rel S _ h
  cases hx with
  | command _ hc hy => exact and_congr (FitsV_rel S _ hc) (wire hy)
  | query => exact .rfl
  | @response _ _ w w' _ hw => obtain ⟨_, _⟩ := w; obtain ⟨_, _⟩ := w'; exact wire hw
  | event _ hy => exact wire hy
  | clock => exact .rfl
  | timer ht => cases ht with | some _ hk => exact wire hk

theorem _root_.Tazuna.Ir.Written.input_rel (w : Written) {τ : ServiceTys} {T' : Ir.Program} {b : ServiceBody T (SubscriptionV T String) Nat τ}
    {b' : ServiceBody T' (SubscriptionV T' String) Nat τ} {ds : List (String × ExternalHandle)} {R : Renaming} {now now' : Int}
    {x : Input ⟨⟨τ, b⟩, ds⟩} {x' : Input ⟨⟨τ, b'⟩, ds⟩} (hx : Input.Rel R now now' x x') : w.input x = w.input x' := by
  have wire {t t' : Ty} {y : t.den0 T} {y' : t'.den0 T'} (h : WireVal.Rel R.ctr ⟨t, y⟩ ⟨t', y'⟩) :
      Ty.maxItemsOk w.maxItems t y = Ty.maxItemsOk w.maxItems t' y' := by
    cases h with | mk h => exact Ty.maxItemsOk_rel _ _ h
  cases hx with
  | command _ hc hy =>
    show (_ && _) = (_ && _)
    rw [Ty.maxItemsOk_rel _ _ hc, wire hy]
  | query _ hc hy =>
    show (_ && _) = (_ && _)
    rw [Ty.maxItemsOk_rel _ _ hc, wire hy]
  | @response _ _ w w' _ hw => obtain ⟨_, _⟩ := w; obtain ⟨_, _⟩ := w'; exact wire hw
  | event _ hy => exact wire hy
  | clock => rfl
  | timer ht => cases ht with | some _ hk => exact wire hk

variable [Runnable v] [Runnable ((v.only k).cut h)]

/-- What the unit's steps of the kind do, the service's do, where the two claims are carried between a step and its like (`link`).
A response that answers no request halts, whatever its type (`hu`). -/
theorem _root_.Tazuna.Ir.StepKind.Safe.of_unit (chk : Checked v) (he : v.Equivariant) {lf : LayoutFacts v} {S : Ty → Nat} {w : Written}
    {A C : State v → Input v → Prop} {A' C' : State ((v.only k).cut h) → Input ((v.only k).cut h) → Prop} (hq : (k.unit h).Safe S w A' C')
    (link : ∀ {s x s' x'}, UnitStep h s x s' x' → (A s x → A' s' x') ∧ (C' s' x' → C s x))
    (hu : ∀ s x, InScope S w s x → step v s x = ⟨s, .halted (.notEnabled .unmatched), [], []⟩ → C s x) : k.Safe S w A C := by
  intro s x hs hof hA
  have run (hw : ∀ to a, x = .response to a → a.1.comparable T = true ∧ a.1.within K.types.has = true) : C s x := by
    obtain ⟨x', hof', hx⟩ := input_unit h chk he hs.kept (of_front.1 hof) hw
    have hst := unit_rel h chk hs.kept
    haveI : Runnable (T := K.program) ⟨⟨v.toServiceTys, ((v.only k).cut h).toServiceBody⟩, v.declared⟩ := ‹Runnable ((v.only k).cut h)›
    have hstep := step_rel (ServiceV.unit_stepRel k h he _) (PartialBijection.mono_of_eq (R := PartialBijection.refl) fun h => h) hst hx nofun
    obtain ⟨h1, h2⟩ := link ⟨hst, hx, hstep⟩
    exact h2 (hq _ x' ⟨State.cut_kept h (chk.only k) (he.only k) (kept_only hs.kept), (Within.rel S (ServiceV.unit_stepRel k h he _).machines.rel hst).1 hs.within,
      (w.input_rel hx).symm.trans hs.written, (Input.fits_rel S hx).1 hs.fits⟩ (of_front.2 hof') (h1 hA))
  cases x with
  | response to a =>
    rcases response_shape hs.kept to a with ⟨sh, hsh, ht⟩ | hun
    · refine run fun to' a' e => ?_
      cases e
      have hd := h.tys.declared _ (ExternalKind.owner_mem sh.owned)
      refine ⟨comparable_of_embeddable _ (inputTys_embeddable (lf := lf) chk _ (ht ▸ shape_inputTy hsh)), ht ▸ ?_⟩
      exact responseTy_within hd
    · exact hu _ _ hs hun
  | _ => exact run nofun

theorem noFault_unit {g : FaultTarget} {s : State v} {x : Input v} {s' x'} (hr : UnitStep h s x s' x') : NoFault g s' x' → NoFault g s x := by
  intro hn f hg hf
  have := hr.step.outcome
  rw [hf] at this
  refine hn f hg ?_
  revert this
  generalize (step ((v.only k).cut h) s' x').outcome = o
  intro this
  match o, this with
  | .halted (.fault _), rfl => rfl

theorem noFault_unit' {s : State v} {x : Input v} {s' x'} (hr : UnitStep h s x s' x') (hf : ∀ f, (step v s x).outcome ≠ .halted (.fault f)) :
    ∀ f, (step ((v.only k).cut h) s' x').outcome ≠ .halted (.fault f) := by
  intro f e
  have := hr.step.outcome
  rw [e] at this
  revert this hf
  generalize (step v s x).outcome = o
  intro hf this
  match o, this with
  | .halted (.fault _), rfl => exact hf _ rfl

theorem staysWithin_unit (he : v.Equivariant) {S : Ty → Nat} {w : Written} {s : State v} {x : Input v} {s' x'} (hr : UnitStep h s x s' x') :
    StaysWithin S w s' x' → StaysWithin S w s x :=
  (Within.rel S (ServiceV.unit_stepRel k h he _).machines.rel hr.step.state).2

section
variable {s : State v} {x : Input v} {s' : State ((v.only k).cut h)} {x' : Input ((v.only k).cut h)} {S : Ty → Nat}

theorem accepted_unit (hr : UnitStep h s x s' x') : (step ((v.only k).cut h) s' x').outcome = .accepted ↔ (step v s x).outcome = .accepted := by
  have := hr.step.outcome
  revert this
  generalize (step v s x).outcome = o
  generalize (step ((v.only k).cut h) s' x').outcome = o'
  intro this
  match o, o', this with
  | .accepted, .accepted, _ => simp
  | .halted _, .halted _, _ => simp

/-- Where the terms of a service's step fit the counts, those of the unit's do. -/
theorem stepFits_unit {W : NodeRef → Prop} (c' : CheckedSpec K.program W) (hv' : (v.only k).cut h ∈ c'.spec.services) (he : v.Equivariant) {lf : LayoutFacts v} {lf' : LayoutFacts ((v.only k).cut h)} {sl : Slots v} {sl' : Slots ((v.only k).cut h)}
    (hc : sl'.count = sl.count) (hw : sl'.written = sl.written) (hr : UnitStep h s x s' x') :
    StepFits (.ofService lf sl) v s x → StepFits (.ofService lf' sl') ((v.only k).cut h) s' x' := by
  have hv := ServiceV.unit_stepRel k h he ValRen.refl
  haveI : Runnable (T := K.program) ⟨⟨v.toServiceTys, ((v.only k).cut h).toServiceBody⟩, v.declared⟩ := ‹Runnable ((v.only k).cut h)›
  have hS : (Layout.ofService lf' sl').count = (Layout.ofService lf sl).count := by rw [ofService_count, ofService_count, hc]
  have hW : (Layout.ofService lf' sl').written = (Layout.ofService lf sl).written := hw
  have hT := hv.program
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  have ha := (hv.apply.fits hT (Layout.ofService lf sl).count).1.1
  have hi := (RuleV.fits_rel hT (Layout.ofService lf sl).count hv.invariants).1
  unfold StepFits
  rw [hS, hW]
  refine ⟨?_, ?_, hi h3, (RuleV.appFits_rel hT _ hv.invariants hr.state.data).1 h4, (instChecksFit_rel hT _ hr.state.data hr.state.now hv.machines.rel hr.state.machines).1 h5,
    stepFits_rel hv (PartialBijection.mono_of_eq (R := PartialBijection.refl) fun h => h) _ _ hr.state hr.input nofun h6⟩
  · have hx := hr.input
    clear h2 h4 h5 h6 hr
    cases hx with
    | command hxy => exact ⟨commandCodes_rel _ hxy h1.1, ha h1.2.1, hi h1.2.2⟩
    | query hxy => exact queryCodes_rel _ hxy h1
    | event hxy => exact ⟨wrapCodes_rel _ hxy h1.1, ha h1.2.1, hi h1.2.2⟩
    | response | clock | timer => exact ⟨ha h1.1, hi h1.2⟩
  · have hx := hr.input
    clear h1 h4 h5 h6 hr
    cases hx with
    | query => trivial
    | _ => exact sitesFit_unit h c' hv' he lf lf' hc h2

theorem keepsDeadline_unit (chk : Checked v) (he : v.Equivariant) {d : DeadlineV T Nat v.data v.event} {d' : DeadlineV K.program Nat v.data v.event}
    (hd : d.Rel ValRen.refl d') (hr : UnitStep h s x s' x') : KeepsDeadline (v := (v.only k).cut h) S d' s' x' → KeepsDeadline S d s x := by
  have hb := ServiceV.unit_stepRel k h he ValRen.refl
  have hew : v.event.within K.types.has = true := h.tys.decl.event
  have hev := Ty.rel0_push hew (comparable_of_embeddable _ (stateTysOk_iff.1 chk.stateTysOk).2.2.2.1.1)
  haveI : Runnable (T := K.program) ⟨⟨v.toServiceTys, ((v.only k).cut h).toServiceBody⟩, v.declared⟩ := ‹Runnable ((v.only k).cut h)›
  have hin := instFitsAt_rel hb.program S hr.state.data hb.machines.rel
  have hout := instFitsAt_rel hb.program S hr.step.state.data hb.machines.rel
  intro hk
  refine ⟨fun ev hev' => ?_, fun tr hG p hp => ?_, fun hf => hout.2 (hk.fits (hf.imp hin.1 fun hne e => hne ?_))⟩
  · obtain ⟨ev', hm, hrel⟩ := forall2_mem_left hr.step.events ev hev'
    exact (FitsV_rel S _ hrel).2 (hk.events ev' hm)
  · refine (hk.breaks (Ty.pushV K.le hew tr) ((FitsV_rel (T := T) (T' := K.program) S _ (hev tr)).1 hG) p ?_).imp_right fun hn hf => hn (hin.1 hf)
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hp
    exact List.mem_filter.2 ⟨h1, (DeadlineV.broken_rel hb.program hd hr.state hr.step (hev tr) p).symm.trans h2⟩
  · have := forall2_length hr.step.events
    exact List.eq_nil_of_length_eq_zero (this.trans (congrArg List.length e))

theorem deadlineStepFits_unit (chk : Checked v) (he : v.Equivariant) {d : DeadlineV T Nat v.data v.event} {d' : DeadlineV K.program Nat v.data v.event}
    (hd : d.Rel ValRen.refl d') (hr : UnitStep h s x s' x') : DeadlineStepFits S d s x → DeadlineStepFits (v := (v.only k).cut h) S d' s' x' := by
  have hT := (ServiceV.unit_stepRel k h he ValRen.refl).program
  have hew : v.event.within K.types.has = true := h.tys.decl.event
  have hev := Ty.rel0_push hew (comparable_of_embeddable _ (stateTysOk_iff.1 chk.stateTysOk).2.2.2.1.1)
  intro hf tr' hG
  obtain ⟨tr, rfl⟩ : ∃ tr, tr' = Ty.pushV K.le hew tr := ⟨_, (Ty.pushV_pullV K.le hew tr').symm⟩
  obtain ⟨h1, h2, h3, h4⟩ := hf tr ((FitsV_rel (T := T) (T' := K.program) S _ (hev tr)).2 hG)
  refine ⟨(hd.after.fits hT S).1.1 h1, (hd.then_.fits hT S).1.1 h2, (hd.at_.fits hT S).1.1 h3, fun ha => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := h4 ((accepted_unit h hr).1 ha)
  have hdata := hr.step.state.data
  have mem {ev'} (hm : ev' ∈ (step ((v.only k).cut h) s' x').events) := forall2_mem_right hr.step.events ev' hm
  refine ⟨fun ev' hm => ?_, (hd.at_.appFits hT S ⟨hr.state.data, hev tr, trivial⟩).1 g2, fun ev' hm => ?_, (hd.at_.appFits hT S ⟨hdata, hev tr, trivial⟩).1 g4⟩
  · obtain ⟨ev, hm, he⟩ := mem hm
    obtain ⟨i1, i2, i3⟩ := g1 ev hm
    refine ⟨(hd.after.appFits hT S ⟨he, trivial⟩).1 i1, fun ev2' hm2 => ?_, (hd.at_.appFits hT S ⟨hdata, he, trivial⟩).1 i3⟩
    obtain ⟨ev2, hm2, he2⟩ := mem hm2
    exact (hd.then_.appFits hT S ⟨he, he2, trivial⟩).1 (i2 ev2 hm2)
  · obtain ⟨ev, hm, he⟩ := mem hm
    exact (hd.then_.appFits hT S ⟨hev tr, he, trivial⟩).1 (g3 ev hm)

theorem unshown_unit {g : BehaviorTarget} (hr : UnitStep h s x s' x') : Unshown g s' x' → Unshown g s x := by
  intro hu hf hh
  refine hu (noFault_unit' h hr hf) ?_
  have := classes_rel hr.input hr.step
  unfold Hits at hh ⊢
  exact this ▸ hh

end

section Unmatched
variable {s : State v} {x : Input v} (hu : step v s x = ⟨s, .halted (.notEnabled .unmatched), [], []⟩)
include hu

theorem noFault_unmatched {g : FaultTarget} : NoFault g s x := by intro f _; rw [hu]; nofun

theorem keepsDeadline_unmatched {S : Ty → Nat} {d : DeadlineV T Nat v.data v.event} : KeepsDeadline S d s x where
  events := by rw [hu]; nofun
  breaks := fun tr _ p hp => by
    rw [d.breaks_quiet tr (by rw [hu]) (by rw [hu]) (by rw [hu])] at hp
    cases hp
  fits := fun hf => by
    rw [hu] at hf ⊢
    exact hf.resolve_right fun h => h rfl

end Unmatched

end

/-! What prove shows of a unit's step it shows of the service's: the same claims over the two layouts, which give a collection the
same slots. -/
section Layouts
variable {k : StepKind v} (h : (v.only k).KeptBy K) (chk : Checked v) (he : v.Equivariant) {lf : LayoutFacts v} {sl : Slots v} {L : Layout T} (hL : L = .ofService lf sl)
  {v' : ServiceV K.program} {own : StepKind v'} (hk : (⟨v', own⟩ : Sigma StepKind) = ⟨(v.only k).cut h, k.unit h⟩)
  {lf' : LayoutFacts v'} {sl' : Slots v'} {L' : Layout K.program} (hL' : L' = .ofService lf' sl')
  (hc : sl'.count = sl.count) (hw : sl'.written = sl.written)
include hL hL' hc in
theorem count_unit : L'.count = L.count := by subst hL hL'; rw [ofService_count, ofService_count, hc]

include hL hL' hw in
theorem written_unit : L'.written = L.written := by subst hL hL'; exact hw

variable [Runnable v] [Runnable v']
include h chk he hL hk hL' hc hw

theorem stays_of_unit {A : State v → Input v → Prop} (hq : own.Safe L'.count L'.written (fun _ _ => True) (StaysWithin L'.count L'.written)) :
    k.Safe L.count L.written A (StaysWithin L.count L.written) := by
  rw [count_unit hL hL' hc, written_unit hL hL' hw] at hq
  cases hk
  exact .of_unit h chk he (lf := lf) hq (fun hr => ⟨fun _ => trivial, staysWithin_unit h he hr⟩) fun _ _ hs hu => by
    unfold StaysWithin; rw [hu]; exact hs.within

theorem noFault_of_unit {W : NodeRef → Prop} (c' : CheckedSpec K.program W) (hv' : v' ∈ c'.spec.services) {g : FaultTarget} {b : Prop} (hq : own.Safe L'.count L'.written (fun s x => StepFits L' v' s x ∨ b) (NoFault g)) :
    k.Safe L.count L.written (fun s x => StepFits L v s x ∨ b) (NoFault g) := by
  rw [count_unit hL hL' hc, written_unit hL hL' hw] at hq
  cases hk
  subst hL hL'
  exact .of_unit h chk he (lf := lf) hq (fun hr => ⟨.imp_left (stepFits_unit h c' hv' he hc hw hr), noFault_unit h hr⟩) fun _ _ _ hu => noFault_unmatched hu

theorem unshown_of_unit {W : NodeRef → Prop} (c' : CheckedSpec K.program W) (hv' : v' ∈ c'.spec.services) {g : BehaviorTarget} (hg : g.byQuery = false) {b : Prop}
    (hq : own.Safe L'.count L'.written (fun s x => StepFits L' v' s x ∨ b) (Unshown g)) :
    k.Safe L.count L.written (fun s x => StepFits L v s x ∨ b) (Unshown g) := by
  rw [count_unit hL hL' hc, written_unit hL hL' hw] at hq
  cases hk
  subst hL hL'
  exact .of_unit h chk he (lf := lf) hq (fun hr => ⟨.imp_left (stepFits_unit h c' hv' he hc hw hr), unshown_unit h hr⟩) fun _ _ _ hu =>
    unshown_idle hg (.inr ⟨_, hu⟩)

theorem keepsDeadline_of_unit {W : NodeRef → Prop} (c' : CheckedSpec K.program W) (hv' : v' ∈ c'.spec.services) {j : Nat} {d : DeadlineV T Nat v.data v.event} {d' : DeadlineV K.program Nat v'.data v'.event}
    (hd : v.deadlines[j]? = some d) (hd' : v'.deadlines[j]? = some d') {a b : Prop}
    (hq : own.Safe L'.count L'.written
      (fun s x => (StepFits L' v' s x ∨ a) ∧ (DeadlineStepFits L'.count d' s x ∨ b)) (KeepsDeadline L'.count d')) :
    k.Safe L.count L.written (fun s x => (StepFits L v s x ∨ a) ∧ (DeadlineStepFits L.count d s x ∨ b)) (KeepsDeadline L.count d) := by
  rw [count_unit hL hL' hc, written_unit hL hL' hw] at hq
  cases hk
  obtain ⟨d2, h2, hr⟩ := forall2_getElem? (ServiceV.deadlines_unit k h he) hd
  cases h2.symm.trans hd'
  subst hL hL'
  exact .of_unit h chk he (lf := lf) hq
    (fun hst => ⟨.imp (.imp_left (stepFits_unit h c' hv' he hc hw hst)) (.imp_left (deadlineStepFits_unit h chk he hr hst)), keepsDeadline_unit h chk he hr hst⟩)
    fun _ _ _ hu => keepsDeadline_unmatched hu

end Layouts

end Tazuna.Smt
