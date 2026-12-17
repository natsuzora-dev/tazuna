import Tazuna.Smt.DeadlineStep
import Tazuna.Smt.DecodeTotal

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

variable {tb : Nat}

section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T}

def ClockFits (s : State v) : Input v → Prop
  | .clock _ => timersFit L.count s.data s.machines
  | _ => True

end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {n : Nat}

theorem predT_encode {e : Ty} (he : e.isStructureFree T = true) (f : Fun T (Ty.fn [e] Ty.bool)) {s : HandlerDef L [e] Ty.bool}
    {c1 : Term .bool} (hf : f.code L = .ok (s.code, c1)) (hc1 : Holds M c1) (x : e.den0 T) {ev : Term (L.sort e)}
    (hx : RelV (T := T) L e (Ty.up e he x) (ev.denote M)) {t c : Term .bool} {heT : e.termCoded = true}
    (h : predT heT s ev = .ok (t, c)) :
    (Holds M c ↔ f.appFits L.count (x, ())) ∧ (Holds M c → (Holds M t ↔ Ty.toBool (f.fn (x, ())) = true)) := by
  have h1 : Code.ofSorted? (L := L) e ev = some (Code.ofSorted e ev heT) := Code.ofSorted?_some
  have hrc : Smt.Rel M L e (Ty.up e he x) (Code.ofSorted e ev heT) := (rel_ofSorted _).2 hx
  have hargs1 : (Ty.tuple [e]).isStructureFree T = true := by simp [he]
  have hnf : ∀ t ∈ [e], t.isFn = false := by simpa using ofSorted_notFn h1
  replace h : s.code _ = .ok (t, c) := congrArg Except.ok (pure_ok.1 h)
  refine ⟨f.app_exact hf hc1 hnf _ _ (rels1 he hargs1 hrc) h, fun hc => ?_⟩
  have hfn := f.code_fn hf hc1
  have hb := hfn _ _ (rels1 he hargs1 hrc) t c h hc
  erw [Ty.up_fn _ Ty.bool _ hargs1 rfl] at hb
  have hb' := (rel_bool _ _).1 hb
  simp only [Holds, hb', Val.toBool]
  generalize f.fn (x, ()) = y
  rcases y with _ | _ | e <;> rfl

theorem pred2T_encode {e : Ty} (he : e.isStructureFree T = true) (f : Fun T (Ty.fn [e, e] Ty.bool))
    {s : HandlerDef L [e, e] Ty.bool} {c1 : Term .bool} (hf : f.code L = .ok (s.code, c1)) (hc1 : Holds M c1) (x y : e.den0 T)
    {tr ev : Term (L.sort e)} (hx : RelV (T := T) L e (Ty.up e he x) (tr.denote M))
    (hy : RelV (T := T) L e (Ty.up e he y) (ev.denote M))
    {t c : Term .bool} {heT : e.termCoded = true} (h : pred2T heT s tr ev = .ok (t, c)) :
    (Holds M c ↔ f.appFits L.count (x, y, ())) ∧ (Holds M c → (Holds M t ↔ Ty.toBool (f.fn (x, y, ())) = true)) := by
  have h1 : Code.ofSorted? (L := L) e tr = some (Code.ofSorted e tr heT) := Code.ofSorted?_some
  have hrt : Smt.Rel M L e (Ty.up e he x) (Code.ofSorted e tr heT) := (rel_ofSorted _).2 hx
  have hre : Smt.Rel M L e (Ty.up e he y) (Code.ofSorted e ev heT) := (rel_ofSorted _).2 hy
  have hargs : (Ty.tuple [e, e]).isStructureFree T = true := by simp [he]
  have hnf : ∀ t ∈ [e, e], t.isFn = false := by simpa using ofSorted_notFn h1
  replace h : s.code _ = .ok (t, c) := congrArg Except.ok (pure_ok.1 h)
  refine ⟨f.app_exact hf hc1 hnf _ _ (rels2 he he hargs hrt hre) h, fun hc => ?_⟩
  have hfn := f.code_fn hf hc1
  have hb := hfn _ _ (rels2 he he hargs hrt hre) t c h hc
  erw [Ty.up_fn _ Ty.bool _ hargs rfl] at hb
  have hb' := (rel_bool _ _).1 hb
  simp only [Holds, hb', Val.toBool]
  generalize f.fn (x, y, ()) = y
  rcases y with _ | _ | e <;> rfl

def PredExact (M : SolverModel) (L : Layout) (v : ServiceV T) (pred : Term (L.sort v.event) → Except EncodeGap (Term .bool × Term .bool))
    (p : v.event.den0 T → Bool) (F : v.event.den0 T → Prop) : Prop :=
  ∀ a t c, pred a = .ok (t, c) → ∀ ev, RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree ev) (a.denote M) →
    (Holds M c ↔ F ev) ∧ (Holds M c → (Holds M t ↔ p ev = true))

theorem slotHitsT_iff {pred : Term (L.sort v.event) → Except EncodeGap (Term .bool × Term .bool)} {p : v.event.den0 T → Bool}
    {F : v.event.den0 T → Prop} (hp : PredExact M L v pred p F) : (S : List (Slot [L.sort v.event])) → (sv : List (Bool × List Val)) →
    (evs : List (v.event.den0 T)) → SlotsDen M S sv → Holds2 (EBag (T := T) L v.event) (evs.map (Ty.up _ v.event_isStructureFree)) sv → ∀ {h c : Term .bool},
    slotHitsT pred S = .ok (h, c) → (Holds M c ↔ ∀ ev ∈ evs, F ev) ∧ (Holds M c → (Holds M h ↔ ∃ ev ∈ evs, p ev = true))
  | [], [], evs, _, he, h, c, henc => by
    cases pure_ok.1 henc
    have : evs = [] := by
      cases evs with
      | nil => rfl
      | cons _ _ => simp [Holds2, occupied, Forall2] at he
    subst this
    simp [tt, ff, Holds, Term.denote, Val.toBool]
  | (f, a, ()) :: S, (b, vs) :: sv, evs, ⟨hf, hx, hS⟩, he, h, c, henc => by
    change f.denote M = .bool b at hf
    change [a.denote M] = vs at hx
    obtain ⟨⟨t, c1⟩, h1, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨h', k⟩, h2, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    have hfb : Holds M f ↔ b = true := by simp [Holds, hf, Val.toBool]
    simp only [holds_or, holds_andT, holds_not, hfb]
    cases b with
    | false =>
      have ih := slotHitsT_iff hp S sv evs hS (by simpa [Holds2, occupied] using he) h2
      simpa using ih
    | true =>
      simp only [Holds2, occupied, ite_true, List.filterMap_cons] at he
      match evs, he with
      | ev :: evs', ⟨⟨z, hz, hr⟩, he'⟩ =>
        have ih := slotHitsT_iff hp S sv evs' hS he' h2
        subst hx
        simp only [List.cons.injEq, and_true] at hz
        subst hz
        have e1 := hp a t c1 h1 ev hr
        simp only [true_and, not_true_eq_false, false_or, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
        rw [e1.1, ih.1]
        refine ⟨Iff.rfl, fun ⟨hc, hk⟩ => ?_⟩
        rw [e1.2 ((e1.1).2 hc), ih.2 ((ih.1).2 hk)]

theorem events_nil {lf : LayoutFacts v} [Runnable v] {hc : v.caller.isStructureFree T = true} {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind}
    {s : State v} {x : Input v} (hx : inp.decode M L hc = some x) (hrel : out.Rel M L lf s x (step v s x))
    (hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f)) (h : ∀ fo, out.finish? = some fo → ¬ Holds M out.reached) :
    (step v s x).events = [] := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨fo, hfo, hre⟩ := (rel_end hx hrel hno).2 (.inl hne)
  exact h fo hfo hre

theorem kindHitsT_iff {lf : LayoutFacts v} [Runnable v] {pred : Term (L.sort v.event) → Except EncodeGap (Term .bool × Term .bool)} {p : v.event.den0 T → Bool}
    {F : v.event.den0 T → Prop} (hp : PredExact M L v pred p F) {hc : v.caller.isStructureFree T = true}
    {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind} {s : State v} {x : Input v} (hx : inp.decode M L hc = some x)
    (hrel : out.Rel M L lf s x (step v s x)) (hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f))
    {h c : Term .bool}
    (henc : kindHitsT pred out = .ok (h, c)) :
    (Holds M c ↔ ∀ ev ∈ (step v s x).events, F ev) ∧
      (Holds M c → (Holds M h ↔ ∃ ev ∈ (step v s x).events, p ev = true)) := by
  unfold kindHitsT at henc
  split at henc
  · rename_i fo hfo
    obtain ⟨⟨h', c'⟩, h1, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    simp only [holds_or, holds_not, holds_andT]
    by_cases hre : Holds M out.reached
    · obtain ⟨s0, a, hae, -, hf⟩ := (rel_end hx hrel hno).1 fo hfo hre
      obtain ⟨evs, hevs, sv, hS, h2⟩ := finished_events hf hno
      rw [hevs, hae, List.nil_append]
      have e := slotHitsT_iff hp fo.events sv evs hS h2 h1
      simpa [hre] using e
    · have hnil := events_nil hx hrel hno fun fo' hfo' => by rw [hfo] at hfo'; cases hfo'; exact hre
      rw [hnil]
      simp [hre]
  · cases pure_ok.1 henc
    have hnil := events_nil hx hrel hno fun fo' hfo' => by rename_i hn; rw [hn] at hfo'; cases hfo'
    rw [hnil]
    simp [tt, ff, Holds, Term.denote, Val.toBool]

theorem kindTimelyT_iff {lf : LayoutFacts v} {hc : v.caller.isStructureFree T = true} {S : SymState L v} {s : State v}
    (hR : StateRel M L lf S s) {inp : SymInput L v lf n} {x : Input v} (hx : inp.decode M L hc = some x)
    {mes : PerMachine (MachineEnv L) v.machines} {t : Term .bool} (henc : kindTimelyT L mes S inp = .ok t) :
    Holds M t ↔ ClockFits L s x ∧ Step.timelyAt s x = true := by
  cases inp with
  | clock a =>
    obtain ⟨k, rfl, ha⟩ := decode_clock hx
    obtain ⟨⟨tmss, ct⟩, h0, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    have hst : (Term.share (.add S.now a)).denote M = .int (s.now + k) := by
      simp only [Term.denote_share, Term.denote, hR.now, ha, Val.toInt]; rfl
    have ET := timersAll_encode s.data hR.data v.machines mes S.machines s.machines hR.machines h0
    show Holds M (andT ct (timelyT S.now (.share (.add S.now a))
        (lateAll L v.machines mes tmss (.share (.add S.now a))))) ↔
      timersFit L.count s.data s.machines ∧ Step.timely s (s.now + k) = true
    rw [holds_andT, ET.1]
    exact and_congr_right fun htf => timelyT_holds hR hst h0 (ET.1.2 htf)
  | timer j key =>
    obtain ⟨_, rfl, -⟩ := decode_timer hx; cases pure_ok.1 henc
    exact iff_of_true holds_tt ⟨trivial, rfl⟩
  | command i a b =>
    obtain ⟨_, _, rfl, -⟩ := decode_command hx; cases pure_ok.1 henc
    exact iff_of_true holds_tt ⟨trivial, rfl⟩
  | query i a b =>
    obtain ⟨_, _, rfl, -⟩ := decode_query hx; cases pure_ok.1 henc
    exact iff_of_true holds_tt ⟨trivial, rfl⟩
  | event i a =>
    obtain ⟨_, rfl, -⟩ := decode_event hx; cases pure_ok.1 henc
    exact iff_of_true holds_tt ⟨trivial, rfl⟩
  | response k j to w =>
    obtain ⟨_, _, _, rfl, -⟩ := decode_response hx; cases pure_ok.1 henc
    exact iff_of_true holds_tt ⟨trivial, rfl⟩
  | unmatched t' to w =>
    obtain ⟨_, _, _, rfl, -⟩ := decode_response hx; cases pure_ok.1 henc
    exact iff_of_true holds_tt ⟨trivial, rfl⟩

section
variable {deadline : DeadlineV T Nat v.data v.event} {fa : HandlerDef L [v.event] Ty.bool}
  {fq : HandlerDef L [v.event, v.event] Ty.bool} {ca cq : Term .bool}
  (ha : deadline.after.code L = .ok (fa.code, ca)) (hq : deadline.then_.code L = .ok (fq.code, cq)) (hca : Holds M ca)
  (hcq : Holds M cq)

include hq hcq in
theorem ansT_exact {tv : v.event.den0 T} {tr : Term (L.sort v.event)}
    (hr : RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree tv) (tr.denote M))
    {heT : v.event.termCoded = true} :
    PredExact M L v (pred2T heT fq tr) (fun ev => Ty.toBool (deadline.then_.fn (tv, ev, ())))
      (fun ev => deadline.then_.appFits L.count (tv, ev, ())) :=
  fun _ _ _ h ev hr' => pred2T_encode v.event_isStructureFree deadline.then_ hq hcq tv ev hr hr' h

end

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {v : ServiceV T} {n : Nat}

theorem predT_sound {e : Ty} (f : HandlerDef L [e] Ty.bool) (ev : Term (L.sort e)) {heT : e.termCoded = true} :
    Sound tb (fun _ => True) (predT heT f ev) :=
  trivial

theorem pred2T_sound {e : Ty} (f : HandlerDef L [e, e] Ty.bool) {heT : e.termCoded = true} (tr ev : Term (L.sort e)) :
    Sound tb (fun _ => True) (pred2T heT f tr ev) :=
  trivial

variable {pred : Term (L.sort v.event) → Except EncodeGap (Term .bool × Term .bool)} (hp : ∀ ev, Sound tb (fun _ => True) (pred ev))
include hp

theorem slotHitsT_sound : (S : List (Slot [L.sort v.event])) → Sound tb (fun _ => True) (slotHitsT pred S)
  | [] => trivial
  | (_, x, ()) :: S => sound_bind (hp x) fun _ _ => sound_bind (slotHitsT_sound S) fun _ _ => trivial

theorem kindHitsT_sound {lf : LayoutFacts v} {k : StepKind} (out : StepOut L v lf k) : Sound tb (fun _ => True) (kindHitsT pred out) := by
  unfold kindHitsT
  split
  · exact sound_bind (slotHitsT_sound hp _) fun _ _ => trivial
  · trivial

end

theorem kindTimelyT_sound {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}
    {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}
    (hm : ∀ m ∈ v.machines, MachineGot tb L m ∧ MachineCodes tb L P ds H m) (mes : PerMachine (MachineEnv L) v.machines)
    (S : SymState L v) : (inp : SymInput L v lf n) → Sound tb (fun _ => True) (kindTimelyT L mes S inp)
  | .clock _ => sound_bind (timersAll_sound _ hm mes _ _) fun _ _ => trivial
  | .command .. | .query .. | .response .. | .unmatched .. | .event .. | .timer .. => trivial


section
variable {L : Layout} {M : SolverModel} {v : ServiceV T} {P : List (AnySite T)}

theorem optionInt_view {dopt n1 : Nat} (h1 : L.find? (Ty.option (.point .ms)) = some (dopt, n1))
    (hd : (Ty.option (.point .ms)).isStructureFree T = true) (o : (Ty.option (.point .ms)).den0 T) {ot : Term (.dt dopt)}
    (ho : RelV (T := T) L _ (Ty.up _ hd o) (ot.denote M)) :
    (Term.is dopt 0 ot).denote M = .bool (Step.optionInt o).isSome ∧
      ∀ dl, Step.optionInt o = some dl → (Term.sel (s := .int) dopt 0 0 ot).denote M = .int dl := by
  have h1t : (Ty.tuple [.point .ms]).isStructureFree T = true := by simp
  obtain ⟨d', n', hf', hra⟩ := (RelWith_adt L).1 ho
  obtain rfl := find_det hf' h1
  erw [Ty.up_adt, Adt.toAlts_ofAlts] at hra
  match o with
  | .inl (dl, ()) =>
    erw [Ty.upAlts_inl ⟨"Some", [⟨none, .point .ms⟩]⟩ [⟨"None", []⟩] _ h1t] at hra
    obtain ⟨vals, hv, hvals⟩ := hra
    erw [Ty.up_tuple _ _ _ rfl rfl] at hvals
    obtain ⟨v0, _, rfl, hv0, rfl⟩ := hvals
    have hv0 : v0 = .int dl := (RelWith_point (D := Dsl.val T) (u := .ms) L).1 hv0
    subst hv0
    refine ⟨by simp [Term.denote, hv, Step.optionInt]; rfl, fun dl' h => ?_⟩
    simp only [Step.optionInt] at h
    cases h
    simp [Term.denote, hv]
  | .inr (.inl ()) =>
    erw [Ty.upAlts_inr ⟨"Some", [⟨none, .point .ms⟩]⟩ [⟨"None", []⟩] _ (by simp),
      Ty.upAlts_inl ⟨"None", []⟩ [] _ rfl] at hra
    obtain ⟨vals, hv, -⟩ := hra
    exact ⟨by simp [Term.denote, hv, Step.optionInt], fun _ h => nomatch h⟩
  | .inr (.inr x) => nomatch x

theorem deadlineT_encode (deadline : DeadlineV T Nat v.data v.event) {fd : HandlerDef L [v.data, v.event] (Ty.option (.point .ms))}
    {cd : Term .bool} (hfd : deadline.at_.code L = .ok (fd.code, cd)) (hcd : Holds M cd) (dat : v.data.den0 T)
    (tr : v.event.den0 T) {rt : Term (L.sort v.data)} {et : Term (L.sort v.event)}
    (hr : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (rt.denote M))
    (he : RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree tr) (et.denote M)) {has : Term .bool} {d : Term .int} {c : Term .bool}
    {O : Found L (Ty.option (.point .ms))} {tys : TermTys v} (h : deadlineT L tys O fd rt et = .ok (has, d, c)) :
    (Holds M c ↔ deadline.at_.appFits L.count (dat, tr, ())) ∧
      (Holds M c → (Holds M has ↔ (deadline.dueTime dat tr).isSome) ∧
        ∀ dl, deadline.dueTime dat tr = some dl → d.denote M = .int dl) := by
  rcases h3 : fd.call (Code.ofSorted v.data rt tys.data, Code.ofSorted v.event et tys.event, ()) with ⟨o, c'⟩
  unfold deadlineT at h
  rw [h3] at h
  cases pure_ok.1 h
  replace h3 : fd.code _ = .ok (o, c) := congrArg Except.ok h3
  have h1 : Code.ofSorted? (L := L) v.data rt = some (Code.ofSorted v.data rt tys.data) :=
    Code.ofSorted?_some
  have h2 : Code.ofSorted? (L := L) v.event et = some (Code.ofSorted v.event et tys.event) := Code.ofSorted?_some
  have hrc : Smt.Rel M L _ (Ty.up _ v.data_isStructureFree dat) _ := (rel_ofSorted (x := rt) (h := tys.data) _).2 hr
  have hec : Smt.Rel M L _ (Ty.up _ v.event_isStructureFree tr) _ := (rel_ofSorted (x := et) (h := tys.event) _).2 he
  have hargs : (Ty.tuple [v.data, v.event]).isStructureFree T = true := by
    simp [v.data_isStructureFree, v.event_isStructureFree]
  have hnf : ∀ t ∈ [v.data, v.event], t.isFn = false := by
    simp [ofSorted_notFn h1, ofSorted_notFn h2]
  refine ⟨deadline.at_.app_exact hfd hcd hnf _ _ (rels2 v.data_isStructureFree v.event_isStructureFree hargs hrc hec) h3, fun hc => ?_⟩
  have hod : (Ty.option (.point .ms)).isStructureFree T = true := by simp [Ty.option]
  have hb := deadline.at_.code_fn hfd hcd _ _ (rels2 v.data_isStructureFree v.event_isStructureFree hargs hrc hec) o c h3 hc
  erw [Ty.up_fn _ (Ty.option (.point .ms)) _ hargs hod] at hb
  have hot : RelV (T := T) L (Ty.point .ms).option ((Ty.point TimeUnit.ms).option.up hod (deadline.at_.fn (dat, tr, ()))) ((O.view o).denote M) := by
    erw [Found.denote_view]; exact (rel_sorted (h := rfl) _).1 hb
  obtain ⟨his, hsel⟩ := optionInt_view O.h hod _ hot
  refine ⟨?_, fun dl hdl => hsel dl hdl⟩
  simp only [Holds, his, Val.toBool, DeadlineV.dueTime]

theorem rel_leaf {lf : LayoutFacts v} {n : Nat} {hc : v.caller.isStructureFree T = true} {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind}
    {s : State v} {x : Input v} {r : Stepped v} (hR : StateRel M L lf (SymState.vars (L := L) 0) s)
    (hx : inp.decode M L hc = some x) (hrel : out.Rel M L lf s x r) :
    (r.state.data = s.data ∧ r.state.now = s.now ∧ r.outcome ≠ .accepted) ∨
    ∃ fo, out.finish? = some fo ∧ Holds M out.reached ∧ ∃ s0 a, s0.data = s.data ∧ s0.now = s.now ∧
      (inp.nowAfter (SymState.vars (L := L) 0)).denote M = .int a.state.now ∧ Finished M L lf fo s0 a r := by
  cases inp with
  | command i sc si =>
    obtain ⟨caller, payload, rfl, -, -⟩ := decode_command hx
    cases out with
    | command o =>
      simp only [StepOut.Rel, CommandOut.Rel] at hrel
      split at hrel
      · rename_i hcall
        split at hrel
        · subst hrel; exact .inl ⟨rfl, rfl, nofun⟩
        · rename_i hr
          split at hrel
          · rename_i hok
            split at hrel
            · subst hrel; exact .inl ⟨rfl, rfl, nofun⟩
            · rename_i he
              refine .inr ⟨_, rfl, ?_, _, _, by rfl, by rfl, by exact hR.now, hrel⟩
              simp only [StepOut.reached, holds_andT]
              exact ⟨hcall, (holds_allT_rules _).2 hr, hok, (holds_allT_rules _).2 he⟩
          · obtain ⟨h, j, hj, -⟩ := hrel; exact .inl ⟨by rw [h], by rw [h], by rw [hj]; nofun⟩
      · subst hrel; exact .inl ⟨rfl, rfl, nofun⟩
  | query i sc si =>
    obtain ⟨caller, payload, rfl, -, -⟩ := decode_query hx
    cases out with
    | query o =>
      obtain ⟨h, hq⟩ := hrel
      exact .inl ⟨by rw [h], by rw [h], fun hacc => by rw [hacc] at hq; exact hq.elim⟩
  | response k j to w =>
    obtain ⟨-, to, value, rfl, -, -⟩ := decode_response hx
    cases out with
    | response o =>
      simp only [StepOut.Rel, ResponseOut.Rel] at hrel
      split at hrel
      · rename_i hr; exact .inr ⟨_, rfl, hr, _, _, by rfl, by rfl, by exact hR.now, hrel⟩
      · subst hrel; exact .inl ⟨rfl, rfl, nofun⟩
  | unmatched t to w =>
    obtain ⟨-, to, value, rfl, -, -⟩ := decode_response hx
    cases out with
    | unmatched _ => simp only [StepOut.Rel] at hrel; subst hrel; exact .inl ⟨rfl, rfl, nofun⟩
  | event i w =>
    obtain ⟨value, rfl, -⟩ := decode_event hx
    cases out with
    | event o => exact .inr ⟨_, rfl, holds_tt, _, _, by rfl, by rfl, by exact hR.now, hrel.2⟩
  | clock w =>
    obtain ⟨k, rfl, ha⟩ := decode_clock hx
    have hw : (Term.share (.add (SymState.vars (L := L) (v := v) 0).now w)).denote M =
        .int (s.now + k) := by
      simp only [Term.denote_share, Term.denote, hR.now, ha, Val.toInt]; rfl
    cases out with
    | clock o =>
      simp only [StepOut.Rel, ClockOut.Rel] at hrel
      split at hrel
      · rename_i hti
        split at hrel
        · rename_i hfd
          refine .inr ⟨_, rfl, ?_, _, _, by rfl, by rfl, by exact hw, hrel⟩
          simp only [StepOut.reached, ClockOut.taken, holds_andT]
          exact ⟨hti, hfd⟩
        · subst hrel; exact .inl ⟨rfl, rfl, nofun⟩
      · subst hrel; exact .inl ⟨rfl, rfl, nofun⟩
  | timer j key =>
    obtain ⟨_, rfl, -⟩ := decode_timer hx
    cases out with
    | clock o =>
      simp only [StepOut.Rel, ClockOut.Rel] at hrel
      split at hrel
      · rename_i hti
        split at hrel
        · rename_i hfd
          refine .inr ⟨_, rfl, ?_, _, _, by rfl, by rfl, by exact hR.now, hrel⟩
          simp only [StepOut.reached, ClockOut.taken, holds_andT]
          exact ⟨hti, hfd⟩
        · subst hrel; exact .inl ⟨rfl, rfl, nofun⟩
      · subst hrel; exact .inl ⟨rfl, rfl, nofun⟩

theorem accepted_end {lf : LayoutFacts v} [Runnable v] {n : Nat} {hc : v.caller.isStructureFree T = true} {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind}
    {s : State v} {x : Input v} (hR : StateRel M L lf (SymState.vars (L := L) 0) s) (hx : inp.decode M L hc = some x)
    (hrel : out.Rel M L lf s x (step v s x)) (hacc : (step v s x).outcome = .accepted) :
    ∃ fo, out.finish? = some fo ∧ Holds M (acceptedT out) ∧
      RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree (step v s x).state.data) (fo.settle.terms.done.data.denote M) ∧
      (inp.nowAfter (SymState.vars (L := L) 0)).denote M = .int (step v s x).state.now ∧
      instFitsAt L.count v.machines (step v s x).state.data := by
  rcases rel_leaf hR hx hrel with ⟨-, -, hn⟩ | ⟨fo, hfo, hre, s0, a, -, -, hnow, hF, hm⟩
  · exact absurd hacc hn
  generalize step v s x = r at hacc hm
  revert hm
  cases hfa : fo.settle.fault? M with
  | some f => intro hm; simp only at hm; rw [hm] at hacc; cases hacc
  | none =>
    intro hm
    simp only at hm
    revert hm
    cases hb : (brokenIn M fo.invariants).map (InvariantRule.mk none) ++ checksBroken M v.machines fo.checks with
    | cons _ _ => intro hm; simp only at hm; rw [hm] at hacc; cases hacc
    | nil =>
      intro hm
      obtain ⟨e, he⟩ := hm
      obtain ⟨hb1, hb2⟩ := List.append_eq_nil_iff.1 hb
      rw [List.map_eq_nil_iff] at hb1
      have hft : fo.settle.faultT.denote M = .bool false := by rw [hF, hfa]; rfl
      refine ⟨fo, hfo, ?_, by rw [he.result]; exact he.data, by rw [he.result]; exact hnow,
        by rw [he.result]; exact he.fits⟩
      simp only [acceptedT, hfo, holds_andT, holds_not]
      exact ⟨hre, by simp [Holds, hft, Val.toBool], (holds_allT_rules _).2 hb1, instHold_of_nil _ _ hb2⟩

theorem rel_quiet {lf : LayoutFacts v} [Runnable v] {n : Nat} {hc : v.caller.isStructureFree T = true} {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind}
    {s : State v} {x : Input v} (hR : StateRel M L lf (SymState.vars (L := L) 0) s) (hx : inp.decode M L hc = some x)
    (hrel : out.Rel M L lf s x (step v s x)) (hna : (step v s x).outcome ≠ .accepted) :
    (step v s x).state.data = s.data ∧ (step v s x).state.now = s.now := by
  generalize step v s x = r at hrel hna
  rcases rel_leaf hR hx hrel with ⟨h1, h2, -⟩ | ⟨fo, -, -, s0, a, h1, h2, -, -, hm⟩
  · exact ⟨h1, h2⟩
  split at hm
  · subst hm; exact ⟨h1, h2⟩
  · split at hm
    · subst hm; exact ⟨h1, h2⟩
    · obtain ⟨e, he⟩ := hm; rw [he.result] at hna; exact absurd rfl hna

theorem holds_le_of {a b : Term .int} {x y : Int} (ha : a.denote M = .int x) (hb : b.denote M = .int y) :
    Holds M (.le a b) ↔ x ≤ y := by
  simp [Holds, Term.denote, ha, hb, Val.toInt, Val.toBool]

theorem holds_lt_of {a b : Term .int} {x y : Int} (ha : a.denote M = .int x) (hb : b.denote M = .int y) :
    Holds M (.lt a b) ↔ x < y := by
  simp [Holds, Term.denote, ha, hb, Val.toInt, Val.toBool]

theorem clockFits_of [Runnable v] {s : State v} {x : Input v} (hst : stepFits L.count L.written s x)
    (hacc : (step v s x).outcome = .accepted) : ClockFits L s x := by
  cases x with
  | clock advance => exact hst.1.1
  | _ => trivial

def DeadlineFits [Runnable v] (L : Layout) (deadline : DeadlineV T Nat v.data v.event) (s : State v) (x : Input v)
    (tr : v.event.den0 T) : Prop :=
  (deadline.after.fits L.count).1 ∧ (deadline.then_.fits L.count).1 ∧ (deadline.at_.fits L.count).1 ∧
    ((step v s x).outcome = .accepted →
      (∀ ev ∈ (step v s x).events, deadline.after.appFits L.count (ev, ()) ∧
        (∀ ev' ∈ (step v s x).events, deadline.then_.appFits L.count (ev, ev', ())) ∧
        deadline.at_.appFits L.count ((step v s x).state.data, ev, ())) ∧
      deadline.at_.appFits L.count (s.data, tr, ()) ∧
      (∀ ev ∈ (step v s x).events, deadline.then_.appFits L.count (tr, ev, ())) ∧
      deadline.at_.appFits L.count ((step v s x).state.data, tr, ()))

theorem goal_exact {lf : LayoutFacts v} [Runnable v] {deadline : DeadlineV T Nat v.data v.event} {fa : HandlerDef L [v.event] Ty.bool}
    {fq : HandlerDef L [v.event, v.event] Ty.bool} {fd : HandlerDef L [v.data, v.event] (Ty.option (.point .ms))}
    {ca cq cd : Term .bool} (hfa : deadline.after.code L = .ok (fa.code, ca)) (hfq : deadline.then_.code L = .ok (fq.code, cq))
    (hfd : deadline.at_.code L = .ok (fd.code, cd)) (hca : Holds M ca) (hcq : Holds M cq) (hcd : Holds M cd)
    {hc : v.caller.isStructureFree T = true} {n : Nat} {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind} {fo : FinishOut L v lf}
    {s : State v} {x : Input v} (hR : StateRel M L lf (SymState.vars (L := L) 0) s)
    (hx : inp.decode M L hc = some x) (hrel : out.Rel M L lf s x (step v s x))
    (hacc : (step v s x).outcome = .accepted)
    (hdata' : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree (step v s x).state.data) (fo.settle.terms.done.data.denote M))
    (hnow' : (inp.nowAfter (SymState.vars (L := L) 0)).denote M = .int (step v s x).state.now)
    {tr : v.event.den0 T} {trT : Term (L.sort v.event)} (htrRel : RelV (T := T) L v.event (Ty.up _ v.event_isStructureFree tr) (trT.denote M))
    {opens co has : Term .bool} {d : Term .int} {c1 an can has' : Term .bool} {d' : Term .int} {c2 : Term .bool}
    {O : Found L (Ty.option (.point .ms))} {tys : TermTys v}
    (e1 : kindHitsT (lateOpenAt L fa fq fd (deadline.within : Int) tys O out fo.settle.terms.done.data
      (inp.nowAfter (SymState.vars (L := L) 0))) out = .ok (opens, co))
    (e2 : deadlineT L tys O fd (SymState.vars (L := L) (v := v) 0).data trT = .ok (has, d, c1))
    (e3 : kindHitsT (pred2T tys.event fq trT) out = .ok (an, can))
    (e4 : deadlineT L tys O fd fo.settle.terms.done.data trT = .ok (has', d', c2)) :
    (Holds M co ↔ ∀ ev ∈ (step v s x).events, deadline.after.appFits L.count (ev, ()) ∧
        (∀ ev' ∈ (step v s x).events, deadline.then_.appFits L.count (ev, ev', ())) ∧
        deadline.at_.appFits L.count ((step v s x).state.data, ev, ())) ∧
      (Holds M co → (Holds M opens ↔ ∃ ev ∈ (step v s x).events, (deadline.opens ev && !deadline.meets ev (step v s x).moment &&
        !(match deadline.dueTime (step v s x).state.data ev with
          | some dl => decide (dl ≤ (step v s x).state.now + (deadline.within : Int))
          | none => false)) = true)) ∧
      (Holds M c1 ↔ deadline.at_.appFits L.count (s.data, tr, ())) ∧
      (Holds M c1 → (Holds M has ↔ (deadline.dueTime s.data tr).isSome) ∧
        ∀ dl, deadline.dueTime s.data tr = some dl → d.denote M = .int dl) ∧
      (Holds M can ↔ ∀ ev ∈ (step v s x).events, deadline.then_.appFits L.count (tr, ev, ())) ∧
      (Holds M can → (Holds M an ↔ deadline.meets tr (step v s x).moment = true)) ∧
      (Holds M c2 ↔ deadline.at_.appFits L.count ((step v s x).state.data, tr, ())) ∧
      (Holds M c2 → (Holds M has' ↔ (deadline.dueTime (step v s x).state.data tr).isSome) ∧
        ∀ dl, deadline.dueTime (step v s x).state.data tr = some dl → d'.denote M = .int dl) := by
  have hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f) := fun f h => by rw [hacc] at h; cases h
  have hp : PredExact M L v (lateOpenAt L fa fq fd (deadline.within : Int) tys O out fo.settle.terms.done.data
      (inp.nowAfter (SymState.vars (L := L) 0)))
      (fun ev => deadline.opens ev && !deadline.meets ev (step v s x).moment &&
        !(match deadline.dueTime (step v s x).state.data ev with
          | some dl => decide (dl ≤ (step v s x).state.now + (deadline.within : Int))
          | none => false))
      (fun ev => deadline.after.appFits L.count (ev, ()) ∧ (∀ ev' ∈ (step v s x).events, deadline.then_.appFits L.count (ev, ev', ())) ∧
        deadline.at_.appFits L.count ((step v s x).state.data, ev, ())) := by
    intro ev' t c' henc ev hr
    obtain ⟨⟨o, co'⟩, f1, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨an', can'⟩, f2, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨hs, dl, cd'⟩, f3, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    have x1 := predT_encode v.event_isStructureFree deadline.after hfa hca ev hr f1
    have x2 := kindHitsT_iff (ansT_exact hfq hcq hr) hx hrel hno f2
    have x3 := deadlineT_encode deadline hfd hcd (step v s x).state.data ev hdata' hr f3
    simp only [holds_andT]
    refine ⟨by rw [x1.1, x2.1, x3.1], fun ⟨k1, k2, k3⟩ => ?_⟩
    have hans : deadline.meets ev (step v s x).moment = true ↔
        ∃ ev'' ∈ (step v s x).events, Ty.toBool (deadline.then_.fn (ev, ev'', ())) = true := by
      simp [DeadlineV.meets, Stepped.moment, List.any_eq_true]
    obtain ⟨x3a, x3b⟩ := x3.2 k3
    rw [x1.2 k1, holds_not, x2.2 k2, holds_not, holds_andT, x3a, ← hans]
    change (deadline.opens ev = true ∧ ¬ deadline.meets ev (step v s x).moment = true ∧ ¬ (_ ∧ _)) ↔ _
    cases hdl : deadline.dueTime (step v s x).state.data ev with
    | none => cases deadline.opens ev <;> cases deadline.meets ev (step v s x).moment <;> simp
    | some dv =>
      have hle := holds_le_of (M := M) (x3b dv hdl)
        (show (Term.add (inp.nowAfter (SymState.vars (L := L) 0)) (.int (deadline.within : Int))).denote M =
          .int ((step v s x).state.now + (deadline.within : Int)) by simp [Term.denote, hnow', Val.toInt])
      rw [hle]
      cases deadline.opens ev <;> cases deadline.meets ev (step v s x).moment <;> simp
  have eO := kindHitsT_iff hp hx hrel hno e1
  have y1 := deadlineT_encode deadline hfd hcd s.data tr hR.data htrRel e2
  have y2 := kindHitsT_iff (ansT_exact hfq hcq htrRel) hx hrel hno e3
  have y3 := deadlineT_encode deadline hfd hcd (step v s x).state.data tr hdata' htrRel e4
  have hans : deadline.meets tr (step v s x).moment = true ↔
      ∃ ev ∈ (step v s x).events, Ty.toBool (deadline.then_.fn (tr, ev, ())) = true := by
    simp [DeadlineV.meets, Stepped.moment, List.any_eq_true]
  exact ⟨eO.1, eO.2, y1.1, y1.2, y2.1, fun h => by rw [hans]; exact y2.2 h, y3.1, y3.2⟩

theorem step_keeps {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) {coded : StateCoded L lf}
    {deadline : DeadlineV T Nat v.data v.event} {dc : DeadlineCode L senv.tys.data senv.tys.event deadline}
    {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind} {bq tq : TypedScript}
    (ha : stepAsk L P v senv coded inp = .ok a) (hq : deadlineQuestions L senv deadline dc inp a = .ok (bq, tq))
    (hunT : ∃ c ∈ tq.script.asserts, ¬ Holds M c)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) 0).decode M L lf = some s)
    (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s) (hheld : Step.invariants s = [])
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : ∀ t, encodeStep L P v senv (SymState.vars (L := L) 0) inp = .ok t → Holds M t.out.case)
    (hsb : L.written.state s = true) (hxb : L.written.input x = true)
    (hb : (∃ c ∈ a.bound.script.asserts, ¬ Holds M c) ∨ StepFits L P v s x) (htime : Step.timelyAt s x = true)
    {tr : v.event.den0 T} (htr : decodeV (T := T) L v.event (M.vars (trigVar inp)) = some (Ty.up _ v.event_isStructureFree tr))
    (hunB : (∃ c ∈ bq.script.asserts, ¬ Holds M c) ∨ DeadlineFits L deadline s x tr) :
    ∀ p ∈ deadline.breaks s x tr, p.waiting = true ∧ ¬ instFitsAt L.count v.machines s.data := by
  have hR := decode_state hS
  obtain ⟨hside, hheldH, hcond, hrel⟩ := stepAsk_step chk senv ha hS hinv hsupp hkeys hheld hx hcase hsb hxb hb
  have hst : stepFits L.count L.written s x := by
    obtain ⟨hcodes, hsites⟩ := stepAsk_side ha hside
    exact ((step_encode chk senv hR hinv hx ((stepAsk_ok ha).step)).2 hcodes hsites (hcase _ ((stepAsk_ok ha).step))).1.1 hcond
  obtain ⟨fa, hfa, hq⟩ := bind_ok.1 hq
  obtain ⟨fq, hfq, hq⟩ := bind_ok.1 hq
  obtain ⟨fd, hfd, hq⟩ := bind_ok.1 hq
  rw [dc.after.2] at hfa
  rw [dc.then_.2] at hfq
  rw [dc.at_.2] at hfd
  replace hfa := Closure.define_code _ hfa
  replace hfq := Closure.define_code _ hfq
  replace hfd := Closure.define_code _ hfd
  generalize fa.fits = ca at hfa hq
  generalize fq.fits = cq at hfq hq
  generalize fd.fits = cd at hfd hq
  obtain ⟨twf, htwf, hq⟩ := bind_ok.1 hq
  obtain ⟨srt, -, hq⟩ := bind_ok.1 hq
  obtain ⟨tm, htm, hq⟩ := bind_ok.1 hq
  obtain ⟨⟨gOpen, gKeep, c⟩, hg, hq⟩ := bind_ok.1 hq
  obtain ⟨fits, hfits, hq⟩ := bind_ok.1 hq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_ok.1 hq)
  have htrRel : RelV L v.event (Ty.up _ v.event_isStructureFree tr) ((Term.var (s := L.sort v.event) (trigVar inp)).denote M) :=
    decode_rel _ _ _ (by simpa [Term.denote] using htr)
  have own : ∀ goal, (∃ c ∈ ((a.ask goal).addVar v.event srt twf).script.asserts, ¬ Holds M c) → ¬ Holds M goal := by
    intro goal ⟨c', hc', hna⟩ hgH
    have hctx := stepAsk_context chk senv ha hS hsupp hkeys hx hcase hsb hxb [a.side, a.held, a.t.cond, goal]
    simp only [TypedScript.addVar, TypedScript.script, StepAsk.ask, StepAsk.script, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with (hc' | rfl) | rfl | rfl | rfl | rfl
    · exact hna (hctx c' hc')
    · exact hna (wfT_of_decodeV (need_ok.1 htwf) (by simpa [Term.denote] using htr))
    · exact hna hside
    · exact hna hheldH
    · exact hna hcond
    · exact hna hgH
  have hgT := own _ hunT
  by_cases hacc : (step v s x).outcome = .accepted
  · obtain ⟨fo, hfo, hacT, hdata', hnow', -⟩ := accepted_end hR hx hrel hacc
    have htmH : Holds M tm := (kindTimelyT_iff hR hx htm).2 ⟨clockFits_of hst hacc, htime⟩
    simp only [deadlineGoalT, hfo] at hg
    obtain ⟨⟨opens, co⟩, e1, hg⟩ := bind_ok.1 hg
    obtain ⟨⟨has, d, c1⟩, e2, hg⟩ := bind_ok.1 hg
    obtain ⟨⟨an, can⟩, e3, hg⟩ := bind_ok.1 hg
    obtain ⟨⟨has', d', c2⟩, e4, hg⟩ := bind_ok.1 hg
    cases pure_ok.1 hg
    have hcodes : Holds M ca ∧ Holds M cq ∧ Holds M cd := by
      rcases hunB with hunB | ⟨h1, h2, h3, -⟩
      · have hn := own _ hunB
        simp only [holds_andT, holds_or, holds_not] at hn
        exact Classical.byContradiction fun h => hn ⟨htmH, .inl h⟩
      · exact ⟨(deadline.after.code_exact hfa).1.2 h1, (deadline.then_.code_exact hfq).1.2 h2,
          (deadline.at_.code_exact hfd).1.2 h3⟩
    obtain ⟨hca, hcq, hcd⟩ := hcodes
    obtain ⟨xO, xO', x1, x1', x2, x2', x3, x3'⟩ :=
      goal_exact hfa hfq hfd hca hcq hcd hR hx hrel hacc hdata' hnow' htrRel e1 e2 e3 e4
    have hcc : Holds M co ∧ Holds M c1 ∧ Holds M can ∧ Holds M c2 := by
      rcases hunB with hunB | ⟨-, -, -, hf⟩
      · have hn := own _ hunB
        simp only [holds_andT, holds_or, holds_not] at hn
        exact Classical.byContradiction fun h => hn ⟨htmH, .inr ⟨hacT, h⟩⟩
      · obtain ⟨f1, f2, f3, f4⟩ := hf hacc
        exact ⟨xO.2 f1, x1.2 f2, x2.2 f3, x3.2 f4⟩
    obtain ⟨hco, hc1, hcan, hc2⟩ := hcc
    simp only [holds_andT] at hgT
    have hnG := fun h => hgT ⟨htmH, ⟨hca, hcq, hcd⟩, ⟨hco, hc1, hcan, hc2⟩, h⟩
    rw [holds_or] at hnG
    have hnOpen := fun h => hnG (.inl h)
    have hnKeep := fun h => hnG (.inr h)
    simp only [holds_andT] at hnOpen hnKeep
    intro p hp
    simp only [DeadlineV.breaks, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨hp, hb⟩ := hp
    rcases hp with rfl | rfl | rfl
    · exfalso
      have hnp : ¬ ∃ ev ∈ (step v s x).events, _ := fun h => hnOpen ⟨hacT, (xO' hco).2 h⟩
      obtain ⟨ev, hev, hb⟩ := List.any_eq_true.1 hb
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
      obtain ⟨⟨hop, han⟩, hl⟩ := hb
      cases hdl : deadline.dueTime (step v s x).state.data ev with
      | none => exact hnp ⟨ev, hev, by simp [hop, han, hdl]⟩
      | some dl =>
        rw [hdl] at hl
        exact hnp ⟨ev, hev, by simp [hop, han, hdl]; simpa using hl⟩
    all_goals refine ⟨rfl, fun hfitS => ?_⟩
    all_goals
      obtain ⟨dv, hdv⟩ : ∃ dv, deadline.dueTime s.data tr = some dv := by
        revert hb; simp only [DeadlineV.broken]; cases deadline.dueTime s.data tr <;> simp
      have hfitsH : Holds M fits := (instFitsT_exact v.data_isStructureFree s.data hR.data v.machines senv.machines hfits).2 hfitS
      have hnK := fun h => hnKeep ⟨hfitsH, hacT, h⟩
      have hhas : Holds M has := (x1' hc1).1.2 (by simp [hdv])
      have hdD := (x1' hc1).2 dv hdv
      simp only [holds_or, holds_andT, holds_not] at hnK
      obtain ⟨hnMoved, hnPast⟩ := not_or.1 hnK
      simp only [DeadlineV.broken, hdv] at hb
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
      obtain ⟨han, hb⟩ := hb
      have hanF : ¬ Holds M an := fun h => by rw [x2' hcan] at h; rw [han] at h; cases h
      have hk := Classical.not_not.1 fun h => hnMoved ⟨hhas, hanF, h⟩
      obtain ⟨hhas', hle⟩ := hk
      obtain ⟨dv', hdv'⟩ := Option.isSome_iff_exists.1 ((x3' hc2).1.1 hhas')
      have := (holds_le_of ((x3' hc2).2 dv' hdv') hdD).1 hle
      rw [hdv'] at hb
      simp at hb
      omega
    · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hb
      apply hb
      cases inp with
      | clock w =>
        obtain ⟨k, rfl, ha⟩ := decode_clock hx
        have hw : (Term.share (.add (SymState.vars (L := L) (v := v) 0).now w)).denote M =
            .int (s.now + k) := by
          simp only [Term.denote_share, Term.denote, hR.now, ha, Val.toInt]; rfl
        have hnow := hnow'
        simp only [SymInput.nowAfter] at hnow
        rw [hw] at hnow
        injection hnow with h
        rw [← h]
        by_cases hkeep : s.now + (k : Int) = s.now
        · exact .inr hkeep
        refine .inl (Int.not_lt.1 fun hlt => hnPast ?_)
        simp only [SymInput.nowAfter, holds_andT, holds_not, holds_lt_of hdD hw, holds_eq_of hw hR.now]
        exact ⟨hhas, hlt, hkeep⟩
      | _ =>
        refine .inr ?_
        have := hnow'; simp only [SymInput.nowAfter] at this; rw [hR.now] at this; injection this with h; exact h.symm
  · obtain ⟨hdata, hnow⟩ := rel_quiet hR hx hrel hacc
    rw [deadline.breaks_quiet tr (Step.step_quiet hacc).1 hdata hnow]
    simp

def DeadlineObligation {lf : LayoutFacts v} (L : Layout) (P : List (AnySite T)) (senv : ServiceEnv L P v lf)
    (coded : StateCoded L lf)
    (deadline : DeadlineV T Nat v.data v.event) (inp : SymInput L v lf senv.nT) : Prop :=
  ∃ a bq tq, stepAsk L P v senv coded inp = .ok a ∧ deadlineQuestions L senv deadline (.of L senv.tys.data senv.tys.event deadline) inp a = .ok (bq, tq) ∧ Unsat L lf.table tq

def DeadlineBoundUnsat {lf : LayoutFacts v} (L : Layout) (P : List (AnySite T)) (senv : ServiceEnv L P v lf)
    (coded : StateCoded L lf)
    (deadline : DeadlineV T Nat v.data v.event) (inp : SymInput L v lf senv.nT) : Prop :=
  ∃ a bq tq, stepAsk L P v senv coded inp = .ok a ∧ deadlineQuestions L senv deadline (.of L senv.tys.data senv.tys.event deadline) inp a = .ok (bq, tq) ∧ Unsat L lf.table bq

theorem deadlineQuestions_facts {lf : LayoutFacts v} {senv : ServiceEnv L P v lf} {coded : StateCoded L lf}
    {deadline : DeadlineV T Nat v.data v.event} {dc : DeadlineCode L senv.tys.data senv.tys.event deadline}
    {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind} {bq tq : TypedScript}
    (ha : stepAsk L P v senv coded inp = .ok a) (hq : deadlineQuestions L senv deadline dc inp a = .ok (bq, tq)) :
    ∀ q ∈ [bq, tq], q.tys = stateTys v ++ inp.tys ++ [v.event] ∧ L.datatypes? lf.table = some q.datatypes ∧
      q.tys.mapM L.sort? = some q.vars := by
  obtain ⟨_, -, hq⟩ := bind_ok.1 hq
  obtain ⟨_, -, hq⟩ := bind_ok.1 hq
  obtain ⟨_, -, hq⟩ := bind_ok.1 hq
  obtain ⟨twf, -, hq⟩ := bind_ok.1 hq
  obtain ⟨srt, hsrt, hq⟩ := bind_ok.1 hq
  obtain ⟨_, -, hq⟩ := bind_ok.1 hq
  obtain ⟨_, -, hq⟩ := bind_ok.1 hq
  obtain ⟨_, -, hq⟩ := bind_ok.1 hq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_ok.1 hq)
  have one : ∀ X, ((a.script X).addVar v.event srt twf).tys = stateTys v ++ inp.tys ++ [v.event] ∧
      L.datatypes? lf.table = some ((a.script X).addVar v.event srt twf).datatypes ∧
      ((a.script X).addVar v.event srt twf).tys.mapM L.sort? = some ((a.script X).addVar v.event srt twf).vars := by
    intro X
    refine ⟨by simp [TypedScript.addVar, StepAsk.script, (stepAsk_ok ha).tys], (stepAsk_ok ha).dts, ?_⟩
    simp only [TypedScript.addVar, StepAsk.script, List.mapM_append, (stepAsk_ok ha).vars, List.mapM_cons, List.mapM_nil, need_ok.1 hsrt]
    rfl
  intro q hq'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with rfl | rfl
  · exact one _
  · exact one _

theorem deadline_sorts {lf : LayoutFacts v} (hL : SortedLayout L lf.table) {senv : ServiceEnv L P v lf} {coded : StateCoded L lf}
    {deadline : DeadlineV T Nat v.data v.event} {dc : DeadlineCode L senv.tys.data senv.tys.event deadline}
    {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind} {bq tq : TypedScript}
    (ha : stepAsk L P v senv coded inp = .ok a) (hq : deadlineQuestions L senv deadline dc inp a = .ok (bq, tq)) (hc : v.caller.isStructureFree T = true)
    (hin : inp ∈ stepInputs v lf senv.nT (stateWidth v)) : ∀ q ∈ [bq, tq], SortsInhabited L lf.table q.tys := by
  intro q hq'
  obtain ⟨htys, hdts, hvars⟩ := deadlineQuestions_facts ha hq q hq'
  refine sorts_inhabited hL hdts hvars fun t ht => .inl ?_
  rw [htys] at ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (ht | ht) | rfl
  · exact stateTys_isStructureFree lf t ht
  · exact lf.isStructureFree_push (stepInputs_within hin t ht) (stepInputs_isStructureFree hc hin t ht)
  · exact lf.isStructureFree_push lf.tys.event v.event_isStructureFree

theorem layoutSorted_prefix {lf : LayoutFacts v} {tys more : List Ty} {vs : List SmtSort} (hv : (tys ++ more).mapM L.sort? = some vs)
    (h : LayoutSorted L lf.table (tys ++ more) M) : LayoutSorted L lf.table tys M :=
  layoutSorted_of (fun dts hd => (h dts vs hd hv).2) fun n t ht dts σ hd hs =>
    (h dts vs hd hv).1 n σ (by
      rw [mapM_getElem? hv n, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ht).1, ht]; exact hs)

theorem state_keeps_fixed {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) {coded : StateCoded L lf}
    {deadline : DeadlineV T Nat v.data v.event}
    {s : State v} {x : Input v}
    (hl : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.OfKind s x →
      DeadlineObligation L P senv coded deadline inp)
    (hfix : s.front x = s) (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hheld : Step.invariants s = [])
    (hkeys : Step.KeysOk s) (hW : Within L lf s) (hxb : L.written.input x = true)
    (hx : (inputVals L chk.callerStructureFree x).isSome ∨
      step v s x = ⟨s, .halted (.notEnabled .unmatched), [], []⟩)
    (hfit : StepFits L P v s x ∨ ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v),
      inp.OfKind s x → BoundObligation L P v senv coded False inp)
    (hrf : (∀ tr, (embedV (T := T) L v.event (Ty.up _ v.event_isStructureFree tr)).isSome → DeadlineFits L deadline s x tr) ∨
      ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.OfKind s x →
        DeadlineBoundUnsat L P senv coded deadline inp) :
    deadline.Keeps (instFitsAt L.count v.machines) (fun tr => (embedV (T := T) L v.event (Ty.up _ v.event_isStructureFree tr)).isSome)
      s x := by
  have hevE : v.event.embeddable T = true := (stateTysOk_iff.1 chk.stateTysOk).2.2.2.1.1
  have quiet : (step v s x).outcome ≠ .accepted → (step v s x).state.data = s.data →
      (step v s x).state.now = s.now →
      deadline.Keeps (instFitsAt L.count v.machines) (fun tr => (embedV (T := T) L v.event (Ty.up _ v.event_isStructureFree tr)).isSome)
        s x := fun hna hdata hnow => by
    have hq := (Step.step_quiet hna).1
    refine ⟨fun ev hev => (by rw [hq] at hev; cases hev), fun tr _ => by
      rw [deadline.breaks_quiet tr hq hdata hnow]; simp, fun h => ?_⟩
    rw [hdata]
    rcases h with h | h
    · exact h
    · exact absurd hq h
  by_cases htime : Step.timelyAt s x = true
  case neg =>
    obtain ⟨why, hw⟩ := Step.step_untimely (Bool.eq_false_iff.2 htime)
    exact quiet (by rw [hw]; simp) (by rw [hw]) (by rw [hw])
  by_cases hxs : (inputVals L chk.callerStructureFree x).isSome
  case neg =>
    have hu := hx.resolve_left hxs
    exact quiet (by rw [hu]; simp) (by rw [hu]) (by rw [hu])
  obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 hxs
  have bnd : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.OfKind s x →
      ∀ (a : StepAsk L v lf inp.stepKind) (M : SolverModel) (more : List Ty)
      (vs : List SmtSort), stepAsk L P v senv coded inp = .ok a →
      (stateTys v ++ inp.tys ++ more).mapM L.sort? = some vs →
      (∀ j (h : j < (stateTys v ++ inp.tys ++ more).length),
        Sorted L lf.table (stateTys v ++ inp.tys ++ more)[j] (M.vars j)) →
      LayoutSorted L lf.table (stateTys v ++ inp.tys ++ more) M →
      (∃ c ∈ a.bound.script.asserts, ¬ Holds M c) ∨ StepFits L P v s x := by
    intro inp hmem hcv a M more vs ha hvs hM hsel
    rcases hfit with hfit | hbu
    · exact .inr hfit
    · obtain ⟨b, hb, hun⟩ := hbu inp hmem hcv
      rw [ha] at hb; cases hb
      have hu := hun.resolve_right id
      refine .inl (hu.noModel_at ((stepAsk_ok ha).tys) ((stepAsk_ok ha).dts) ((stepAsk_ok ha).vars) M
        (fun n h => varSorted_of_sorted (by
          have := hM n (by simp at h ⊢; omega)
          rwa [List.getElem_append_left (by simpa [(stepAsk_ok ha).tys] using h)] at this))
        (layoutSorted_prefix hvs hsel))
  have trig : ∀ (tr : v.event.den0 T) (tw : Val), embedV (T := T) L v.event (Ty.up _ v.event_isStructureFree tr) = some tw →
      ∀ p ∈ deadline.breaks s x tr, p.waiting = true ∧ ¬ instFitsAt L.count v.machines s.data := by
    intro tr tw htw
    rcases covered_front_with chk senv hkeys hW x hivs [v.event] [tw] ⟨sorted_of_embed htw, trivial⟩
        ⟨embedV_inTypeSort htw, trivial⟩ (by simp [v.event_isStructureFree]) (by simp [lf.tys.event]) with
      ⟨inp, hmem, hcv, hcw⟩ | ⟨-, -, hst, halt⟩
    · rw [hfix] at hcv hcw
      obtain ⟨hc, M, hM, hsel, hS, hxd, hcase, hext⟩ := hcw
      obtain ⟨a, bq, tq, ha, hq, hu⟩ := hl inp hmem hcv
      obtain ⟨ht, hd, hv⟩ := deadlineQuestions_facts ha hq tq (by simp)
      have hun := hu.noModel_at ht hd hv M (fun n h => varSorted_of_sorted (hM n h)) hsel
      have hvar : M.vars (trigVar inp) = tw := by simpa [trigVar] using hext 0 (by simp)
      have hunB : (∃ c ∈ bq.script.asserts, ¬ Holds M c) ∨ DeadlineFits L deadline s x tr := by
        rcases hrf with hf | hbu
        · exact .inr (hf tr (by rw [htw]; rfl))
        · obtain ⟨a', bq', tq', ha', hq', hu'⟩ := hbu inp hmem hcv
          obtain rfl : a = a' := Except.ok.inj (ha.symm.trans ha')
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hq.symm.trans hq'))
          obtain ⟨hbt, hbd, hbv⟩ := deadlineQuestions_facts ha hq bq (by simp)
          exact .inl (hu'.noModel_at hbt hbd hbv M (fun n h => varSorted_of_sorted (hM n h)) hsel)
      exact step_keeps chk senv ha hq hun hS hinv hsupp hkeys hheld hxd hcase hW.2 hxb
        (bnd inp hmem hcv a M [v.event] tq.vars ha (by rw [← ht]; exact hv) hM hsel) htime
        (by rw [hvar]; exact decode_embed _ _ _ htw) hunB
    · have hna : (step v s x).outcome ≠ .accepted := by
        rcases halt with ⟨i, c, y, rfl⟩ | ⟨w, h⟩
        · exact by obtain ⟨hl, -, hs⟩ := Step.query_done s i c y; rw [hs]; exact nofun
        · rw [h]; simp
      rw [deadline.breaks_quiet tr (Step.step_quiet hna).1 (by rw [hst]) (by rw [hst])]
      simp
  rcases covered_front chk senv hkeys hW x hivs with ⟨inp, hmem, hcv, hcw⟩ | ⟨-, -, hst, halt⟩
  · rw [hfix] at hcv hcw
    obtain ⟨hc, M, hM, hsel, hS, hxd, hcase, -⟩ := hcw
    simp only [List.append_nil] at hM hsel
    obtain ⟨a, -, -, ha, -, -⟩ := hl inp hmem hcv
    have hb : (∃ c ∈ a.bound.script.asserts, ¬ Holds M c) ∨ StepFits L P v s x := by
      obtain ⟨vs, hvs⟩ : ∃ vs, (stateTys v ++ inp.tys ++ []).mapM L.sort? = some vs :=
        ⟨_, by simpa [(stepAsk_ok ha).tys] using (stepAsk_ok ha).vars⟩
      exact bnd inp hmem hcv a M [] vs ha hvs (by simpa using hM) (by simpa using hsel)
    obtain ⟨-, -, -, hrel⟩ := stepAsk_step chk senv ha hS hinv hsupp hkeys hheld hxd hcase hW.2 hxb hb
    have hR := decode_state hS
    by_cases hacc : (step v s x).outcome = .accepted
    · have hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f) := fun f h => by rw [hacc] at h; cases h
      obtain ⟨fo, hfo, -, -, -, hfitpost⟩ := accepted_end hR hxd hrel hacc
      obtain ⟨_, _, hre, -, hF⟩ := (rel_end hxd hrel hno).1 fo hfo (by
        have := (accepted_end hR hxd hrel hacc); obtain ⟨fo', hfo', hacT, -⟩ := this
        rw [hfo] at hfo'; cases hfo'; simp only [acceptedT, hfo, holds_andT] at hacT; exact hacT.1)
      have hevs : ∀ ev ∈ (step v s x).events, (embedV (T := T) L v.event (Ty.up _ v.event_isStructureFree ev)).isSome := by
        obtain ⟨evs, hevs, sv, hSd, h2⟩ := finished_events hF hno
        rw [hevs, hre, List.nil_append]
        intro ev hev
        obtain ⟨_, -, z, rfl, hz⟩ := forall2_mem_left h2 _ (List.mem_map_of_mem hev)
        exact embed_of_relV _ hevE _ _ hz
      refine ⟨hevs, fun tr hG => ?_, fun _ => hfitpost⟩
      obtain ⟨tw, htw⟩ := Option.isSome_iff_exists.1 hG
      exact trig tr tw htw
    · obtain ⟨hdata, hnow⟩ := rel_quiet hR hxd hrel hacc
      exact quiet hacc hdata hnow
  · have hna : (step v s x).outcome ≠ .accepted := by
      rcases halt with ⟨i, c, y, rfl⟩ | ⟨w, h⟩
      · exact by obtain ⟨hl, -, hs⟩ := Step.query_done s i c y; rw [hs]; exact nofun
      · rw [h]; simp
    exact quiet hna (by rw [hst]) (by rw [hst])

theorem deadlineFits_front [Runnable v] {deadline : DeadlineV T Nat v.data v.event} {s : State v} {x : Input v} {tr : v.event.den0 T} :
    DeadlineFits L deadline (s.front x) x tr ↔ DeadlineFits L deadline s x tr := by
  obtain ⟨ho, hev, -, -⟩ := Step.step_front s x
  obtain ⟨hdata, -⟩ := Step.step_front_state s x
  obtain ⟨hr, -⟩ := Step.front_fields s x
  simp only [DeadlineFits, ho, hev, hdata, hr]

theorem keeps_front [Runnable v] {deadline : DeadlineV T Nat v.data v.event} {F : v.data.den0 T → Prop} {G : v.event.den0 T → Prop}
    {s : State v} {x : Input v} : deadline.Keeps F G (s.front x) x ↔ deadline.Keeps F G s x := by
  obtain ⟨-, hev, -, -⟩ := Step.step_front s x
  obtain ⟨hdata, hnow⟩ := Step.step_front_state s x
  obtain ⟨hr, -, hn, -, -⟩ := Step.front_fields s x
  have hb : ∀ tr, deadline.breaks (s.front x) x tr = deadline.breaks s x tr := fun tr => by
    have : deadline.broken (s.front x) x tr = deadline.broken s x tr := funext fun p => by
      cases p <;> simp only [DeadlineV.broken, Stepped.moment, hev, hdata, hnow, hr, hn]
    simp only [DeadlineV.breaks, this]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [hev] at h1; simp only [hb, hr] at h2; rw [hr, hev, hdata] at h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    rw [← hev] at h1; simp only [← hb, ← hr] at h2; rw [← hr, ← hev, ← hdata] at h3
    exact ⟨h1, h2, h3⟩

theorem state_keeps {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) {coded : StateCoded L lf}
    {deadline : DeadlineV T Nat v.data v.event}
    {s : State v} {x : Input v}
    (hl : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.OfKind (s.front x) x →
      DeadlineObligation L P senv coded deadline inp)
    (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hheld : Step.invariants s = [])
    (hkeys : Step.KeysOk s) (hW : Within L lf s) (hxb : L.written.input x = true)
    (hx : (inputVals L chk.callerStructureFree x).isSome ∨
      step v s x = ⟨s, .halted (.notEnabled .unmatched), [], []⟩)
    (hfit : StepFits L P v s x ∨ ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v),
      inp.OfKind (s.front x) x → BoundObligation L P v senv coded False inp)
    (hrf : (∀ tr, (embedV (T := T) L v.event (Ty.up _ v.event_isStructureFree tr)).isSome → DeadlineFits L deadline s x tr) ∨
      ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), inp.OfKind (s.front x) x →
        DeadlineBoundUnsat L P senv coded deadline inp) :
    deadline.Keeps (instFitsAt L.count v.machines) (fun tr => (embedV (T := T) L v.event (Ty.up _ v.event_isStructureFree tr)).isSome)
      s x := by
  obtain ⟨hr, hm, -⟩ := Step.front_fields s x
  refine keeps_front.1 (state_keeps_fixed chk senv hl (Step.front_front s x) (Step.front_inv hinv x)
    (Step.front_supp hsupp x) (by rw [Step.front_invariants]; exact hheld) (Step.KeysOk.congr hkeys hm hr)
    (within_front hW x) hxb (hx.imp_right fun h => Step.step_notEnabled (by
      rw [(Step.step_front s x).1, h])) (hfit.imp_left stepFits_front.2)
    (hrf.imp_left fun h tr htr => deadlineFits_front.2 (h tr htr)))

def DeadlineScope {lf : LayoutFacts v} [Runnable v] (L : Layout) (P : List (AnySite T)) (senv : ServiceEnv L P v lf) (coded : StateCoded L lf) (hc : v.caller.isStructureFree T = true)
    (deadline : DeadlineV T Nat v.data v.event) (s : State v) (x : Input v) : Prop :=
  Within L lf s ∧ L.written.input x = true ∧
    ((inputVals L hc x).isSome ∨ step v s x = ⟨s, .halted (.notEnabled .unmatched), [], []⟩) ∧
    (StepFits L P v s x ∨ ∀ inp ∈ proveInputs v lf senv.nT
    (stateWidth v), BoundObligation L P v senv coded False inp) ∧
    ((∀ tr, (embedV (T := T) L v.event (Ty.up _ v.event_isStructureFree tr)).isSome → DeadlineFits L deadline s x tr) ∨
      ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), DeadlineBoundUnsat L P senv coded deadline inp)

theorem eachStep_keeps {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L P v lf)
    {coded : StateCoded L lf}
    {deadline : DeadlineV T Nat v.data v.event}
    (hl : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), DeadlineObligation L P senv coded deadline inp) :
    (xs : List (Input v)) → (s : State v) → Step.PendingInv P s → Step.StateBelowCounter s → Step.invariants s = [] →
    Step.KeysOk s → Step.ValidRun s xs →
    Step.EachStep (DeadlineScope L P senv coded chk.callerStructureFree deadline) s xs →
    Step.EachStep (deadline.Keeps (instFitsAt L.count v.machines)
      (fun tr => (embedV (T := T) L v.event (Ty.up _ v.event_isStructureFree tr)).isSome)) s xs
  | [], _, _, _, _, _, _, _ => trivial
  | x :: xs, s, hinv, hsupp, hheld, hkeys, ⟨hx, hxs⟩, ⟨⟨hW, hxb, hin, hfit, hrf⟩, hsc⟩ =>
    ⟨state_keeps chk senv (fun inp hm _ => hl inp hm) hinv hsupp hheld hkeys hW hxb hin
      (hfit.imp_right fun h inp hm _ => h inp hm) (hrf.imp_right fun h inp hm _ => h inp hm),
      eachStep_keeps chk he senv hl xs _ (step_inv chk.sites chk.reach s hinv x) (Step.step_supp he hsupp x hx)
        (step_invariants s x hheld) (step_keys s hkeys x) hxs hsc⟩

theorem deadline_scoped {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L P v lf)
    {coded : StateCoded L lf}
    {deadline : DeadlineV T Nat v.data v.event}
    (hl : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), DeadlineObligation L P senv coded deadline inp)
    (hinit : Step.invariants (Step.State.init v) = []) (xs : List (Input v))
    (hvalid : Step.ValidRun (Step.State.init v) xs)
    (hscope : Step.EachStep (DeadlineScope L P senv coded chk.callerStructureFree deadline) (Step.State.init v) xs) :
    ¬ deadline.Violated ((run v (Step.State.init v) xs).2.map Stepped.moment) := by
  have hord : ∀ m ∈ v.machines, m.key.comparable T = true := fun m hm => chk.keyComparable m hm
  exact not_violated deadline _ _ xs _ (eachStep_keeps chk he senv hl xs _ Step.init_inv (Step.init_supp he) hinit
    (Step.init_keys hord chk.idle) hvalid hscope)

theorem scope_of_bounds {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L P v lf)
    {coded : StateCoded L lf}
    {deadline : DeadlineV T Nat v.data v.event} (hin : inputsFit L lf = true)
    (hb : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), BoundObligation L P v senv coded False inp)
    (hrb : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), DeadlineBoundUnsat L P senv coded deadline inp) :
    (xs : List (Input v)) → (s : State v) → Step.PendingInv P s → Step.StateBelowCounter s → Step.invariants s = [] →
    Step.KeysOk s → Within L lf s → Step.ValidRun s xs → (∀ y ∈ xs, L.written.input y = true) →
    Step.EachStep (DeadlineScope L P senv coded chk.callerStructureFree deadline) s xs
  | [], _, _, _, _, _, _, _, _ => trivial
  | x :: xs, s, hinv, hsupp, hheld, hkeys, hW, ⟨hx, hxs⟩, hib =>
    have hxb := hib x List.mem_cons_self
    ⟨⟨hW, hxb, inputs_fit chk hin hW x hxb, .inr hb, .inr hrb⟩,
      scope_of_bounds chk he senv hin hb hrb xs _ (step_inv chk.sites chk.reach s hinv x) (Step.step_supp he hsupp x hx)
        (step_invariants s x hheld) (step_keys s hkeys x) (within_step chk senv hin hb hinv hsupp hheld hkeys hW x hxb)
        hxs fun y hy => hib y (List.mem_cons_of_mem _ hy)⟩

theorem deadline_holds {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L P v lf)
    {coded : StateCoded L lf}
    {deadline : DeadlineV T Nat v.data v.event}
    (hl : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), DeadlineObligation L P senv coded deadline inp)
    (hrb : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), DeadlineBoundUnsat L P senv coded deadline inp)
    (hb : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), BoundObligation L P v senv coded False inp)
    (hinit : Step.invariants (Step.State.init v) = []) (h0 : initFits L lf = true) (hin : inputsFit L lf = true)
    (xs : List (Input v)) (hvalid : Step.ValidRun (Step.State.init v) xs) (hib : ∀ y ∈ xs, L.written.input y = true) :
    ¬ deadline.Violated ((run v (Step.State.init v) xs).2.map Stepped.moment) := by
  have hord : ∀ m ∈ v.machines, m.key.comparable T = true := fun m hm => chk.keyComparable m hm
  exact not_violated deadline _ _ xs _ (eachStep_keeps chk he senv hl xs _ Step.init_inv (Step.init_supp he) hinit
    (Step.init_keys hord chk.idle) hvalid (scope_of_bounds chk he senv hin hb hrb xs _ Step.init_inv
      (Step.init_supp he) hinit (Step.init_keys hord chk.idle) (within_init h0) hvalid hib))

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {v : ServiceV T}

theorem deadlineT_sound {O : Found L (Ty.option (.point .ms))} (fd : HandlerDef L [v.data, v.event] (Ty.option (.point .ms)))
    (data : Term (L.sort v.data)) (tr : Term (L.sort v.event)) {tys : TermTys v} :
    Sound tb (fun _ => True) (deadlineT L tys O fd data tr) :=
  trivial

end

theorem deadlineQuestions_ofService (c : CheckedSpec T) {v : ServiceV T} {lf : LayoutFacts v} {bnd : BoundsV T Nat v.data} (hv : v ∈ c.spec.services)
    {deadline : DeadlineV T Nat v.data v.event} (hr : deadline ∈ v.deadlines)
    (senv : ServiceEnv (Layout.ofService lf bnd) c.P v lf) {dc : DeadlineCode (Layout.ofService lf bnd) senv.tys.data senv.tys.event deadline} {n : Nat}
    (inp : SymInput (Layout.ofService lf bnd) v lf n) (a : StepAsk (Layout.ofService lf bnd) v lf inp.stepKind) :
    Sound T.layoutSize (fun _ => True) (deadlineQuestions (Layout.ofService lf bnd) senv deadline dc inp a) := by
  have h := serviceGot_ofService (bnd := bnd) hv lf
  have chk := c.checked v hv
  have hev := avail_of_got h.event
  have hdata := avail_of_got h.data
  have hopt : Avail T.layoutSize (Layout.ofService lf bnd) T (Ty.option (.point .ms)) :=
    avail_use v (useTys_within_spec hv) (by simp [useTys])
  obtain ⟨-, -, -, ⟨hee, hep⟩, -⟩ := stateTysOk_iff.1 chk.stateTysOk
  have hreach := chk.reach.deadlines deadline hr
  have hroot := root_deadline hr
  unfold deadlineQuestions
  rw [dc.after.2, dc.then_.2, dc.at_.2]
  have hev1 : ∀ u ∈ [v.event], Avail T.layoutSize (Layout.ofService lf bnd) T u := by simpa using hev
  refine sound_bind (Closure.define_sound (Fun.code_ofService c hv _ hreach.after hroot.1) hev1 avail_bool) fun fa _ => ?_
  refine sound_bind (Closure.define_sound (Fun.code_ofService c hv _ hreach.then_ hroot.2.1) (by simpa using hev) avail_bool)
    fun fq _ => ?_
  refine sound_bind (Closure.define_sound (Fun.code_ofService c hv _ hreach.at_ hroot.2.2) (by simpa using ⟨hdata, hev⟩) hopt)
    fun fd _ => ?_
  refine sound_bind (sound_lacksType hev fun hh _ => atomsT_isSome (W := .wf) _ hh hee (fun _ => hep) _) fun _ _ => ?_
  refine sound_bind (sound_sort? hev) fun _ _ => ?_
  refine sound_bind (kindTimelyT_sound h.machines senv.machines _ inp) fun _ _ => ?_
  refine sound_bind (p := fun _ => True) ?_ fun _ _ => ?_
  · unfold deadlineGoalT
    split
    · trivial
    · refine sound_bind (kindHitsT_sound (pred := lateOpenAt _ fa fq fd _ _ _ _ _ _) (fun ev =>
        sound_bind (predT_sound fa ev) fun _ _ =>
          sound_bind (kindHitsT_sound (pred2T_sound fq ev) _) fun _ _ =>
          sound_bind (deadlineT_sound fd _ _) fun _ _ => trivial) _) fun _ _ => ?_
      refine sound_bind (deadlineT_sound fd _ _) fun _ _ => ?_
      refine sound_bind (kindHitsT_sound (pred2T_sound fq _) _) fun _ _ => ?_
      exact sound_bind (deadlineT_sound fd _ _) fun _ _ => trivial
  · exact sound_bind (instFitsT_sound _ h.machines senv.machines _) fun _ _ => trivial

section
variable {L : Layout} {M : SolverModel} {v : ServiceV T} {P : List (AnySite T)}

theorem deadline_decode {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT}
    (hmem : inp ∈ stepInputs v lf senv.nT (stateWidth v)) (hc : v.caller.isStructureFree T = true)
    {deadline : DeadlineV T Nat v.data v.event} {dc : DeadlineCode L senv.tys.data senv.tys.event deadline} {a : StepAsk L v lf inp.stepKind} {bq tq : TypedScript} (ha : stepAsk L P v senv coded inp = .ok a)
    (hq : deadlineQuestions L senv deadline dc inp a = .ok (bq, tq)) (hM : ∀ n (h : n < tq.tys.length), VarSorted L lf.table tq.tys[n] (M.vars n))
    (hctx : ∀ c ∈ tq.context, Holds M c) :
    ∃ s x tr, (SymState.vars (L := L) (v := v) 0).decode M L lf = some s ∧ inp.decode M L hc = some x ∧
      decodeV (T := T) L v.event (M.vars (trigVar inp)) = some tr := by
  obtain ⟨ht, -, -⟩ := deadlineQuestions_facts ha hq tq (by simp)
  obtain ⟨_, -, hq'⟩ := bind_ok.1 hq
  obtain ⟨_, -, hq'⟩ := bind_ok.1 hq'
  obtain ⟨_, -, hq'⟩ := bind_ok.1 hq'
  obtain ⟨twf, htwf, hq'⟩ := bind_ok.1 hq'
  obtain ⟨_, -, hq'⟩ := bind_ok.1 hq'
  obtain ⟨_, -, hq'⟩ := bind_ok.1 hq'
  obtain ⟨_, -, hq'⟩ := bind_ok.1 hq'
  obtain ⟨_, -, hq'⟩ := bind_ok.1 hq'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_ok.1 hq')
  rw [ht] at hM
  have hin := stepInputs_isStructureFree hc hmem
  have hst := sorted_append_left (B := inp.tys ++ [v.event]) (by simpa using hM) (stateTys_isStructureFree lf)
  have hip0 := sorted_append_right (A := stateTys v) (B := inp.tys)
    (fun n h => by
      have h' : n < (stateTys v ++ inp.tys ++ [v.event]).length := by simp at h ⊢; omega
      have := hM n h'
      rwa [List.getElem_append_left h] at this)
    fun t ht => lf.isStructureFree_push (stepInputs_within hmem t ht) (hin t ht)
  have hip : ∀ n (h : n < inp.tys.length), Sorted L T inp.tys[n] (M.vars ((stateTys v).length + n)) := fun n h =>
    (lf.Sorted_push _ (stepInputs_within hmem _ (List.getElem_mem h)) _).1 (hip0 n h)
  have hctx' : ∀ c ∈ (a.script []).context, Holds M c := fun c hc' => hctx c (by
    simp only [TypedScript.addVar, StepAsk.ask, List.mem_append, List.mem_singleton]
    exact .inl hc')
  obtain ⟨iwf, _, hiwf, -, hcx⟩ := (stepAsk_ok ha).context
  obtain ⟨s, hs⟩ := vars_decode 0 lf (stateContext_ok (lf := lf) coded).1 (hctx' (stateContext lf coded).wf (by simp [StepAsk.script, hcx]))
    (stateContext_ok (lf := lf) coded).2.1 (hctx' (stateContext lf coded).below (by simp [StepAsk.script, hcx])) hst
  obtain ⟨x, hx⟩ := SymInput.decode_total hc hin hiwf (hctx' iwf (by simp [StepAsk.script, hcx]))
    (forall2_vars inp.tys inp.terms (stateTys v).length (stepInputs_terms hmem) hip)
  have hev : v.event.isStructureFree lf.table = true :=
    lf.isStructureFree_push lf.tys.event v.event_isStructureFree
  have hsrt : Sorted L T v.event (M.vars (trigVar inp)) := by
    have hlt : trigVar inp < (stateTys v ++ inp.tys ++ [v.event]).length := by simp [trigVar, stateWidth]
    have heq : (stateTys v ++ inp.tys ++ [v.event])[trigVar inp] = v.event := by
      simp [trigVar, stateWidth, List.getElem_append_right]
    have := hM (trigVar inp) hlt
    rw [heq] at this
    exact (lf.Sorted_push _ lf.tys.event _).1 (sorted_of_varSorted hev this)
  obtain ⟨tr, htr⟩ := decode_of_wf (M := M) (need_ok.1 htwf) (by simpa [Term.denote] using hsrt)
    (hctx twf (by simp [TypedScript.addVar]))
  exact ⟨s, x, tr, hs, hx, by simpa [Term.denote] using htr⟩

theorem accepted_of_holds {lf : LayoutFacts v} [Runnable v] {n : Nat} {hc : v.caller.isStructureFree T = true} {inp : SymInput L v lf n} {out : StepOut L v lf inp.stepKind}
    {s : State v} {x : Input v} (hx : inp.decode M L hc = some x) (hrel : out.Rel M L lf s x (step v s x))
    (h : Holds M (acceptedT out)) : (step v s x).outcome = .accepted := by
  unfold acceptedT at h
  split at h
  · rename_i fo hfo
    simp only [holds_andT, holds_not] at h
    obtain ⟨hre, hnf, hinvs, hchk⟩ := h
    obtain ⟨s0, a, -, -, hFT, hm⟩ := rel_finished hx hrel hfo hre
    generalize step v s x = r at hm
    revert hm
    cases hfa : fo.settle.fault? M with
    | some f =>
      rw [hfa] at hFT
      exact absurd (by simp [Holds, hFT, Val.toBool]) hnf
    | none =>
      intro hm
      simp only [(holds_allT_rules _).1 hinvs, nil_of_instHold _ _ hchk, List.map_nil, List.nil_append] at hm
      obtain ⟨e, he⟩ := hm
      rw [he.result]
      rfl
  · simp [Holds, ff, Term.denote, Val.toBool] at h

theorem deadline_cti {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) {coded : StateCoded L lf}
    {deadline : DeadlineV T Nat v.data v.event} {dc : DeadlineCode L senv.tys.data senv.tys.event deadline} {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind} {bq tq : TypedScript}
    (ha : stepAsk L P v senv coded inp = .ok a) (hq : deadlineQuestions L senv deadline dc inp a = .ok (bq, tq))
    (hM : ∀ c ∈ tq.script.asserts, Holds M c)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) 0).decode M L lf = some s)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    {tr : v.event.den0 T} (htr : decodeV (T := T) L v.event (M.vars (trigVar inp)) = some (Ty.up _ v.event_isStructureFree tr)) :
    deadline.breaks s x tr ≠ [] := by
  have hR := decode_state hS
  obtain ⟨fa, hfa, hq⟩ := bind_ok.1 hq
  obtain ⟨fq, hfq, hq⟩ := bind_ok.1 hq
  obtain ⟨fd, hfd, hq⟩ := bind_ok.1 hq
  rw [dc.after.2] at hfa
  rw [dc.then_.2] at hfq
  rw [dc.at_.2] at hfd
  replace hfa := Closure.define_code _ hfa
  replace hfq := Closure.define_code _ hfq
  replace hfd := Closure.define_code _ hfd
  generalize fa.fits = ca at hfa hq
  generalize fq.fits = cq at hfq hq
  generalize fd.fits = cd at hfd hq
  obtain ⟨twf, -, hq⟩ := bind_ok.1 hq
  obtain ⟨srt, -, hq⟩ := bind_ok.1 hq
  obtain ⟨tm, -, hq⟩ := bind_ok.1 hq
  obtain ⟨⟨gOpen, gKeep, c⟩, hg, hq⟩ := bind_ok.1 hq
  obtain ⟨fits, -, hq⟩ := bind_ok.1 hq
  obtain ⟨-, rfl⟩ := Prod.mk.inj (pure_ok.1 hq)
  obtain ⟨-, -, hgoal, hrel⟩ := ask_sound chk senv ha (fun c' hc' => hM c' (by
    simp only [TypedScript.addVar, TypedScript.script, List.mem_append] at hc' ⊢
    rcases hc' with h | h
    · exact .inl (.inl h)
    · exact .inr h)) hS hx
  have htrRel : RelV L v.event (Ty.up _ v.event_isStructureFree tr) ((Term.var (s := L.sort v.event) (trigVar inp)).denote M) :=
    decode_rel _ _ _ (by simpa [Term.denote] using htr)
  simp only [holds_andT] at hgoal
  obtain ⟨-, ⟨hca, hcq, hcd⟩, hcc, hG⟩ := hgoal
  simp only [deadlineGoalT] at hg
  split at hg
  · cases pure_ok.1 hg
    have hff : ¬ Holds M ff := by simp [Holds, ff, Term.denote, Val.toBool]
    simp only [holds_or, holds_andT] at hG
    rcases hG with h | ⟨-, h⟩ <;> exact absurd h hff
  rename_i fo hfo
  obtain ⟨⟨opens, co⟩, e1, hg⟩ := bind_ok.1 hg
  obtain ⟨⟨has, d, c1⟩, e2, hg⟩ := bind_ok.1 hg
  obtain ⟨⟨an, can⟩, e3, hg⟩ := bind_ok.1 hg
  obtain ⟨⟨has', d', c2⟩, e4, hg⟩ := bind_ok.1 hg
  cases pure_ok.1 hg
  simp only [holds_andT] at hcc
  obtain ⟨hco, hc1, hcan, hc2⟩ := hcc
  rw [holds_or] at hG
  have hacT : Holds M (acceptedT a.t.out) := by
    rcases hG with h | h
    · exact ((holds_andT _ _).1 h).1
    · exact ((holds_andT _ _).1 ((holds_andT _ _).1 h).2).1
  have hacc := accepted_of_holds hx hrel hacT
  obtain ⟨fo', hfo', -, hdata', hnow', -⟩ := accepted_end hR hx hrel hacc
  rw [hfo] at hfo'
  cases hfo'
  obtain ⟨-, xO', -, x1', -, x2', -, x3'⟩ :=
    goal_exact hfa hfq hfd hca hcq hcd hR hx hrel hacc hdata' hnow' htrRel e1 e2 e3 e4
  intro hnil
  have hun : ∀ p, deadline.broken s x tr p = false := fun p => by
    simp only [DeadlineV.breaks, List.filter_eq_nil_iff, List.mem_cons, List.not_mem_nil, or_false] at hnil
    cases p <;> simpa using hnil _ (by simp)
  have hlate := hun .opensLate
  have hmoved := hun .movesLater
  have hpast := hun .passes
  simp only [DeadlineV.broken] at hlate hmoved hpast
  rcases hG with h | h
  · obtain ⟨ev, hev, hp⟩ := (xO' hco).1 ((holds_andT _ _).1 h).2
    have hl := List.any_eq_false.1 hlate ev hev
    revert hp hl
    cases deadline.dueTime (step v s x).state.data ev <;> cases deadline.opens ev <;>
      cases deadline.meets ev (step v s x).moment <;> simp
  · simp only [holds_andT] at h
    obtain ⟨-, -, h⟩ := h
    obtain ⟨dv, hdv⟩ : ∃ dv, deadline.dueTime s.data tr = some dv := by
      rcases (holds_or _ _).1 h with h | h
      · exact Option.isSome_iff_exists.1 ((x1' hc1).1.1 ((holds_andT _ _).1 h).1)
      · split at h
        · exact Option.isSome_iff_exists.1 ((x1' hc1).1.1 ((holds_andT _ _).1 h).1)
        · simp [Holds, ff, Term.denote, Val.toBool] at h
    have hdD := (x1' hc1).2 dv hdv
    rcases (holds_or _ _).1 h with h | h
    · simp only [holds_andT, holds_not] at h
      obtain ⟨-, hnan, hnk⟩ := h
      have han : deadline.meets tr (step v s x).moment = false := by
        cases h' : deadline.meets tr (step v s x).moment
        · rfl
        · exact absurd ((x2' hcan).2 h') hnan
      have := hmoved
      rw [hdv] at this
      simp only [han, Bool.not_false, Bool.true_and] at this
      revert this
      cases hdv' : deadline.dueTime (step v s x).state.data tr with
      | none => simp
      | some dv' =>
        simp only [decide_eq_false_iff_not, Int.not_lt]
        intro hle
        exact hnk ⟨(x3' hc2).1.2 (by simp [hdv']), (holds_le_of ((x3' hc2).2 dv' hdv') hdD).2 hle⟩
    · cases inp with
      | clock w =>
        obtain ⟨k, rfl, ha⟩ := decode_clock hx
        have hw : (Term.share (.add (SymState.vars (L := L) (v := v) 0).now w)).denote M =
            .int (s.now + k) := by
          simp only [Term.denote_share, Term.denote, hR.now, ha, Val.toInt]; rfl
        simp only [SymInput.nowAfter, holds_andT, holds_not, holds_lt_of hdD hw, holds_eq_of hw hR.now] at h
        obtain ⟨-, hlt, hne⟩ := h
        have hnow := hnow'
        simp only [SymInput.nowAfter] at hnow
        rw [hw] at hnow
        injection hnow with hn
        have := hpast
        rw [hdv, ← hn] at this
        simp only [Bool.not_eq_false', decide_eq_true_eq] at this
        rcases this with h | h
        · omega
        · exact hne h
      | _ => simp [Holds, ff, Term.denote, Val.toBool] at h

end

end Tazuna.Smt
