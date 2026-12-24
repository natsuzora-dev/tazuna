import Tazuna.Semantics.Deadline
import Tazuna.Semantics.StepShift

/-! A deadline breaks at a step where a related one breaks at a related step of the same times. -/

namespace Tazuna.Ir

section
variable {T T' : Program} {R : ValRen} (hT : Program.Rel T T') {d e : Ty} {x : DeadlineV T Nat d e} {y : DeadlineV T' Nat d e}
  (h : x.Rel R y) {ev : e.den0 T} {ev' : e.den0 T'} (hev : Ty.rel0 R e ev ev')
include hT h hev

theorem DeadlineV.opens_rel : x.opens ev = y.opens ev' :=
  Step.toBool_rel (h.after.app hT (ev, ()) (ev', ()) ⟨hev, trivial⟩)

theorem DeadlineV.meets_rel {m : Moment T e} {m' : Moment T' e} (hm : Forall2 (Ty.rel0 R e) m.events m'.events) :
    x.meets ev m = y.meets ev' m' :=
  forall2_any (fun _ _ hw => Step.toBool_rel (h.then_.app hT (_, _, ()) (_, _, ()) ⟨hev, hw, trivial⟩)) hm

theorem DeadlineV.dueTime_rel {data : d.den0 T} {data' : d.den0 T'} (hd : Ty.rel0 R d data data') :
    Option.Rel (R.point .ms) (x.dueTime data ev) (y.dueTime data' ev') := by
  have := h.at_.app hT (data, ev, ()) (data', ev', ()) ⟨hd, hev, trivial⟩
  unfold DeadlineV.dueTime
  revert this
  generalize x.at_.fn (data, ev, ()) = a
  generalize y.at_.fn (data', ev', ()) = b
  intro this
  match a, b, Ty.relWith_prelude.1 this with
  | .inl (_, ()), .inl (_, ()), ⟨hp, _⟩ => exact .some (Ty.relWith_point.1 hp)
  | .inr (.inl ()), .inr (.inl ()), _ => exact .none

end

section
variable {T T' : Program} {τ : ServiceTys} {b : ServiceBody T (SubscriptionV T String) Nat τ} {b' : ServiceBody T' (SubscriptionV T' String) Nat τ}
  {ds : List (String × ExternalHandle)} {R : Renaming} [Runnable ⟨⟨τ, b⟩, ds⟩] [Runnable ⟨⟨τ, b'⟩, ds⟩]
  {x : DeadlineV T Nat τ.data τ.event} {y : DeadlineV T' Nat τ.data τ.event}

/-- Steps that relate break related deadlines at the same parts. -/
theorem DeadlineV.broken_rel (hT : Program.Rel T T') (h : x.Rel R.ctr y) {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : Step.StateRen R s s')
    {i : Input ⟨⟨τ, b⟩, ds⟩} {i' : Input ⟨⟨τ, b'⟩, ds⟩} (hr : Step.SteppedBut R [] (step _ s i) (step _ s' i')) {tr : τ.event.den0 T} {tr' : τ.event.den0 T'}
    (ht : Ty.rel0 R.ctr τ.event tr tr') (p : DeadlineV.Part) :
    DeadlineV.broken (v := ⟨⟨τ, b⟩, ds⟩) x s i tr p = DeadlineV.broken (v := ⟨⟨τ, b'⟩, ds⟩) y s' i' tr' p := by
  have hn := ValRen.point_ms_eq hs.now
  have hn' := ValRen.point_ms_eq hr.state.now
  have hm {ev ev'} (he : Ty.rel0 R.ctr τ.event ev ev') : x.meets ev (step _ s i).moment = y.meets ev' (step _ s' i').moment :=
    DeadlineV.meets_rel hT h he hr.events
  cases p with
  | opensLate =>
    refine forall2_any (fun ev ev' he => ?_) hr.events
    simp only [DeadlineV.opens_rel hT h he, hm he]
    have := DeadlineV.dueTime_rel hT h he hr.state.data
    revert this
    generalize x.dueTime _ ev = d
    generalize y.dueTime _ ev' = d'
    intro hd
    cases hd with
    | none => rfl
    | some hd =>
      have := ValRen.point_ms_eq hd
      simp only [h.within]
      congr 2
      simp only [eq_iff_iff]; omega
  | movesLater =>
    have h1 := DeadlineV.dueTime_rel hT h ht hs.data
    have h2 := DeadlineV.dueTime_rel hT h ht hr.state.data
    simp only [DeadlineV.broken, hm ht]
    revert h1 h2
    generalize x.dueTime s.data tr = d
    generalize y.dueTime s'.data tr' = d'
    generalize x.dueTime _ tr = e
    generalize y.dueTime _ tr' = e'
    intro h1 h2
    cases h1 with
    | none => rfl
    | some h1 =>
      cases h2 with
      | none => rfl
      | some h2 =>
        have h1 := ValRen.point_ms_eq h1
        have h2 := ValRen.point_ms_eq h2
        dsimp only
        congr 2
        simp only [eq_iff_iff]; omega
  | passes =>
    have h1 := DeadlineV.dueTime_rel hT h ht hs.data
    simp only [DeadlineV.broken]
    revert h1
    generalize x.dueTime s.data tr = d
    generalize y.dueTime s'.data tr' = d'
    intro h1
    cases h1 with
    | none => rfl
    | some h1 =>
      have h1 := ValRen.point_ms_eq h1
      dsimp only
      congr 2
      simp only [Step.Stays, eq_iff_iff]; omega

end

end Tazuna.Ir
