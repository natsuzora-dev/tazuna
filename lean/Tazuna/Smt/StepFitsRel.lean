import Tazuna.Semantics.BoundedRel
import Tazuna.Smt.FitsRel
import Tazuna.Smt.Step

/-! Related steps of two services fit the counts alike, where the second state holds the request a response answers. -/

namespace Tazuna.Ir

theorem forall2_getElem?_rel {α β : Type} {r : α → β → Prop} : {xs : List α} → {ys : List β} → Forall2 r xs ys → (k : Nat) →
    Option.Rel r xs[k]? ys[k]?
  | [], [], _, _ => .none
  | _ :: _, _ :: _, ⟨h, _⟩, 0 => .some h
  | _ :: _, _ :: _, ⟨_, h⟩, k + 1 => by simpa using forall2_getElem?_rel h k
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

open Tazuna.Smt

section
variable {T T' : Program} {R : ValRen} (hT : Program.Rel T T') (S : Ty → Nat)
include hT

theorem Closure.Rel.appFits {ps : List Ty} {r : Ty} {f : Closure T (.fn ps r)} {g : Closure T' (.fn ps r)} (h : Closure.Rel R f g)
    (hf : (Ty.tuple ps).isStructureFree T = true) (hg : (Ty.tuple ps).isStructureFree T' = true) {xs : (Ty.tuple ps).den0 T}
    {ys : (Ty.tuple ps).den0 T'} (hxy : Ty.rel0 R (.tuple ps) xs ys) :
    ((f.fits S).2 (Ty.up _ hf xs) (Fittings.dflt ps)).1 ↔ ((g.fits S).2 (Ty.up _ hg ys) (Fittings.dflt ps)).1 :=
  ((h.fits hT S).2 _ _ _ _ (Ty.relWith_tuple.1 ((Ty.relV_up (.tuple ps) hf hg xs ys).2 hxy)) (Fittings.dflt_rel ps)).1

theorem Fun.Rel.appFits {ps : List Ty} {r : Ty} {f : Fun T (.fn ps r)} {g : Fun T' (.fn ps r)} (h : Fun.Rel R f g)
    {xs : (Ty.tuple ps).den0 T} {ys : (Ty.tuple ps).den0 T'} (hxy : Ty.relsWith (Dsl.rel0 R) R ps xs ys) :
    f.appFits S xs ↔ g.appFits S ys :=
  Closure.Rel.appFits hT S h _ _ (Ty.relWith_tuple.2 hxy)

theorem RequestFun.appFits_rel {ps : List Ty} {r : Ty} {f : RequestFun T ps r} {g : RequestFun T' ps r}
    (h : Closure.Rel R f.toClosure g.toClosure) {xs : (Ty.tuple ps).den0 T} {ys : (Ty.tuple ps).den0 T'}
    (hxy : Ty.relsWith (Dsl.rel0 R) R ps xs ys) : f.appFits S xs ↔ g.appFits S ys :=
  Closure.Rel.appFits hT S h _ _ (Ty.relWith_tuple.2 hxy)

theorem RuleV.fits_rel {t : Ty} {rs : List (RuleV T t)} {rs' : List (RuleV T' t)} (h : Forall2 (RuleV.Rel R) rs rs') :
    RuleV.fits S rs ↔ RuleV.fits S rs' :=
  allFit_iff (fun _ _ h => (h.holds.fits hT S).1) (Multi.of_forall2 h)

theorem RuleV.appFits_rel {t : Ty} {rs : List (RuleV T t)} {rs' : List (RuleV T' t)} (h : Forall2 (RuleV.Rel R) rs rs')
    {x : t.den0 T} {x' : t.den0 T'} (hx : Ty.rel0 R t x x') : RuleV.appFits S rs x ↔ RuleV.appFits S rs' x' :=
  allFit_iff (fun _ _ h => h.holds.appFits hT S ⟨hx, trivial⟩) (Multi.of_forall2 h)

end

end Tazuna.Ir

namespace Tazuna.Smt

open Tazuna.Ir Tazuna.Ir.Step

section Machine
variable {T T' : Program} {R : ValRen} (hT : Program.Rel T T') (S : Ty → Nat) {d e : Ty} {data : d.den0 T} {data' : d.den0 T'}
  (hdata : Ty.rel0 R d data data') {now now' : Int} (hnow : R.point .ms now now')
include hT hdata hnow

theorem machineFits_rel {ev : e.den0 T} {ev' : e.den0 T'} (hev : Ty.rel0 R e ev ev') {μ : MachineTys} {m : MachineBody T d e μ}
    {m' : MachineBody T' d e μ} (hm : m.Rel R m') (hc : μ.key.comparable T = true) (hc' : μ.key.comparable T' = true)
    {l : Instances (⟨μ, m⟩ : MachineV T d e)} {l' : Instances (⟨μ, m'⟩ : MachineV T' d e)} (hl : Instances.Renaming R l.1 l'.1) :
    machineFits S ⟨⟨μ, m⟩, l⟩ data now ev ↔ machineFits S ⟨⟨μ, m'⟩, l'⟩ data' now' ev' := by
  have entry : ∀ {k k'}, Ty.rel0 R μ.key k k' → ∀ {st st'}, Ty.rel0 R μ.state st st' →
      (m.entry.appFits S (.inl (data, k, st, now, ()), ()) ↔ m'.entry.appFits S (.inl (data', k', st', now', ()), ())) :=
    fun hk _ _ hst => RequestFun.appFits_rel hT S hm.entry
      ⟨Ty.relWith_prelude.2 ⟨hdata, hk, hst, Ty.relWith_point.2 hnow, trivial⟩, trivial⟩
  refine and_congr (and_congr (hm.instances.fits hT S).1 (and_congr (hm.on.fits hT S).1 (hm.entry.fits hT S).1))
    (and_congr (hm.instances.appFits hT S ⟨hdata, trivial⟩)
      (allFit_iff (fun k k' hk => ?_) (Ty.relWith_bag.1 (hm.instances.app hT (data, ()) (data', ()) ⟨hdata, trivial⟩))))
  have hf := forall2_find? (p := fun i : Instance (⟨μ, m⟩ : MachineV T d e) => (Ty.semWith Dsl.base T μ.key).2 k i.key)
    (q := fun i : Instance (⟨μ, m'⟩ : MachineV T' d e) => (Ty.semWith Dsl.base T' μ.key).2 k' i.key)
    (fun _ _ hab => Ty.rel0_deq μ.key hc hc' hk hab.1) hl
  unfold keyFits
  dsimp only
  revert hf
  generalize l.1.find? _ = x
  generalize l'.1.find? _ = y
  intro hf
  cases hf with
  | none => exact entry hk hm.initial
  | @some i i' hi =>
    have hx : Ty.relsWith (Dsl.rel0 R) R [Ty.machineContext d μ.key μ.state, e] (.inl (data, i.key, i.state, now, ()), ev, ())
        (.inl (data', i'.key, i'.state, now', ()), ev', ()) :=
      ⟨Ty.relWith_prelude.2 ⟨hdata, hi.1, hi.2, Ty.relWith_point.2 hnow, trivial⟩, hev, trivial⟩
    refine and_congr (hm.on.appFits hT S hx) ?_
    have hon := hm.on.app hT _ _ hx
    revert hon
    generalize m.on.fn (.inl (data, i.key, i.state, now, ()), ev, ()) = o
    generalize m'.on.fn (.inl (data', i'.key, i'.state, now', ()), ev', ()) = o'
    intro hon
    match o, o', Ty.relWith_prelude.1 hon with
    | .inl _, .inl _, _ => exact .rfl
    | .inr (.inl (_, ())), .inr (.inl (_, ())), ⟨hs, _⟩ => exact entry hk hs

theorem machinesFit_rel {ev : e.den0 T} {ev' : e.den0 T'} (hev : Ty.rel0 R e ev ev') {ms : List (MachineV T d e)}
    {ms' : List (MachineV T' d e)} (hms : Step.MachinesRel R ms ms') {l : Machines ms} {l' : Machines ms'} (h : Machines.Renaming R l l') :
    (∀ sm ∈ l.toSigma, machineFits S sm data now ev) ↔ ∀ sm ∈ l'.toSigma, machineFits S sm data' now' ev' := by
  induction h with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  | cons hl _ ih =>
    obtain ⟨hm, hc, hc', hms⟩ := hms.cons
    simp only [PerMachine.toSigma_cons, List.forall_mem_cons]
    exact and_congr (machineFits_rel hT S hdata hnow hev hm hc hc' hl) (ih hms)

theorem instChecksFit_rel {ms : List (MachineV T d e)} {ms' : List (MachineV T' d e)} (hms : Forall2 (MachineV.Rel R) ms ms')
    {l : Machines ms} {l' : Machines ms'} (h : Machines.Renaming R l l') : instChecksFit S data now l ↔ instChecksFit S data' now' l' := by
  induction h with
  | nil => exact .rfl
  | cons hl _ ih =>
    have hm := (MachineV.rel_iff R).1 hms.1
    exact and_congr (RuleV.fits_rel hT S hm.invariants) (and_congr
      (allFit_iff (fun i i' hi => RuleV.appFits_rel hT S hm.invariants (x := .inl (data, i.key, i.state, now, ()))
        (x' := .inl (data', i'.key, i'.state, now', ())) (Ty.relWith_prelude.2 ⟨hdata, hi.1, hi.2, Ty.relWith_point.2 hnow, trivial⟩)) (Multi.of_forall2 hl)) (ih hms.2))

omit hnow in
theorem instFitsAt_rel {ms : List (MachineV T d e)} {ms' : List (MachineV T' d e)} (hms : Forall2 (MachineV.Rel R) ms ms') :
    instFitsAt S ms data ↔ instFitsAt S ms' data' :=
  allFit_iff (fun _ _ h => by
    cases h with
    | mk hm => exact and_congr (hm.instances.fits hT S).1 (hm.instances.appFits hT S ⟨hdata, trivial⟩)) (Multi.of_forall2 hms)

omit hnow in
theorem timersFit_rel {ms : List (MachineV T d e)} {ms' : List (MachineV T' d e)} (hms : Forall2 (MachineV.Rel R) ms ms')
    {l : Machines ms} {l' : Machines ms'} (h : Machines.Renaming R l l') : timersFit S data l ↔ timersFit S data' l' := by
  induction h with
  | nil => exact .rfl
  | @cons μ m m' _ _ l l' _ _ hl _ ih =>
    have hm := (MachineV.rel_iff R).1 hms.1
    refine and_congr ?_ (and_congr (allFit_iff (fun i i' hi => ?_) (Multi.of_forall2 hl)) (ih hms.2))
    · have ht := hm.timers
      unfold MachineV.timerFits
      dsimp only
      revert ht
      generalize m.timers = t
      generalize m'.timers = t'
      intro ht
      cases ht with
      | none => exact .rfl
      | some h => cases h with
        | mk hdue _ => exact (hdue.fits hT S).1
    · have ht := hm.timers
      unfold MachineV.timerAppFits
      dsimp only
      revert ht
      generalize m.timers = t
      generalize m'.timers = t'
      intro ht
      cases ht with
      | none => exact .rfl
      | some h => cases h with
        | mk hdue _ => exact hdue.appFits hT S ⟨Ty.relWith_prelude.2 ⟨hdata, hi.1, hi.2, trivial⟩, trivial⟩

omit hT hdata hnow in
theorem split_rel {μ : MachineTys} {m : MachineBody T d e μ} {m' : MachineBody T' d e μ} {ms : List (MachineV T d e)}
    {ms' : List (MachineV T' d e)} {t : Option (TimerAt (⟨μ, m⟩ :: ms))} {t' : Option (TimerAt (⟨μ, m'⟩ :: ms'))} (h : TimerRen R t t') :
    Option.Rel (Ty.rel0 R μ.key) (TimerAt.split t).1 (TimerAt.split t').1 ∧ TimerRen R (TimerAt.split t).2 (TimerAt.split t').2 := by
  cases h with
  | none => exact ⟨.none, .none⟩
  | @some j j' k k' hj hk =>
    obtain ⟨j, hlt⟩ := j
    obtain ⟨j', hlt'⟩ := j'
    obtain rfl : j = j' := hj
    cases j with
    | zero => exact ⟨.some (WireVal.rel_iff.1 hk), .none⟩
    | succ j => exact ⟨.none, .some rfl hk⟩

theorem firesOpt_rel {μ : MachineTys} {m : MachineBody T d e μ} {m' : MachineBody T' d e μ} (hm : m.Rel R m')
    (hc : μ.key.comparable T = true) (hc' : μ.key.comparable T' = true) {i : Instance (⟨μ, m⟩ : MachineV T d e)}
    {i' : Instance (⟨μ, m'⟩ : MachineV T' d e)} (hi : Instance.Rel R i i') : {k : Option (μ.key.den0 T)} → {k' : Option (μ.key.den0 T')} →
    Option.Rel (Ty.rel0 R μ.key) k k' → firesOpt ⟨μ, m⟩ data now k i = firesOpt ⟨μ, m'⟩ data' now' k' i'
  | _, _, .none => rfl
  | some k, some k', .some hk => by
    have hdue : dueAt data now i = dueAt data' now' i' := by
      have ht := timerAt_rel hT hm hdata hi.1 hi.2
      unfold dueAt timerOf
      revert ht
      generalize MachineV.timerAt ⟨μ, m⟩ data i.key i.state = a
      generalize MachineV.timerAt ⟨μ, m'⟩ data' i'.key i'.state = c
      intro ht
      cases ht with
      | none => rfl
      | some hab => exact decide_eq_decide.2 (ValRen.point_ms_iff hab.1 hnow).2.1
    simp only [firesOpt, hitsKey, hdue, Ty.eqWith_eq]
    exact congrArg (· && _) (Ty.rel0_deq μ.key hc hc' hk hi.1)

theorem firesFit_rel {ms : List (MachineV T d e)} {ms' : List (MachineV T' d e)} (hms : Step.MachinesRel R ms ms') {l : Machines ms}
    {l' : Machines ms'} (h : Machines.Renaming R l l') : {t : Option (TimerAt ms)} → {t' : Option (TimerAt ms')} → TimerRen R t t' →
    (firesFit S data now t l ↔ firesFit S data' now' t' l') := by
  induction h with
  | nil => exact fun _ => .rfl
  | @cons μ m m' _ _ l l' _ _ hl _ ih =>
    intro t t' ht
    obtain ⟨hm, hc, hc', hms⟩ := hms.cons
    obtain ⟨hk, ht⟩ := split_rel ht
    refine and_congr (hm.entry.fits hT S).1 (and_congr (allFit_iff (fun i i' hi => ?_) (Multi.of_forall2 hl)) (ih hms ht))
    rw [firesOpt_rel hT hdata hnow hm hc hc' hi hk]
    refine imp_congr_right fun _ => ?_
    have htm := timerAt_rel hT hm hdata hi.1 hi.2
    unfold timerOf
    revert htm
    generalize MachineV.timerAt ⟨μ, m⟩ data i.key i.state = a
    generalize MachineV.timerAt ⟨μ, m'⟩ data' i'.key i'.state = c
    intro htm
    cases htm with
    | none => exact ⟨fun _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
    | some hab =>
      have key := RequestFun.appFits_rel hT S hm.entry (xs := (.inl (data, i.key, _, now, ()), ()))
        (ys := (.inl (data', i'.key, _, now', ()), ())) ⟨Ty.relWith_prelude.2 ⟨hdata, hi.1, hab.2, Ty.relWith_point.2 hnow, trivial⟩, trivial⟩
      exact ⟨fun h _ _ e => by cases e; exact key.1 (h _ _ rfl), fun h _ _ e => by cases e; exact key.2 (h _ _ rfl)⟩

end Machine

variable {T T' : Program} {τ : ServiceTys} {b : ServiceBody T (SubscriptionV T String) Nat τ} {b' : ServiceBody T' (SubscriptionV T' String) Nat τ}
  {ds : List (String × ExternalHandle)} {R : Renaming} {out : List Nat}
  (hv : StepRel R.ctr b b') (hmo : R.ctr.Mono) (S : Ty → Nat)

theorem _root_.Tazuna.Ir.Step.StateBut.nextFresh {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (h : StateBut R out s s') :
    StateBut R out { s with fresh := s.fresh + 1 } { s' with fresh := s'.fresh + 1 } :=
  ⟨h.data, h.machines, h.requests, h.now, from_succ h.fresh, h.nextId⟩

section Events
include hv hmo

theorem eventFits_rel {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s') {ev : τ.event.den0 T}
    {ev' : τ.event.den0 T'} (hev : Ty.rel0 R.ctr τ.event ev ev') : eventFits S s ev ↔ eventFits S s' ev' := by
  have hdata := (react_ren hv hmo hs hev).1.1
  obtain ⟨hd, hmach, -, hnow, -, -⟩ := hs
  refine and_congr (hv.apply.appFits hv.program S ⟨Ty.relWith_prelude.2 ⟨hd, Ty.relWith_point.2 hnow, trivial⟩, hev, trivial⟩)
    (and_congr (machinesFit_rel hv.program S hdata hnow hev hv.machines hmach) (allFit_iff (fun x y h => ?_) (Multi.of_forall2 hv.reactions)))
  exact and_congr (h.react.fits hv.program S).1 (RequestFun.appFits_rel hv.program S h.react
    ⟨Ty.relWith_prelude.2 ⟨hdata, Ty.relWith_point.2 hnow, trivial⟩, hev, trivial⟩)

theorem eventsFit_rel : {evs : List (τ.event.den0 T)} → {evs' : List (τ.event.den0 T')} → Forall2 (Ty.rel0 R.ctr τ.event) evs evs' →
    {s : State ⟨⟨τ, b⟩, ds⟩} → {s' : State ⟨⟨τ, b'⟩, ds⟩} → StateBut R out s s' → (eventsFit S s evs ↔ eventsFit S s' evs')
  | [], [], _, _, _, _ => .rfl
  | _ :: _, _ :: _, ⟨hev, h⟩, _, _, hs => and_congr (eventFits_rel hv hmo S hs hev) (eventsFit_rel h (react_ren hv hmo hs hev).1)
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => h.elim

theorem reactAll_rel : {evs : List (τ.event.den0 T)} → {evs' : List (τ.event.den0 T')} → Forall2 (Ty.rel0 R.ctr τ.event) evs evs' →
    {s : State ⟨⟨τ, b⟩, ds⟩} → {s' : State ⟨⟨τ, b'⟩, ds⟩} → StateBut R out s s' → StateBut R out (reactAll s evs).1 (reactAll s' evs').1
  | [], [], _, _, _, hs => hs
  | _ :: _, _ :: _, ⟨hev, h⟩, _, _, hs => reactAll_rel h (react_ren hv hmo hs hev).1
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => h.elim

end Events

section Run
include hv hmo

theorem decideFits_rel {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s') {side : Side}
    {p j : Ty} {c c' vs vs' dec dec' ens ens' r r'}
    (hens : Forall2 (RuleV.Rel R.ctr) ens ens') {cx : (side.commandContext τ.data p).den0 T} {cx' : (side.commandContext τ.data p).den0 T'}
    (hcx : Ty.rel0 R.ctr _ cx cx') {h : HandleName} : (o : (Ty.result (.list τ.event) j).den0 T) → (o' : (Ty.result (.list τ.event) j).den0 T') →
    Ty.rel0 R.ctr (Ty.result (.list τ.event) j) o o' →
    (decideFits S s (side := side) ⟨h, p, j, c, vs, dec, ens, r⟩ cx o ↔ decideFits S s' (side := side) ⟨h, p, j, c', vs', dec', ens', r'⟩ cx' o') := by
  intro o o' ho
  match o, o', Ty.relWith_prelude.1 ho with
  | .inl (evs, ()), .inl (evs', ()), ⟨hevs, _⟩ =>
    have hevs := Ty.relWith_list.1 hevs
    exact and_congr (eventsFit_rel hv hmo S hevs hs) (RuleV.appFits_rel hv.program S hens (afterCtx_rel hcx (reactAll_rel hv hmo hevs hs).1))
  | .inr (.inl _), .inr (.inl _), _ => exact .rfl

theorem onResponseFits_rel {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s') {t : Ty}
    {f : Fun T (Ty.fn [t] (.list τ.event))} {f' : Fun T' (Ty.fn [t] (.list τ.event))} (hf : Fun.Rel R.ctr f f') {x : t.den0 T}
    {x' : t.den0 T'} (hx : Ty.rel0 R.ctr t x x') : onResponseFits S s f x ↔ onResponseFits S s' f' x' :=
  and_congr (hf.fits hv.program S).1 (and_congr (hf.appFits hv.program S ⟨hx, trivial⟩)
    (eventsFit_rel hv hmo S (Ty.relWith_list.1 (hf.app hv.program (x, ()) (x', ()) ⟨hx, trivial⟩)) hs))

theorem ownDecidedFits_rel {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s')
    {p j : Ty} {c c' vs vs' dec dec' ens ens' r r'} (hens : Forall2 (RuleV.Rel R.ctr) ens ens')
    {cx : (Ty.ownCommandContext τ.data p).den0 T} {cx' : (Ty.ownCommandContext τ.data p).den0 T'} (hcx : Ty.rel0 R.ctr _ cx cx') {h : HandleName}
    {f : Fun T (Ty.fn [Ty.result Ty.nil j] (.list τ.event))} {f' : Fun T' (Ty.fn [Ty.result Ty.nil j] (.list τ.event))}
    (hf : Fun.Rel R.ctr f f') : (o : (Ty.result (.list τ.event) j).den0 T) → (o' : (Ty.result (.list τ.event) j).den0 T') →
    Ty.rel0 R.ctr (Ty.result (.list τ.event) j) o o' →
    (ownDecidedFits S s ⟨h, p, j, c, vs, dec, ens, r⟩ cx f o ↔ ownDecidedFits S s' ⟨h, p, j, c', vs', dec', ens', r'⟩ cx' f' o') := by
  intro o o' ho
  match o, o', Ty.relWith_prelude.1 ho with
  | .inl (evs, ()), .inl (evs', ()), ⟨hevs, _⟩ =>
    have hr := reactAll_rel hv hmo (Ty.relWith_list.1 hevs) hs
    refine and_congr (decideFits_rel hv hmo S (side := .own) hs hens hcx _ _ ho) ?_
    dsimp only
    rw [broken_rulesAt_rel hv.program hens (afterCtx_rel (s := .own) hcx hr.1)]
    exact imp_congr_right fun _ => onResponseFits_rel hv hmo S hr hf okNil_rel
  | .inr (.inl (x, ())), .inr (.inl (y, ())), ⟨hx, _⟩ =>
    exact onResponseFits_rel hv hmo S hs hf (Ty.relWith_prelude.2 ⟨hx, trivial⟩)

theorem ownCommandFits_rel {a : Acc ⟨⟨τ, b⟩, ds⟩} {a' : Acc ⟨⟨τ, b'⟩, ds⟩} (ha : AccBut R out a a') {x : OwnCommandV T τ.data τ.event}
    {y : OwnCommandV T' τ.data τ.event} (hxy : x.Rel R.ctr y) {p j : Ty} (hp : p = x.payload) (hj : j = x.rejection)
    (hp' : p = y.payload) (hj' : j = y.rejection) {i : p.den0 T} {i' : p.den0 T'} (hi : Ty.rel0 R.ctr p i i')
    {f : Fun T (Ty.fn [Ty.result Ty.nil j] (.list τ.event))} {f' : Fun T' (Ty.fn [Ty.result Ty.nil j] (.list τ.event))}
    (hf : Fun.Rel R.ctr f f') :
    ownCommandFits S a.state x (cast (congrArg (Ty.den0 T) hp) i) (hj ▸ f) ↔
      ownCommandFits S a'.state y (cast (congrArg (Ty.den0 T') hp') i') (hj' ▸ f') := by
  subst hp hj
  cases hxy with
  | mk _ hacc hdec hens =>
  have hcx := ownCtx_ren ha hi
  refine and_congr (RuleV.appFits_rel hv.program S hacc hi) ?_
  dsimp only [cast_eq]
  rw [broken_rulesAt_rel hv.program hacc hi]
  exact imp_congr_right fun _ => and_congr (hdec.appFits hv.program S ⟨hcx, trivial⟩)
    (ownDecidedFits_rel hv hmo S ha.state.nextFresh hens hcx hf _ _
      (hdec.app hv.program (_, ()) (_, ()) ⟨hcx, trivial⟩))

theorem ownQueryFits_rel {a : Acc ⟨⟨τ, b⟩, ds⟩} {a' : Acc ⟨⟨τ, b'⟩, ds⟩} (ha : AccBut R out a a') {x : OwnQueryV T τ.data} {y : OwnQueryV T' τ.data}
    (hxy : x.Rel R.ctr y) {p o : Ty} (hp : p = x.payload) (ho : o = x.result) (hp' : p = y.payload) (ho' : o = y.result)
    {i : p.den0 T} {i' : p.den0 T'} (hi : Ty.rel0 R.ctr p i i') {f : Fun T (Ty.fn [o] (.list τ.event))}
    {f' : Fun T' (Ty.fn [o] (.list τ.event))} (hf : Fun.Rel R.ctr f f') :
    ownQueryFits S a.state x (cast (congrArg (Ty.den0 T) hp) i) (ho ▸ f) ↔
      ownQueryFits S a'.state y (cast (congrArg (Ty.den0 T') hp') i') (ho' ▸ f') := by
  subst hp ho
  cases hxy with
  | mk _ hacc hres =>
  have hcx : Ty.relsWith (Dsl.rel0 R.ctr) R.ctr [Ty.ownQueryContext τ.data _] (ownQueryContext a.state a.state.data i, ())
      (ownQueryContext a'.state a'.state.data i', ()) :=
    ⟨Ty.relWith_prelude.2 ⟨ha.state.data, hi, Ty.relWith_point.2 ha.state.now, trivial⟩, trivial⟩
  refine and_congr (RuleV.appFits_rel hv.program S hacc hi) ?_
  dsimp only [cast_eq]
  rw [broken_rulesAt_rel hv.program hacc hi]
  exact imp_congr_right fun _ => and_congr (hres.appFits hv.program S hcx) (onResponseFits_rel hv hmo S ha.1 hf (hres.app hv.program _ _ hcx))

theorem ownFits_rel {a : Acc ⟨⟨τ, b⟩, ds⟩} {a' : Acc ⟨⟨τ, b'⟩, ds⟩} (ha : AccBut R out a a') {req : OwnSend ⟨⟨τ, b⟩, ds⟩}
    {req' : OwnSend ⟨⟨τ, b'⟩, ds⟩} (he : OwnRequestV.Rel R.ctr req.1 req'.1) : ownFits S a.state req ↔ ownFits S a'.state req' := by
  obtain ⟨req, h⟩ := req
  obtain ⟨req', h'⟩ := req'
  cases he with
  | command name i j hval hf =>
    have hr := optionRel_get (ownCommand_ren hv name i j) h h'
    dsimp only [ownFits]
    revert hr
    generalize (ownCommand (v := ⟨⟨τ, b⟩, ds⟩) name i j).get h = y
    generalize (ownCommand (v := ⟨⟨τ, b'⟩, ds⟩) name i j).get h' = y'
    intro hr
    exact ownCommandFits_rel hv hmo S ha hr y.2.2.1 y.2.2.2 y'.2.2.1 y'.2.2.2 hval hf
  | query name i o hval hf =>
    have hr := optionRel_get (ownQuery_ren hv name i o) h h'
    dsimp only [ownFits]
    revert hr
    generalize (ownQuery (v := ⟨⟨τ, b⟩, ds⟩) name i o).get h = y
    generalize (ownQuery (v := ⟨⟨τ, b'⟩, ds⟩) name i o).get h' = y'
    intro hr
    exact ownQueryFits_rel hv hmo S ha hr y.2.2.1 y.2.2.2 y'.2.2.1 y'.2.2.2 hval hf

variable [Runnable ⟨⟨τ, b⟩, ds⟩] [Runnable ⟨⟨τ, b'⟩, ds⟩]

theorem settleFits_rel : (fuel k : Nat) → {a : Acc ⟨⟨τ, b⟩, ds⟩} → {a' : Acc ⟨⟨τ, b'⟩, ds⟩} → AccBut R out a a' →
    (settleFits S fuel k a ↔ settleFits S fuel k a')
  | 0, _, _, _, _ => .rfl
  | fuel + 1, k, a, a', ha => by
    have hk := forall2_getElem?_rel ha.own k
    unfold settleFits
    revert hk
    generalize a.own[k]? = x
    generalize a'.own[k]? = y
    intro hk
    cases hk with
    | none => exact .rfl
    | some he =>
      refine and_congr (ownFits_rel hv hmo S ha he) ?_
      have hr := runOwn_ren hv hmo ha he
      revert hr
      generalize runOwn a _ = x
      generalize runOwn a' _ = y
      intro hr
      match x, y, hr with
      | .error _, .error _, _ => exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      | .ok c, .ok c', hc =>
        exact ⟨fun h _ e => by cases e; exact (settleFits_rel fuel (k + 1) hc).1 (h _ rfl),
          fun h _ e => by cases e; exact (settleFits_rel fuel (k + 1) hc).2 (h _ rfl)⟩

theorem settleFrom_rel : (fuel k : Nat) → {a : Acc ⟨⟨τ, b⟩, ds⟩} → {a' : Acc ⟨⟨τ, b'⟩, ds⟩} → AccBut R out a a' →
    ExBut R out (settleFrom fuel k a) (settleFrom fuel k a')
  | fuel, k, a, a', ha => by
    have hk := forall2_getElem?_rel ha.own k
    unfold settleFrom
    revert hk
    generalize a.own[k]? = x
    generalize a'.own[k]? = y
    intro hk
    cases hk with
    | none => exact ha
    | some he =>
      cases fuel with
      | zero => rfl
      | succ fuel =>
        have hr := runOwn_ren hv hmo ha he
        dsimp only
        revert hr
        generalize runOwn a _ = x
        generalize runOwn a' _ = y
        intro hr
        match x, y, hr with
        | .error _, .error _, h => exact h
        | .ok c, .ok c', hc => exact settleFrom_rel fuel (k + 1) hc

/-- Only this way round: the first state may hold more pending requests, which the count bounds. -/
theorem finishFits_rel (w : Written) {a : Acc ⟨⟨τ, b⟩, ds⟩} {a' : Acc ⟨⟨τ, b'⟩, ds⟩} (ha : AccBut R out a a') (h : finishFits S w a) :
    finishFits S w a' := by
  obtain ⟨h1, h2⟩ := h
  unfold finishFits
  rw [← show b.cascadeLimit = (⟨⟨τ, b'⟩, ds⟩ : ServiceV T').cascadeLimit from hv.cascadeLimit]
  refine ⟨(settleFits_rel hv hmo S _ _ ha).1 h1, fun c' hc' => ?_⟩
  have hr := settleFrom_rel hv hmo b.cascadeLimit 0 ha
  rw [hc'] at hr
  match hc : settleFrom b.cascadeLimit 0 a, hr with
  | .ok c, hr =>
    obtain ⟨g1, g2, g3, g4, g5⟩ := h2 c hc
    obtain ⟨hdata, hmach, hpend, hnow, -, -⟩ := hr.1
    exact ⟨Nat.le_trans (forall2_length hpend.1 ▸ List.length_filter_le ..) g1, (RuleV.appFits_rel hv.program S hv.invariants hdata).1 g2,
      (instChecksFit_rel hv.program S hdata hnow hv.machines.rel hmach).1 g3, (instFitsAt_rel hv.program S hdata hv.machines.rel).1 g4,
      (w.state_rel hv.machines.rel hr.1).symm.trans g5⟩

theorem applyFinishFits_rel (w : Written) {evs : List (τ.event.den0 T)} {evs' : List (τ.event.den0 T')}
    (hevs : Forall2 (Ty.rel0 R.ctr τ.event) evs evs') {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s')
    (h : finishFits S w (applyEvents { state := s } evs)) : finishFits S w (applyEvents { state := s' } evs') :=
  finishFits_rel hv hmo S w (applyEvents_ren hv hmo hevs (AccBut.ofState hs)) h

theorem decidedFits_rel (w : Written) {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s') {p j : Ty}
    {c c' vs vs' dec dec' ens ens' r r'} (hens : Forall2 (RuleV.Rel R.ctr) ens ens') {cx : (Ty.commandContext τ.data τ.caller p).den0 T}
    {cx' : (Ty.commandContext τ.data τ.caller p).den0 T'} (hcx : Ty.rel0 R.ctr _ cx cx') {h : HandleName} :
    (o : (Ty.result (.list τ.event) j).den0 T) → (o' : (Ty.result (.list τ.event) j).den0 T') →
    Ty.rel0 R.ctr (Ty.result (.list τ.event) j) o o' →
    decidedFits S w s ⟨h, p, j, c, vs, dec, ens, r⟩ cx o → decidedFits S w s' ⟨h, p, j, c', vs', dec', ens', r'⟩ cx' o' := by
  intro o o' ho
  match o, o', Ty.relWith_prelude.1 ho with
  | .inl (evs, ()), .inl (evs', ()), ⟨hevs, _⟩ =>
    have hevs := Ty.relWith_list.1 hevs
    refine And.imp (decideFits_rel hv hmo S (side := .outside τ.caller) hs hens hcx _ _ ho).1 ?_
    rw [broken_rulesAt_rel hv.program hens (afterCtx_rel (s := .outside τ.caller) hcx (reactAll_rel hv hmo hevs hs).1)]
    exact fun h hb => applyFinishFits_rel hv hmo S w hevs hs (h hb)
  | .inr _, .inr _, _ => exact id

theorem commandFits_rel (w : Written) {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s')
    {x : CommandV T τ.data τ.event τ.caller} {y : CommandV T' τ.data τ.event τ.caller} (hxy : CommandEntry.Rel R.ctr x y)
    {c : τ.caller.den0 T} {c' : τ.caller.den0 T'} (hc : Ty.rel0 R.ctr τ.caller c c') {i : x.payload.den0 T} {i' : y.payload.den0 T'}
    (hi : WireVal.Rel R.ctr ⟨_, i⟩ ⟨_, i'⟩) : commandFits S w s x c i → commandFits S w s' y c' i' := by
  cases hxy with
  | mk hcl hacc hdec hens =>
  replace hi := WireVal.rel_iff.1 hi
  have hcx := ctx_ren (AccBut.ofState hs) hi hc
  unfold commandFits
  dsimp only
  rw [forall2_any (fun _ _ hab => Ty.rel0_deq τ.caller hv.caller hv.caller' hc hab) (Ty.relWith_list.1 hcl),
    broken_rulesAt_rel hv.program hacc hi]
  refine fun h hq => And.imp (RuleV.appFits_rel hv.program S hacc hi).1 (fun h hb => ?_) (h hq)
  exact And.imp (hdec.appFits hv.program S ⟨hcx, trivial⟩).1
    (decidedFits_rel hv hmo S w hs.nextFresh hens hcx _ _ (hdec.app hv.program (_, ()) (_, ()) ⟨hcx, trivial⟩)) (h hb)

omit hmo [Runnable ⟨⟨τ, b⟩, ds⟩] [Runnable ⟨⟨τ, b'⟩, ds⟩] in
theorem queryFits_rel {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s')
    {x : QueryV T τ.data τ.caller} {y : QueryV T' τ.data τ.caller} (hxy : QueryEntry.Rel R.ctr x y)
    {c : τ.caller.den0 T} {c' : τ.caller.den0 T'} (hc : Ty.rel0 R.ctr τ.caller c c') {i : x.payload.den0 T} {i' : y.payload.den0 T'}
    (hi : WireVal.Rel R.ctr ⟨_, i⟩ ⟨_, i'⟩) : queryFits S s x c i ↔ queryFits S s' y c' i' := by
  cases hxy with
  | mk hcl hacc hres =>
  replace hi := WireVal.rel_iff.1 hi
  unfold queryFits
  dsimp only
  rw [forall2_any (fun _ _ hab => Ty.rel0_deq τ.caller hv.caller hv.caller' hc hab) (Ty.relWith_list.1 hcl),
    broken_rulesAt_rel hv.program hacc hi]
  exact imp_congr_right fun _ => and_congr (RuleV.appFits_rel hv.program S hacc hi) (imp_congr_right fun _ =>
    hres.appFits hv.program S ⟨Ty.relWith_prelude.2 ⟨hs.data, hc, hi, Ty.relWith_point.2 hs.now, trivial⟩, trivial⟩)

theorem responseFits_rel (w : Written) {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s') {to to' : Nat}
    (hto : R.wire.rel to to') {p : Pending T τ.event} {p' : Pending T' τ.event} (hp : Pending.Rel R p p') {t : Ty} {x : t.den0 T}
    {x' : t.den0 T'} (hx : Ty.rel0 R.ctr t x x') : responseFits S w s p to ⟨t, x⟩ → responseFits S w s' p' to' ⟨t, x'⟩ := by
  obtain ⟨pid, psnd, pext, preq⟩ := p
  obtain ⟨pid', psnd', pext', preq'⟩ := p'
  obtain ⟨-, -, -, hrq⟩ := hp
  cases hrq with
  | @mk name payload result rejection value value' holds holds' onResponse onResponse' hfree hfree' hval hholds hon =>
    unfold responseFits
    dsimp only
    cases Ty.same t (responseTy result rejection) with
    | none => exact id
    | some e =>
      obtain ⟨e⟩ := e
      subst e
      dsimp only
      have hb : ExternalRequestV.holds ⟨name, payload, result, rejection, value, holds, onResponse, hfree⟩ x =
          ExternalRequestV.holds ⟨name, payload, result, rejection, value', holds', onResponse', hfree'⟩ x' := by
        unfold ExternalRequestV.holds
        cases hholds with
        | command => rfl
        | query hh => exact toBool_rel (hh.app hv.program (value, x, ()) (value', x', ()) ⟨hval, hx, trivial⟩)
      have hevs := Ty.relWith_list.1 (hon.app hv.program (x, ()) (x', ()) ⟨hx, trivial⟩)
      obtain ⟨hdata, hmach, hpend, hnow, hfr, hn⟩ := hs
      have hs1 : StateBut R out (s.filterPending (·.id != to)) (s'.filterPending (·.id != to')) :=
        ⟨hdata, hmach, hpend.filter hto, hnow, hfr, hn⟩
      rw [hb]
      refine And.imp (hon.fits hv.program S).1.1 (And.imp (hon.appFits hv.program S ⟨hx, trivial⟩).1 (And.imp ?_
        fun h hh => And.imp (eventsFit_rel hv hmo S hevs hs1).1 (applyFinishFits_rel hv hmo S w hevs hs1) (h hh)))
      cases hholds with
      | command => exact id
      | query hh => exact And.imp (hh.fits hv.program S).1.1 (hh.appFits hv.program S ⟨hval, hx, trivial⟩).1

theorem eventStepFits_rel (w : Written) {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s')
    {i : Fin b.subscriptions.length} {i' : Fin b'.subscriptions.length} {x : (b.subscriptions.get i).event.den0 T}
    {x' : (b'.subscriptions.get i').event.den0 T'}
    (hxy : SubscriptionDecl.Rel R.ctr (b.subscriptions.get i).toSubscriptionDecl (b'.subscriptions.get i').toSubscriptionDecl)
    (hx : WireVal.Rel R.ctr ⟨_, x⟩ ⟨_, x'⟩) :
    eventStepFits (v := ⟨⟨τ, b⟩, ds⟩) S w s i x → eventStepFits (v := ⟨⟨τ, b'⟩, ds⟩) S w s' i' x' := by
  have key : ((b.subscriptions.get i).wrap.appFits S (x, ()) ↔ (b'.subscriptions.get i').wrap.appFits S (x', ())) ∧
      Ty.rel0 R.ctr τ.event ((b.subscriptions.get i).wrap.fn (x, ())) ((b'.subscriptions.get i').wrap.fn (x', ())) := by
    revert hxy x x'
    show ∀ {x x'}, _ → _ → (((b.subscriptions.get i).toSubscriptionDecl.wrap.appFits S (x, ()) ↔
        (b'.subscriptions.get i').toSubscriptionDecl.wrap.appFits S (x', ())) ∧
      Ty.rel0 R.ctr τ.event ((b.subscriptions.get i).toSubscriptionDecl.wrap.fn (x, ()))
        ((b'.subscriptions.get i').toSubscriptionDecl.wrap.fn (x', ())))
    generalize (b.subscriptions.get i).toSubscriptionDecl = y
    generalize (b'.subscriptions.get i').toSubscriptionDecl = y'
    intro x x' hxy hx
    cases hxy with
    | mk h => exact ⟨h.appFits hv.program S ⟨WireVal.rel_iff.1 hx, trivial⟩, h.app hv.program (x, ()) (x', ()) ⟨WireVal.rel_iff.1 hx, trivial⟩⟩
  have hevs : Forall2 (Ty.rel0 R.ctr τ.event) [_] [_] := ⟨key.2, trivial⟩
  exact And.imp key.1.1 (And.imp (eventsFit_rel hv hmo S hevs hs).1 (applyFinishFits_rel hv hmo S w hevs hs))

theorem tickFits_rel (w : Written) {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s') {t t' : Int}
    (ht : R.ctr.point .ms t t') {tm : Option (TimerRef ⟨⟨τ, b⟩, ds⟩)} {tm' : Option (TimerRef ⟨⟨τ, b'⟩, ds⟩)} (htm : TimerRen R.ctr tm tm') :
    tickFits S w s t tm → tickFits S w s' t' tm' := by
  have hs1 : StateBut R out { s with now := t } { s' with now := t' } := ⟨hs.data, hs.machines, hs.requests, ht, hs.fresh, hs.nextId⟩
  refine And.imp (And.imp (timersFit_rel hv.program S hs1.data hv.machines.rel hs1.machines).1
    (firesFit_rel hv.program S hs1.data ht hv.machines hs1.machines htm).1) fun h s1' reqs' he hok' => ?_
  have hf := fire_ren hv hs1 htm
  rw [he] at hf
  match hf' : fire { s with now := t } tm, hf with
  | some (s1, reqs), .some ⟨h1, h2⟩ =>
    have hok : ∀ x ∈ reqs, ReqOk ⟨⟨τ, b⟩, ds⟩ x.2 := Runnable.fire _ _ _ hf'
    exact finishFits_rel hv hmo S w (start_ren h2 hok hok' (AccBut.ofState h1)) (h s1 reqs hf' hok)

/-- A step whose terms fit the counts takes a related step's, from a state of fewer pending requests, to fit them. -/
theorem stepFits_rel (w : Written) {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s')
    {x : Input ⟨⟨τ, b⟩, ds⟩} {x' : Input ⟨⟨τ, b'⟩, ds⟩} (hx : Input.Rel R s.now s'.now x x')
    (ho : ∀ to a, x = .response to a → to ∉ out) : stepFits S w s x → stepFits S w s' x' := by
  cases hx with
  | command hxy hc hi => exact commandFits_rel hv hmo S w hs hxy hc hi
  | query hxy hc hi => exact (queryFits_rel hv S hs hxy hc hi).1
  | event hxy hx => exact eventStepFits_rel hv hmo S w hs hxy hx
  | clock ht => exact tickFits_rel hv hmo S w hs ht .none
  | timer ht => exact tickFits_rel hv hmo S w hs hs.now ht
  | response hto hw =>
    cases hw with
    | mk hx =>
      intro h p' hp'
      have hf := hs.requests.find hto (ho _ _ rfl)
      rw [hp'] at hf
      match hf' : s.pending.find? _, hf with
      | some p, .some hp => exact responseFits_rel hv hmo S w hs hto hp hx (h p hf')

end Run

end Tazuna.Smt
