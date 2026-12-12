import Tazuna.Smt.SearchGoal
import Tazuna.Smt.Reached
import Tazuna.Smt.Cone

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {L : Layout} {P : List AnySite} {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat}

def SymInput.silent : SymInput L v shs n → Bool
  | .query .. => true
  | .command k _ _ => !hasOutside (v.commands.get k).callers
  | _ => false

def mayShow (P : List AnySite) : BehaviorTarget → SymInput L v shs n → Bool
  | .event V, inp => !inp.silent && match eventDecl v with
    | some i => match inp.evs P i, v.event with
      | some ns, .adt _ _ vs => ns.any fun k => variantName vs k == V
      | _, _ => true
    | none => true
  | .request _ _, inp => !inp.silent && (inp.isClock || match eventDecl v with
    | some i => inp.evs P i != some []
    | none => true)
  | _, _ => true

end

section
variable (L : Layout) {P : List AnySite} {v : ServiceV} (g : BehaviorTarget)

def showsAsk (P : List AnySite) {n : Nat} (inp : SymInput L v (shapes v) n) (a : StepAsk L v inp.stepKind) : Option TypedScript :=
  if mayShow P g inp then
    let hit := kindHitT L g inp a.t.out
    if hit.isFalse then none else some (a.ask hit)
  else none

def ShowsLine (P : List AnySite) (senv : ServiceEnv L P v (shapes v)) (coded : StateCoded L v) (F : Prop)
    (inp : SymInput L v (shapes v) senv.nT) :
    Prop :=
  BoundLine L P v senv coded F inp ∧
    ∀ a, stepAsk L P v senv coded inp = .ok a → ∀ q, showsAsk L g P inp a = some q → Unsat L q

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV} {P : List AnySite}

theorem query_unshown [Runnable v] {g : BehaviorTarget} (hg : g.byQuery v = false) (s : State v)
    (i : Fin v.queries.length) (c : v.caller.den0) (y : (v.queries.get i).payload.den0) :
    ¬ Hits v g (.query i c y) (step v s (.query i c y)) := by
  rintro ⟨cl, hcl, hcov⟩
  have hq : (v.queries.get i).name ∈ v.queries.map (·.name) := List.mem_map_of_mem (List.get_mem _ _)
  obtain ⟨hl, hb, hs⟩ := Step.query_done s i c y
  simp only [classes, hs, List.map_nil, List.append_nil] at hcl
  rcases Step.done_inv hb with ⟨w, rfl, -⟩ | ⟨o, rfl, -⟩
  · cases w <;>
    · simp only [responseClasses, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hcl
      first
      | (subst hcl
         cases g <;> simp_all [BehaviorTarget.byQuery]
         exact hg _ (List.getElem_mem _) rfl)
      | (obtain ⟨r, -, rfl⟩ := hcl
         cases hcov
         simp [BehaviorTarget.byQuery] at hg
         exact hg _ (List.get_mem _ _) rfl)
  · simp only [responseClasses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    subst hcl
    cases g <;> simp_all [BehaviorTarget.byQuery]

section
variable {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat} {M : Model} {L : Layout} {P : List AnySite}

theorem silent_step [Runnable v] {inp : SymInput L v shs n} (h : inp.silent = true) {hc : v.caller.isStructureFree = true} {x : Input v}
    (hx : inp.decode M L hc = some x) (s : State v) : (step v s x).events = [] ∧ (step v s x).out = [] := by
  cases inp with
  | query k caller payload =>
    simp only [SymInput.decode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
    obtain ⟨c, -, y, -, rfl⟩ := hx
    obtain ⟨_, -, hs⟩ := Step.query_done s k _ _
    rw [hs]; exact ⟨rfl, rfl⟩
  | command k caller payload =>
    simp only [SymInput.silent, Bool.not_eq_true'] at h
    simp only [SymInput.decode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
    obtain ⟨c, -, y, -, rfl⟩ := hx
    have hno : ∀ x, (v.commands.get k).callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 (Step.outside x)) =
        false := fun _ => Bool.eq_false_iff.2 fun ha => absurd (hasOutside_of_any ha) (by rw [h]; nofun)
    simp only [step, Step.begin, Step.execCommand, Step.admit, hno]
    exact ⟨rfl, rfl⟩
  | _ => simp [SymInput.silent] at h

theorem mayShow_sound [Runnable v] {P : List AnySite} {g : BehaviorTarget} {inp : SymInput L v shs n}
    (h : mayShow P g inp = false) {hc : v.caller.isStructureFree = true} {x : Input v} (hx : inp.decode M L hc = some x)
    {s : State v} (hs : Step.PendingInv P s) : ¬ Hits v g x (step v s x) := by
  have hed : v.event.isStructureFree = true := by
    have := v.apply.ht; simp only [Ty.isStructureFree, Ty.isStructureFrees, Bool.and_eq_true] at this; exact this.1.2.1
  have noEvents : ∀ i, eventDecl v = some i → inp.evs P i = some [] → (step v s x).events = [] := by
    intro i hi hns
    obtain ⟨hUser, a, vs, hev⟩ := eventDecl_some hi
    obtain ⟨hq, hcas, hent, -⟩ := evs_entry hns hx
    have hst := Step.step_events hUser hq hcas s hs x hent
    cases he : (step v s x).events with
    | nil => rfl
    | cons ev _ =>
      exact (ok_variant (V := variantOf v.event ev) v.event hed ev hev
        (hst.1 ev (by simp [he]) hed) rfl rfl).elim
  cases g with
  | event V =>
    simp only [mayShow, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
    rw [hits_event]
    rintro ⟨ev, hev, hv⟩
    rcases h with hsil | hm
    · rw [(silent_step hsil hx s).1] at hev; cases hev
    · split at hm
      · rename_i i hi
        split at hm
        · rename_i ns _ _ _ hns hevt'
          obtain ⟨hUser, a, vs, hevt⟩ := eventDecl_some hi
          rw [hevt] at hevt'
          cases hevt'
          obtain ⟨hq, hcas, hent, -⟩ := evs_entry hns hx
          exact ok_variant v.event hed ev hevt
            ((Step.step_events hUser hq hcas s hs x hent).1 ev hev hed) hm hv
        · cases hm
      · cases hm
  | request e m =>
    simp only [mayShow, Bool.and_eq_false_iff, Bool.not_eq_false', Bool.or_eq_false_iff] at h
    rw [hits_request]
    rintro ⟨o, ho, -⟩
    rcases h with hsil | ⟨hcl, hm⟩
    · rw [(silent_step hsil hx s).2] at ho; cases ho
    · split at hm
      · rename_i i hi
        have hns : inp.evs P i = some [] := by simpa using hm
        obtain ⟨hUser, -, -, -⟩ := eventDecl_some hi
        obtain ⟨hq, hcas, hent, hclk⟩ := evs_entry hns hx
        have hout := (Step.step_events hUser hq hcas s hs x hent).2 (by rw [hclk, hcl])
        rcases hout with hout | hout
        · rw [hout] at ho; cases ho
        · exact hout (noEvents i hi hns)
      · cases hm
  | _ => simp [mayShow] at h

end

theorem step_unshown [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v (shapes v)) {coded : StateCoded L v}
    {g : BehaviorTarget}
    {inp : SymInput L v (shapes v) senv.nT} {a : StepAsk L v inp.stepKind} (ha : stepAsk L P v senv coded inp = .ok a)
    (hshow : ∀ q, showsAsk L g P inp a = some q → ∃ c ∈ q.script.asserts, ¬ Holds M c)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L = some s)
    (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s) (hheld : Step.invariants s = [])
    {hc : v.caller.isStructureFree = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : ∀ t, encodeStep L P v senv (SymState.vars (L := L) 0) inp = .ok t → Holds M t.out.case)
    (hsb : L.written.state s = true) (hxb : L.written.input x = true)
    (hb : (∃ c ∈ a.bound.script.asserts, ¬ Holds M c) ∨ StepFits L P v s x)
    (hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f)) : ¬ Hits v g x (step v s x) := by
  cases hmay : mayShow P g inp
  · exact mayShow_sound hmay hx hinv
  intro hhit
  obtain ⟨hside, hheldH, hcond, hrel⟩ := stepAsk_step chk senv ha hS hinv hsupp hkeys hheld hx hcase hsb hxb hb
  have hh := kindHitT_holds hx hrel hno hhit
  simp only [showsAsk, hmay, ite_true] at hshow
  split at hshow
  · rename_i hk
    exact Term.not_holds_of_isFalse M hk hh
  · exact stepAsk_goal chk senv ha hS hsupp hkeys hx hcase hsb hxb hside hheldH hcond (hshow _ rfl) hh

theorem hits_front [Runnable v] {g : BehaviorTarget} {s : State v} {x : Input v} :
    Hits v g x (step v (s.front x) x) ↔ Hits v g x (step v s x) := by
  obtain ⟨ho, hev, hout, -⟩ := Step.step_front s x
  simp only [Hits, classes, ho, hev, hout]

theorem unshown_at [Runnable v] (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L P v (shapes v))
    {coded : StateCoded L v} 
    {g : BehaviorTarget} (hg : g.byQuery v = false) (hown : g.byOwn v = false)
    (hinit : Step.invariants (Step.State.init v) = [])
    (is : List (Input v)) (hvalid : Step.ValidRun (Step.State.init v) is) (x : Input v)
    {F : Prop} (hF : F → StepFits L P v (run v (Step.State.init v) is).1 x)
    (hl : ∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v), ShowsLine L g P senv coded F inp)
    (hs : Within L (shapes v) (run v (Step.State.init v) is).1) (hx : (inputVals L chk.callerStructureFree x).isSome)
    (hxb : L.written.input x = true)
    (hno : ∀ f, (step v (run v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f)) :
    ¬ Hits v g x (step v (run v (Step.State.init v) is).1 x) := by
  obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 hx
  have hord : ∀ m ∈ v.machines, m.key.ordered = true := fun m hm => (chk.keys m hm).2
  have hsupp := Step.run_supp he chk.sites chk.reach _ Step.init_inv (Step.init_supp he) is hvalid
  have hkeys := run_keys _ (Step.init_keys hord chk.idle) is
  rcases reached_kind chk senv (run_inv chk.sites chk.reach _ Step.init_inv is) hsupp
      (Tazuna.Ir.run_invariants _ is hinit) hkeys hs x hivs hxb with
      ⟨inp, hmem, M, r⟩ | ⟨-, -, -, hq | hf⟩ | ⟨i, c, y, rfl, ho⟩
  · obtain ⟨⟨a, ha, hor⟩, hshow⟩ := hl inp hmem
    replace hshow := hshow a ha
    obtain ⟨ho, -⟩ := Step.step_front (run v (Step.State.init v) is).1 x
    rw [← hits_front]
    refine step_unshown chk senv ha (fun q hq => r.unsat q ?_ ?_ ?_ (hshow q hq)) r.state r.inv r.supp r.keys r.held
      r.input r.case r.bounded r.inBounds (hor.imp (r.ask ha) (fun h => stepFits_front.2 (hF h))) (fun f => ho ▸ hno f)
    all_goals
      simp only [showsAsk] at hq
      split at hq
      · split at hq
        · cases hq
        · cases hq
          first
            | exact (stepAsk_ok ha).tys
            | exact (stepAsk_ok ha).dts
            | exact (stepAsk_ok ha).vars
      · cases hq
  · obtain ⟨i, c, y, rfl⟩ := hq
    exact query_unshown hg _ i c y
  · obtain ⟨w, hf⟩ := hf
    rw [hf]; rintro ⟨c, hc, -⟩; simp [classes, responseClasses] at hc
  · rw [step_command_own _ _ _ _ ho]
    rintro ⟨cl, hcl, rfl⟩
    simp only [classes, responseClasses, List.map_nil, List.append_nil, List.mem_singleton] at hcl
    subst hcl
    simp only [BehaviorTarget.byOwn, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hown
    exact hown _ (List.get_mem _ _) ⟨rfl, ho⟩

theorem unshown_within [Runnable v] (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L P v (shapes v))
    {coded : StateCoded L v} 
    {g : BehaviorTarget} (hg : g.byQuery v = false) (hown : g.byOwn v = false)
    (hinit : Step.invariants (Step.State.init v) = [])
    (is : List (Input v)) (hvalid : Step.ValidRun (Step.State.init v) is) (x : Input v)
    (hl : ∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v),
      ShowsLine L g P senv coded (StepFits L P v (run v (Step.State.init v) is).1 x) inp)
    (hs : Within L (shapes v) (run v (Step.State.init v) is).1) (hx : (inputVals L chk.callerStructureFree x).isSome)
    (hxb : L.written.input x = true)
    (hno : ∀ f, (step v (run v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f)) :
    ¬ Hits v g x (step v (run v (Step.State.init v) is).1 x) :=
  unshown_at chk he senv hg hown hinit is hvalid x id hl hs hx hxb hno

theorem unshown_sound [Runnable v] (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L P v (shapes v))
    {coded : StateCoded L v} 
    {g : BehaviorTarget} (hg : g.byQuery v = false) (hown : g.byOwn v = false)
    (hinit : Step.invariants (Step.State.init v) = [])
    (h0 : initFits L v = true) (hin : inputsFit L v = true)
    (hl : ∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v), ShowsLine L g P senv coded False inp)
    (is : List (Input v)) (hvalid : Step.ValidRun (Step.State.init v) is) (hib : ∀ y ∈ is, L.written.input y = true)
    (x : Input v) (hxb : L.written.input x = true)
    (hno : ∀ f, (step v (run v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f)) :
    ¬ Hits v g x (step v (run v (Step.State.init v) is).1 x) := by
  have hb : ∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v), BoundLine L P v senv coded False inp :=
    fun inp hm => (hl inp hm).1
  have hW := run_within chk he senv hin hb hinit h0 is hvalid hib
  rcases inputs_fit chk hin hW x hxb with hx | hu
  · exact unshown_at chk he senv hg hown hinit is hvalid x False.elim hl hW hx hxb hno
  · rw [hu]; rintro ⟨c, hc, -⟩; simp [classes, responseClasses] at hc

end

end Tazuna.Smt
