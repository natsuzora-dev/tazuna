import Tazuna.Smt.State
import Tazuna.Semantics.Emits

/-! The own requests an input kind's step can queue, read off its handlers: its cascade leaves the others out. -/

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

def _root_.Tazuna.Ir.OwnRequestV.site {e : Ty} : OwnRequestV T e → SiteName
  | .command _ _ _ _ f _ => f.site.name
  | .query _ _ _ _ f _ => f.site.name

section
variable {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

def _root_.Tazuna.Ir.StepKind.isClock : StepKind v → Bool
  | .clock | .timer .. => true
  | _ => false

def responseEvs (P : List (AnySite T)) (v : ServiceV T) (name : DeclaredName) (t : Ty) : Option (List Nat) :=
  let ss := sitesOf P (.fn [t] (.list v.event))
  let E := T.code.evs name
  if v.quiet name && !t.mentions T name && ss.all (fun s => !(Ty.tuple s.1).mentions T name) then
    some (ss.flatMap (·.2.site.found.row E) ++ v.cascadeEvs name)
  else none

def _root_.Tazuna.Ir.StepKind.evs (lf : LayoutFacts v) (P : List (AnySite T)) (name : DeclaredName) : StepKind v → Option (List Nat)
  | .command k => if v.quiet name then some ((v.commands.get k).decide.evs name ++ v.cascadeEvs name) else none
  | .response k => responseEvs P v name (responseTy (lf.shape k).result (lf.shape k).rejection)
  | .event k => if v.quiet name then some ((v.subscriptions.get k).wrap.evs name ++ v.cascadeEvs name) else none
  | .clock | .timer .. => if v.quiet name then some (v.cascadeEvs name) else none
  | .query _ => none

def _root_.Tazuna.Ir.StepKind.live (lf : LayoutFacts v) (P : List (AnySite T)) (k : StepKind v) : Option (List SiteName) :=
  match eventDecl v with
  | some name => (k.evs lf P name).map fun ns => (v.liveSites name (fun d => ns.contains d) k.isClock).map (·.site.name)
  | none => none

def _root_.Tazuna.Ir.StepKind.LiveJ (lf : LayoutFacts v) (P : List (AnySite T)) (k : StepKind v) (a : Step.Acc v) : Prop :=
  ∀ name ns, eventDecl v = some name → k.evs lf P name = some ns →
    Step.LiveOk name (· ∈ ns) (v.liveSites name (fun d => ns.contains d) k.isClock) a

end

section
variable {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {M : SolverModel} {L : Layout T}

theorem responseEvs_some {P : List (AnySite T)} {name : DeclaredName} {t : Ty} {ns : List Nat}
    (h : responseEvs P v name t = some ns) :
    v.quiet name = true ∧ (∀ k ∈ v.cascadeEvs name, k ∈ ns) ∧ t.mentions T name = false ∧
      ∀ s ∈ sitesOf P (.fn [t] (.list v.event)),
        (Ty.tuple s.1).mentions T name = false ∧ ∀ k ∈ s.2.any.evs name, k ∈ ns := by
  unfold responseEvs at h
  dsimp only at h
  split at h
  · rename_i hq
    cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hq
    obtain ⟨⟨hq, ht⟩, hs⟩ := hq
    refine ⟨hq, fun k hk => List.mem_append_right _ hk, ht, fun s hs' => ⟨by simpa using hs s hs', fun k hk => ?_⟩⟩
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨s, hs', hk⟩)
  · cases h

theorem evs_row {P : List (AnySite T)} {name : DeclaredName} {inp : SymInput lf n} {ns : List Nat} (h : inp.kind.evs lf P name = some ns)
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x) :
    Quiet name v ∧ (∀ k ∈ v.cascadeEvs name, k ∈ ns) ∧ Step.EntryOk P name (· ∈ ns) x ∧ x.isClock = inp.kind.isClock := by
  obtain ⟨⟨kd, slot⟩, b⟩ := inp
  cases kd with
  | command k =>
    simp only [StepKind.evs] at h
    split at h
    · rename_i hq
      cases h
      simp only [SymInput.decode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
      obtain ⟨c, -, y, -, rfl⟩ := hx
      exact ⟨quiet_facts hq, fun k hk => List.mem_append_right _ hk,
        fun k hk => List.mem_append_left _ hk, rfl⟩
    · cases h
  | response k =>
    obtain ⟨hq, hcas, ht, hs⟩ := responseEvs_some h
    obtain ⟨-, m, y, rfl, -⟩ := decode_response hx
    exact ⟨quiet_facts hq, hcas, ⟨ht, hs⟩, rfl⟩
  | event k =>
    simp only [StepKind.evs] at h
    split at h
    · rename_i hq
      cases h
      simp only [SymInput.decode, Option.map_eq_some_iff] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact ⟨quiet_facts hq, fun k hk => List.mem_append_right _ hk, fun k hk => List.mem_append_left _ hk, rfl⟩
    · cases h
  | clock =>
    simp only [StepKind.evs] at h
    split at h
    · rename_i hq
      cases h
      obtain ⟨_, rfl, -⟩ := decode_clock hx
      exact ⟨quiet_facts hq, fun k hk => hk, trivial, rfl⟩
    · cases h
  | timer j =>
    simp only [StepKind.evs] at h
    split at h
    · rename_i hq
      cases h
      obtain ⟨_, rfl, -⟩ := decode_timer hx
      exact ⟨quiet_facts hq, fun k hk => hk, trivial, rfl⟩
    · cases h
  | query => cases h

theorem evs_quiet {P : List (AnySite T)} {name : DeclaredName} {kd : StepKind v} {ns : List Nat} (h : kd.evs lf P name = some ns) :
    Quiet name v ∧ ∀ k ∈ v.cascadeEvs name, k ∈ ns := by
  cases kd with
  | response k =>
    obtain ⟨hq, hcas, -, -⟩ := responseEvs_some h
    exact ⟨quiet_facts hq, hcas⟩
  | query => cases h
  | _ =>
    simp only [StepKind.evs] at h
    split at h
    · rename_i hq
      cases h
      exact ⟨quiet_facts hq, fun k hk => by simp [hk]⟩
    · cases h

variable {P : List (AnySite T)} {W : NodeRef → Prop}

theorem liveJ_site {kd : StepKind v} {a : Step.Acc v} (ha : kd.LiveJ lf P a) :
    ∀ o ∈ a.own, ∀ l, kd.live lf P = some l → o.1.site ∈ l := by
  intro o ho l hl
  unfold StepKind.live at hl
  split at hl
  · rename_i name hi
    obtain ⟨ns, hns, rfl⟩ := Option.map_eq_some_iff.1 hl
    have hr := (ha name ns hi hns).2 o ho
    obtain ⟨o, _⟩ := o
    cases o with
    | command _ _ _ _ f _ => exact List.mem_map.2 ⟨_, hr, rfl⟩
    | query _ _ _ _ f _ => exact List.mem_map.2 ⟨_, hr, rfl⟩
  · cases hl

theorem liveJ_run [Runnable v] (hv : v.Reach P W) {kd : StepKind v} {a : Step.Acc v} (ha : kd.LiveJ lf P a)
    (o : OwnSend v) (ho : o ∈ a.own) {a' : Step.Acc v} (h : Step.runOwn a o = .ok a') : kd.LiveJ lf P a' := by
  intro name ns hi hns
  obtain ⟨hq, hc⟩ := evs_quiet hns
  exact Step.liveOk_runOwn hq hc hv (fun k => ⟨List.elem_eq_true_of_mem, List.mem_of_elem_eq_true⟩)
    (fun _ h => h) a (ha name ns hi hns) o ((ha name ns hi hns).1.own o ho) h

theorem liveJ_apply [Runnable v] (hv : v.Reach P W) {kd : StepKind v} (s : State v)
    (evs : List (v.event.den0 T))
    (hok : ∀ name ns, eventDecl v = some name → kd.evs lf P name = some ns →
      ∀ ev ∈ evs, ∀ h : v.event.isStructureFree T = true, Ok (T := T) name (· ∈ ns) v.event (Ty.up _ h ev))
    {a : Step.Acc v} (h : Step.applyEvents { state := s } evs = a) : kd.LiveJ lf P a := by
  subst h
  intro name ns hi hns
  obtain ⟨hq, hc⟩ := evs_quiet hns
  exact ⟨Step.applyEvents_ok hq hc evs (hok name ns hi hns) _ (Step.accOk_start false s),
    Step.applyEvents_live hq hc hv (fun k => ⟨List.elem_eq_true_of_mem, List.mem_of_elem_eq_true⟩) (fun _ h => h) evs
      (hok name ns hi hns) _ (fun _ h => by cases h)⟩

theorem liveJ_clock (hv : v.Reach P W) {kd : StepKind v} (hcl : kd.isClock = true) (s : State v)
    (t : Option (TimerRef v)) {s' : State v} {reqs : List (Requester T × RequestV T v.event)}
    (hf : Step.fire s t = some (s', reqs)) (hok : ∀ x ∈ reqs, ReqOk v x.2) :
    kd.LiveJ lf P (Step.start { state := s' } reqs hok) := by
  intro name ns hi hns
  rw [hcl]
  obtain ⟨hq, hc⟩ := evs_quiet hns
  exact ⟨Step.start_ok _ reqs _ (Step.accOk_start false s') (Step.fire_ok hq hc _ _ hf) (fun h => by cases h),
    Step.start_queue _ _ _ (fun _ h => by cases h)
      (Step.fire_live hq hc hv (fun k => ⟨List.elem_eq_true_of_mem, List.mem_of_elem_eq_true⟩) (fun _ h => h) rfl _ _ hf)⟩

theorem liveJ_command [Runnable v] (hv : v.Reach P W) (k : Fin v.commands.length) (s : State v)
    (caller : v.caller.den0 T) (payload : (v.commands.get k).payload.den0 T) {evs : List (v.event.den0 T)}
    (hdec : (v.commands.get k).decide.fn (Step.ctx s s.data caller payload, ()) = .inl (evs, ()))
    {a : Step.Acc v} (h : Step.applyEvents { state := { s with fresh := s.fresh + 1 } } evs = a) :
    (StepKind.command k).LiveJ lf P a := by
  refine liveJ_apply hv _ evs (fun name ns hi hns => ?_) h
  simp only [StepKind.evs] at hns
  split at hns
  · rename_i hqb
    cases hns
    have hq := quiet_facts hqb
    have hmem : v.commands.get k ∈ v.commands := List.get_mem _ _
    obtain ⟨hin, -, hΓ⟩ := hq.commands _ hmem
    simp only [List.get_eq_getElem] at hin
    have hf := (v.commands.get k).decide.ok_eval (okV := (· ∈ (v.commands.get k).decide.evs name ++ v.cascadeEvs name))
      (fun k hk => List.mem_append_left _ hk) (oks_free _ (by simpa using hΓ) _)
    have hps : (Ty.tuple [Ty.commandContext v.data v.caller (v.commands.get k).payload]).isStructureFree T = true := by
      have := (v.commands.get k).decide.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.1
    exact Step.result_events _ hps _ (Ok_fn.1 hf _ (oks_free _ (by
      simp [Ty.commandContext, Alt.tys, hin, hq.data, hq.caller]) _)) hdec
  · cases hns

theorem liveJ_event [Runnable v] (hv : v.Reach P W) (k : Fin v.subscriptions.length) (s : State v)
    (value : (v.subscriptions.get k).event.den0 T) {a : Step.Acc v}
    (h : Step.applyEvents { state := s } [(v.subscriptions.get k).wrap.fn (value, ())] = a) :
    (StepKind.event k).LiveJ lf P a := by
  refine liveJ_apply hv _ _ (fun name ns hi hns => ?_) h
  simp only [StepKind.evs] at hns
  split at hns
  · rename_i hqb
    cases hns
    have hq := quiet_facts hqb
    intro ev hev he
    simp only [List.mem_singleton] at hev
    subst hev
    have hsub : v.subscriptions.get k ∈ v.subscriptions := List.get_mem _ _
    obtain ⟨hevt, hΓ⟩ := hq.subscriptions _ hsub
    have hps : (Ty.tuple [(v.subscriptions.get k).event]).isStructureFree T = true := by
      have := (v.subscriptions.get k).wrap.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.1
    erw [Fun.fn_app _ hps he, Ty.up_down]
    exact Ok_fn.1 (Closure.ok_eval _ (fun k hk => List.mem_append_left _ hk)
      (oks_free _ (by simpa using hΓ) _)) _ (oks_free _ (by simpa using hevt) _)
  · cases hns

theorem liveJ_onResponse [Runnable v] (hv : v.Reach P W) {kd : StepKind v} {t : Ty}
    (hevs : ∀ name ns, kd.evs lf P name = some ns → responseEvs P v name t = some ns)
    (f : Fun T (.fn [t] (.list v.event))) (hf : f.asSite ∈ P) (s : State v) (value : t.den0 T) {a : Step.Acc v}
    (h : Step.applyEvents { state := s } (f.fn (value, ())) = a) : kd.LiveJ lf P a := by
  refine liveJ_apply hv _ _ (fun name ns hi hns => ?_) h
  obtain ⟨-, -, ht, hs⟩ := responseEvs_some (hevs name ns hns)
  obtain ⟨hΓ, hev⟩ := hs _ (mem_sitesOf_self hf)
  have hps : (Ty.tuple [t]).isStructureFree T = true := by
    have := f.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.1
  have hf' := f.ok_eval (okV := (· ∈ ns)) hev (oks_free _ (by simpa using hΓ) _)
  exact fn_events _ hps (value, ()) (Ok_list.1 (Ok_fn.1 hf' _ (oks_free _ (by simp [ht]) _)))

theorem liveJ_response [Runnable v] (hv : v.Reach P W) {k : Fin (shapes v).length}
    (hin : (lf.shape k).onResponse.2.any ∈ P) (s : State v)
    (value : (responseTy (lf.shape k).result (lf.shape k).rejection).den0 T)
    (env : (Ty.tuple (lf.shape k).responseΓ).den0 T) {a : Step.Acc v}
    (h : Step.applyEvents { state := s } (((lf.shape k).onResponse.2.fn env).fn (value, ())) = a) :
    (StepKind.response k).LiveJ lf P a :=
  liveJ_onResponse hv (fun _ _ h => by simpa [StepKind.evs] using h) ((lf.shape k).onResponse.2.fn env) hin s value h

end

end Tazuna.Smt
