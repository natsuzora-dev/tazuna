import Tazuna.Smt.State
import Tazuna.Semantics.Emits

namespace Tazuna.Smt

open Tazuna.Ir

def _root_.Tazuna.Ir.OwnRequestV.site {e : Ty} : OwnRequestV e → SiteId
  | .command _ _ _ _ _ f => f.source.site
  | .query _ _ _ _ _ f => f.source.site

def eventDecl (v : ServiceV) : Option Nat :=
  match v.event with
  | .adt i _ _ => if UserDecl i then some i else none
  | _ => none

section
variable {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat}

def SymInput.isClock : SymInput L v shs n → Bool
  | .clock .. | .timer .. => true
  | _ => false

def responseEvs (P : List AnySite) (v : ServiceV) (i : Nat) (t : Ty) : Option (List Nat) :=
  let ss := sitesOf P (.fn [t] (.list v.event))
  if v.quiet i && !t.mentions i && ss.all (fun s => !(Ty.tuple s.1).mentions i) then
    some (ss.flatMap (fun s => s.2.body.evs i (s.2.defs.evs i)) ++ v.cascadeEvs i)
  else none

def SymInput.evs (P : List AnySite) (i : Nat) : SymInput L v shs n → Option (List Nat)
  | .command k _ _ => if v.quiet i then some ((v.commands.get k).decide.evs i ++ v.cascadeEvs i) else none
  | .response k _ _ _ => responseEvs P v i (responseTy shs[k].result shs[k].rejection)
  | .unmatched t _ _ => responseEvs P v i t
  | .event k _ => if v.quiet i then some ((v.subscriptions.get k).wrap.evs i ++ v.cascadeEvs i) else none
  | .clock .. | .timer .. => if v.quiet i then some (v.cascadeEvs i) else none
  | .query .. => none

def SymInput.live (P : List AnySite) (inp : SymInput L v shs n) : Option (List SiteId) :=
  match eventDecl v with
  | some i => (inp.evs P i).map fun ns => (v.liveSites i (fun k => ns.contains k) inp.isClock).map (·.source.site)
  | none => none

def SymInput.LiveJ (P : List AnySite) (inp : SymInput L v shs n) (a : Step.Acc v) : Prop :=
  ∀ i ns, eventDecl v = some i → inp.evs P i = some ns →
    Step.LiveOk i (· ∈ ns) (v.liveSites i (fun k => ns.contains k) inp.isClock) a

end

section
variable {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat} {M : Model} {L : Layout} (T : List TypeDecl)

theorem eventDecl_some {i : Nat} (h : eventDecl v = some i) : UserDecl i ∧ ∃ a vs, v.event = .adt i a vs := by
  unfold eventDecl at h
  split at h
  · rename_i j a vs he
    split at h
    · rename_i hle; cases h; exact ⟨hle, a, vs, he⟩
    · cases h
  · cases h

theorem decodeResponse_some {t : Ty} {to : Term .int} {value : Term (L.sort _)} {x : Input v} (h : decodeResponse M L t to value = some x) :
    ∃ m y, x = .response m ⟨t, y⟩ := by
  unfold decodeResponse at h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨m, -, y, -, rfl⟩ := h
    exact ⟨m, _, rfl⟩
  · cases h

theorem responseEvs_some {P : List AnySite} {i : Nat} {t : Ty} {ns : List Nat} (h : responseEvs P v i t = some ns) :
    v.quiet i = true ∧ (∀ k ∈ v.cascadeEvs i, k ∈ ns) ∧ t.mentions i = false ∧
      ∀ s ∈ sitesOf P (.fn [t] (.list v.event)),
        (Ty.tuple s.1).mentions i = false ∧ ∀ k ∈ s.2.body.evs i (s.2.defs.evs i), k ∈ ns := by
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

theorem evs_entry {P : List AnySite} {i : Nat} {inp : SymInput L v shs n} {ns : List Nat} (h : inp.evs P i = some ns)
    {hc : v.caller.isStructureFree = true} {x : Input v} (hx : inp.decode M L hc = some x) :
    Quiet i v ∧ (∀ k ∈ v.cascadeEvs i, k ∈ ns) ∧ Step.EntryOk P i (· ∈ ns) x ∧ x.isClock = inp.isClock := by
  cases inp with
  | command k caller payload =>
    simp only [SymInput.evs] at h
    split at h
    · rename_i hq
      cases h
      simp only [SymInput.decode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
      obtain ⟨c, -, y, -, rfl⟩ := hx
      exact ⟨quiet_facts hq, fun k hk => List.mem_append_right _ hk,
        .inr fun k hk => List.mem_append_left _ hk, rfl⟩
    · cases h
  | response k j to value =>
    obtain ⟨hq, hcas, ht, hs⟩ := responseEvs_some h
    obtain ⟨m, y, rfl⟩ := decodeResponse_some hx
    exact ⟨quiet_facts hq, hcas, ⟨ht, hs⟩, rfl⟩
  | unmatched t to value =>
    obtain ⟨hq, hcas, ht, hs⟩ := responseEvs_some h
    obtain ⟨m, y, rfl⟩ := decodeResponse_some hx
    exact ⟨quiet_facts hq, hcas, ⟨ht, hs⟩, rfl⟩
  | event k value =>
    simp only [SymInput.evs] at h
    split at h
    · rename_i hq
      cases h
      simp only [SymInput.decode, Option.map_eq_some_iff] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact ⟨quiet_facts hq, fun k hk => List.mem_append_right _ hk, fun k hk => List.mem_append_left _ hk, rfl⟩
    · cases h
  | clock advance =>
    simp only [SymInput.evs] at h
    split at h
    · rename_i hq
      cases h
      obtain ⟨_, rfl, -⟩ := decode_clock hx
      exact ⟨quiet_facts hq, fun k hk => hk, trivial, rfl⟩
    · cases h
  | timer j key =>
    simp only [SymInput.evs] at h
    split at h
    · rename_i hq
      cases h
      obtain ⟨_, rfl, -⟩ := decode_timer hx
      exact ⟨quiet_facts hq, fun k hk => hk, trivial, rfl⟩
    · cases h
  | query => cases h

theorem evs_quiet {P : List AnySite} {i : Nat} {inp : SymInput L v shs n} {ns : List Nat} (h : inp.evs P i = some ns) :
    Quiet i v ∧ ∀ k ∈ v.cascadeEvs i, k ∈ ns := by
  cases inp with
  | response k j to value =>
    obtain ⟨hq, hcas, -, -⟩ := responseEvs_some h
    exact ⟨quiet_facts hq, hcas⟩
  | unmatched t to value =>
    obtain ⟨hq, hcas, -, -⟩ := responseEvs_some h
    exact ⟨quiet_facts hq, hcas⟩
  | query => cases h
  | _ =>
    simp only [SymInput.evs] at h
    split at h
    · rename_i hq
      cases h
      exact ⟨quiet_facts hq, fun k hk => by simp [hk]⟩
    · cases h

variable {P : List AnySite}

theorem liveJ_site {inp : SymInput L v shs n} {a : Step.Acc v} (ha : inp.LiveJ P a) :
    ∀ o ∈ a.own, ∀ l, inp.live P = some l → o.1.site ∈ l := by
  intro o ho l hl
  unfold SymInput.live at hl
  split at hl
  · rename_i i hi
    obtain ⟨ns, hns, rfl⟩ := Option.map_eq_some_iff.1 hl
    have hr := (ha i ns hi hns).2 o ho
    obtain ⟨o, _⟩ := o
    cases o with
    | command _ _ _ _ _ f => exact List.mem_map.2 ⟨_, hr.1, rfl⟩
    | query _ _ _ _ _ f => exact List.mem_map.2 ⟨_, hr.1, rfl⟩
  · cases hl

theorem liveJ_run [Runnable v] (hv : v.Reach P) {inp : SymInput L v shs n} {a : Step.Acc v} (ha : inp.LiveJ P a)
    (o : OwnSend v) (ho : o ∈ a.own) {a' : Step.Acc v} (h : Step.runOwn a o = .ok a') : inp.LiveJ P a' := by
  intro i ns hi hns
  obtain ⟨hq, hc⟩ := evs_quiet hns
  exact Step.liveOk_runOwn (eventDecl_some hi).1 hq hc hv (fun k => ⟨List.elem_eq_true_of_mem, List.mem_of_elem_eq_true⟩)
    (fun _ h => h) a (ha i ns hi hns) o ((ha i ns hi hns).1.own o ho) h

theorem liveJ_apply [Runnable v] (hv : v.Reach P) {inp : SymInput L v shs n} (s : State v) (evs : List v.event.den0)
    (hok : ∀ i ns, eventDecl v = some i → inp.evs P i = some ns →
      ∀ ev ∈ evs, ∀ h : v.event.isStructureFree = true, Ok i (· ∈ ns) v.event (Ty.up _ h ev))
    {a : Step.Acc v} (h : Step.applyEvents { state := s } evs = a) : inp.LiveJ P a := by
  subst h
  intro i ns hi hns
  obtain ⟨hq, hc⟩ := evs_quiet hns
  have hUser := (eventDecl_some hi).1
  exact ⟨Step.applyEvents_ok hUser hq hc evs (hok i ns hi hns) _ (Step.accOk_start false s),
    Step.applyEvents_live hUser hq hc hv (fun k => ⟨List.elem_eq_true_of_mem, List.mem_of_elem_eq_true⟩) (fun _ h => h) evs
      (hok i ns hi hns) _ (fun _ h => by cases h)⟩

theorem liveJ_clock (hv : v.Reach P) {inp : SymInput L v shs n} (hcl : inp.isClock = true) (s : State v)
    (t : Option (TimerRef v)) {s' : State v} {reqs : List (Requester × RequestV v.event)}
    (hf : Step.fire s t = some (s', reqs)) (hok : ∀ x ∈ reqs, ReqOk v x.2) :
    inp.LiveJ P (Step.start { state := s' } reqs hok) := by
  intro i ns hi hns
  rw [hcl]
  obtain ⟨hq, hc⟩ := evs_quiet hns
  have hUser := (eventDecl_some hi).1
  exact ⟨Step.start_ok _ reqs _ (Step.accOk_start false s') (Step.fire_ok hUser hq hc _ _ hf) (fun h => by cases h),
    Step.start_queue _ _ _ (fun _ h => by cases h)
      (Step.fire_live hUser hq hc hv (fun k => ⟨List.elem_eq_true_of_mem, List.mem_of_elem_eq_true⟩) (fun _ h => h) rfl _ _ hf)⟩

theorem liveJ_command [Runnable v] (hv : v.Reach P) (k : Fin v.commands.length) {sc : Term (L.sort _)} {si : Term (L.sort _)} (s : State v)
    (caller : (Ty.origin v.caller).den0) (payload : (v.commands.get k).payload.den0) {evs : List v.event.den0}
    (hdec : (v.commands.get k).decide.fn (Step.ctx s s.records caller payload, ()) = .inl (evs, ()))
    {a : Step.Acc v} (h : Step.applyEvents { state := { s with fresh := s.fresh + 1 } } evs = a) :
    (SymInput.command (shs := shs) (slots := n) k sc si).LiveJ P a := by
  refine liveJ_apply hv _ evs (fun i ns hi hns => ?_) h
  simp only [SymInput.evs] at hns
  split at hns
  · rename_i hqb
    cases hns
    have hq := quiet_facts hqb
    have hmem : v.commands.get k ∈ v.commands := List.get_mem _ _
    obtain ⟨hin, -, hΓ⟩ := hq.commands _ hmem
    have hUser := (eventDecl_some hi).1
    simp only [List.get_eq_getElem] at hin
    have hf := (v.commands.get k).decide.ok_eval (okV := (· ∈ (v.commands.get k).decide.evs i ++ v.cascadeEvs i))
      (eventDecl_some hi).1 (fun k hk => List.mem_append_left _ hk) (oks_free _ hΓ _)
    have hps : (Ty.tuple [Ty.commandContext v.records v.caller (v.commands.get k).payload]).isStructureFree = true := by
      have := (v.commands.get k).decide.ht; simp only [Ty.isStructureFree, Bool.and_eq_true] at this; exact this.1
    exact Step.result_events _ hps _ (hf _ (oks_free _ (by
      simp [Ty.commandContext, Ty.origin, Ty.mentionsL, Ty.mentions, Ty.mentionsLL, Ty.mentionsFields, hin, hq.records, hq.caller]; have := hUser.ge; omega) _)) hdec
  · cases hns

theorem liveJ_event [Runnable v] (hv : v.Reach P) (k : Fin v.subscriptions.length) {sv : Term (L.sort _)} (s : State v)
    (value : (v.subscriptions.get k).event.den0) {a : Step.Acc v}
    (h : Step.applyEvents { state := s } [(v.subscriptions.get k).wrap.fn (value, ())] = a) :
    (SymInput.event (shs := shs) (slots := n) k sv).LiveJ P a := by
  refine liveJ_apply hv _ _ (fun i ns hi hns => ?_) h
  simp only [SymInput.evs] at hns
  split at hns
  · rename_i hqb
    cases hns
    have hq := quiet_facts hqb
    intro ev hev he
    simp only [List.mem_singleton] at hev
    subst hev
    have hsub : v.subscriptions.get k ∈ v.subscriptions := List.get_mem _ _
    obtain ⟨hevt, hΓ⟩ := hq.subscriptions _ hsub
    have hps : (Ty.tuple [(v.subscriptions.get k).event]).isStructureFree = true := by
      have := (v.subscriptions.get k).wrap.ht; simp only [Ty.isStructureFree, Bool.and_eq_true] at this; exact this.1
    erw [Fun.fn_app _ hps he, Ty.up_down]
    exact Closure.ok_eval (eventDecl_some hi).1 _ (fun k hk => List.mem_append_left _ hk) (oks_free _ hΓ _) _
      (oks_free _ (by simp only [Ty.mentionsL, hevt]; rfl) _)
  · cases hns

theorem liveJ_onResponse [Runnable v] (hv : v.Reach P) {inp : SymInput L v shs n} {t : Ty}
    (hevs : ∀ i ns, inp.evs P i = some ns → responseEvs P v i t = some ns)
    (f : Fun (.fn [t] (.list v.event))) (hf : f.asSite ∈ P) (s : State v) (value : t.den0) {a : Step.Acc v}
    (h : Step.applyEvents { state := s } (f.fn (value, ())) = a) : inp.LiveJ P a := by
  refine liveJ_apply hv _ _ (fun i ns hi hns => ?_) h
  obtain ⟨-, -, ht, hs⟩ := responseEvs_some (hevs i ns hns)
  obtain ⟨hΓ, hev⟩ := hs _ (mem_sitesOf_self hf)
  have hps : (Ty.tuple [t]).isStructureFree = true := by
    have := f.ht; simp only [Ty.isStructureFree, Bool.and_eq_true] at this; exact this.1
  have hf' := f.ok_eval (okV := (· ∈ ns)) (eventDecl_some hi).1 hev (oks_free _ hΓ _)
  exact fn_events _ hps (value, ()) (hf' _ (oks_free _ (by simp [Ty.mentionsL, ht]) _))

theorem liveJ_response [Runnable v] (hv : v.Reach P) {k : Fin shs.length} {j : Fin n} {toT : Term .int} {valT : Term (L.sort _)}
    (hin : shs[k].onResponse.any ∈ P) (s : State v)
    (value : (responseTy shs[k].result shs[k].rejection).den0)
    (env : (Ty.tuple shs[k].responseΓ).den0) {a : Step.Acc v}
    (h : Step.applyEvents { state := s } ((shs[k].onResponse.fn env).fn (value, ())) = a) :
    (SymInput.response k j toT valT).LiveJ P a :=
  liveJ_onResponse hv (fun _ _ h => by simpa [SymInput.evs] using h) (shs[k].onResponse.fn env) hin s value h

end

end Tazuna.Smt
