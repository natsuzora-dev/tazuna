import Tazuna.Trace.Run
import Tazuna.Semantics.Checked
import Tazuna.Semantics.BehaviorTarget

namespace Tazuna.Trace

variable {T : Ir.TypeTable}

open Tazuna.Ir Tazuna.Ir.Step

section
variable {v : ServiceV T}

theorem wire_encodes {P : List (AnySite T)} {W : NodeRef → Prop} (chk : Ir.Checked P W v) {t : Ty}
    (ht : t ∈ v.wireTys) : t.encodes T = true := by
  have h := chk.wire
  simp only [ServiceIn.wireOk, List.all_eq_true, Bool.and_eq_true] at h
  exact (h t ht).1

theorem pendingOf_mem {e : Ty} : {k : Nat} → (shs : List (PendingShape T e)) → (id : Nat) → (x : Ty.alts T (pendingAlts k shs)) →
    ∃ sh ∈ shs, ∃ y, pendingOf shs id x = sh.pending id y
  | _, sh :: _, _, .inl x => ⟨sh, List.mem_cons_self, x, rfl⟩
  | _, _ :: shs, id, .inr y => by
    obtain ⟨sh, hsh, z, hz⟩ := pendingOf_mem shs id y
    exact ⟨sh, List.mem_cons_of_mem _ hsh, z, hz⟩

theorem atShapes_declared {p : Step.Pending T v.event} (h : AtShapes (shapes v) p) : ∃ d, (p.external, d) ∈ v.declared ∧
    d.name = p.request.name ∧ d.types = p.request.payload :: p.request.result :: p.request.rejection.toList := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨sh, hsh, y, hy⟩ := pendingOf_mem _ _ x
  rw [hx] at hy
  rw [hy]
  simp only [PendingShape.pending]
  replace hsh := allShapes_of_mem hsh
  simp only [allShapes, List.mem_flatMap] at hsh
  obtain ⟨⟨ks, snd, sites⟩, -, hsh⟩ := hsh
  split at hsh
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hsh
    simp only [externalShapes, externalShapesAt, List.mem_flatMap] at hr
    obtain ⟨⟨o, d⟩, hd, hr⟩ := hr
    cases d with
    | externalCommand n i o' j =>
      obtain ⟨⟨aΓ, a⟩, -, hr⟩ := List.mem_filterMap.1 hr
      split at hr
      · cases hr; exact ⟨_, hd, rfl, rfl⟩
      · cases hr
    | externalQuery n i o' f =>
      obtain ⟨_, -, hr⟩ := List.mem_flatMap.1 hr
      obtain ⟨⟨aΓ, a⟩, -, hr⟩ := List.mem_filterMap.1 hr
      split at hr
      · cases hr; exact ⟨_, hd, rfl, rfl⟩
      · cases hr
    | command | query | ownCommand | ownQuery | topic => simp at hr
  · simp at hsh

theorem atShapes_tys {p : Step.Pending T v.event} (h : AtShapes (shapes v) p) :
    p.request.payload ∈ v.wireTys ∧ p.request.result ∈ v.wireTys ∧ ∀ j, p.request.rejection = some j → j ∈ v.wireTys := by
  obtain ⟨d, hd, -, hts⟩ := atShapes_declared h
  have hdecl : ∀ t ∈ d.types, t ∈ v.wireTys := fun t ht => by
    simp only [ServiceIn.wireTys]
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨(p.external, d), hd, ?_⟩))
    cases d with
    | ownCommand x =>
      exact absurd x.decide.ht (by simp [Side.commandContext,
        Ty.ownCommandContext])
    | ownQuery x =>
      exact absurd x.resolve.ht (by simp [Side.queryContext,
        Ty.ownQueryContext])
    | _ => cases hrj : p.request.rejection <;> simp_all [DeclaredV.types]
  rw [hts] at hdecl
  exact ⟨hdecl _ (by simp), hdecl _ (by simp), fun j hj => hdecl _ (by simp [hj])⟩

end

section
variable {v : ServiceV T}

theorem finish_responds [Runnable v] {s0 : State v} {r : Acc v} {w : WireVal T} :
    (finish s0 r).outcome ≠ .halted (.resolved w) ∧ (finish s0 r).outcome ≠ .halted (.rejected w) := by
  rcases finish_outcome s0 r with h | ⟨f, h⟩ <;> rw [h] <;> exact ⟨nofun, nofun⟩

theorem step_outcome_tys [Runnable v] (s : State v) (x : Input v) :
    (∀ w, (step v s x).outcome = .halted (.resolved w) → w.1 ∈ v.wireTys) ∧
      (∀ w, (step v s x).outcome = .halted (.rejected w) → w.1 ∈ v.wireTys) := by
  have hc : ∀ i : Fin v.commands.length, (v.commands.get i).rejection ∈ v.wireTys := fun i => by
    exact ServiceIn.wire_of_line (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.get_mem _ _, List.mem_cons_of_mem _ List.mem_cons_self⟩)))))
  have hq : ∀ i : Fin v.queries.length, (v.queries.get i).result ∈ v.wireTys := fun i => by
    exact ServiceIn.wire_of_line (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨_, List.get_mem _ _, List.mem_cons_of_mem _ List.mem_cons_self⟩))))
  refine step_cases (fun r hb => ?_) fun _ _ =>
    ⟨fun w h => absurd h (finish_responds).1, fun w h => absurd h (finish_responds).2⟩
  have hk := done_inv hb
  cases x with
  | command i caller payload =>
    obtain ⟨w, rfl, -⟩ | ⟨b, j, rfl, -⟩ | ⟨f, rfl, -⟩ := hk
    · exact ⟨nofun, nofun⟩
    · exact ⟨nofun, fun w h => by cases h; exact hc i⟩
    · exact ⟨nofun, nofun⟩
  | query i caller payload =>
    obtain ⟨w, rfl, -⟩ | ⟨o, rfl, -⟩ := hk
    · exact ⟨nofun, nofun⟩
    · exact ⟨fun w h => by cases h; exact hq i, nofun⟩
  | response to w =>
    obtain ⟨t, value⟩ := w
    obtain ⟨rfl, -⟩ | ⟨p, e, rs, -, -, -, rfl⟩ := hk <;> exact ⟨nofun, nofun⟩
  | event => exact hk.elim
  | clock | timer => obtain ⟨-, rfl⟩ | ⟨-, -, rfl⟩ := hk <;> exact ⟨nofun, nofun⟩

end

section
variable {v : ServiceV T} {P : List (AnySite T)} {W : NodeRef → Prop}

theorem caller_wire : v.caller ∈ v.wireTys := ServiceIn.wire_of_line (what := "caller") (by simp [ServiceIn.lineTypes])

theorem command_wire (i : Fin v.commands.length) : (v.commands.get i).payload ∈ v.wireTys := by
  exact ServiceIn.wire_of_line (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.get_mem _ _, List.mem_cons_self⟩)))))

theorem query_wire (i : Fin v.queries.length) : (v.queries.get i).payload ∈ v.wireTys := by
  exact ServiceIn.wire_of_line (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨_, List.get_mem _ _, List.mem_cons_self⟩))))

theorem subscribe_wire (i : Fin v.subscriptions.length) : (v.subscriptions.get i).event ∈ v.wireTys := by
  simp only [ServiceIn.wireTys]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩)))

theorem key_wire (j : Fin v.machines.length) : (v.machines.get j).key ∈ v.wireTys := by
  simp only [ServiceIn.wireTys]
  exact List.mem_append_right _ (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩)


theorem step_writes [Runnable v] (chk : Ir.Checked P W v) {s : State v} (hinv : PendingInv P s) (x : Input v)
    (responseTo : Option String) (hx : responseTo.isSome → (step v s x).outcome.taken = true) :
    (step v s x).Writes responseTo where
  response h := ⟨hx h, fun w h => wire_encodes chk ((step_outcome_tys s x).1 w h),
    fun w h => wire_encodes chk ((step_outcome_tys s x).2 w h)⟩
  event := wire_encodes chk (ServiceIn.wire_of_line (what := "event") (by simp [ServiceIn.lineTypes]))
  out o ho := by
    obtain ⟨p, hp, rfl⟩ := step_outsWait s x o ho
    exact wire_encodes chk (atShapes_tys ((step_inv chk.sites chk.reach s hinv x).shaped p hp)).1

structure InLine where
  line : Line
  names : PartialBinding
  requests : Nat
  responseTo : Option String

def Recording.inLine [Runnable v] (chk : Ir.Checked P W v) (run : Recording v) (hinv : PendingInv P run.state) :
    (x : Input v) → (step v run.state x).outcome ≠ .halted (.notEnabled .unmatched) → InLine
  | .command i caller payload, _ => request (v.commands.get i).name caller ⟨_, payload⟩ (command_wire i)
  | .query i caller payload, _ => request (v.queries.get i).name caller ⟨_, payload⟩ (query_wire i)
  | .response to ⟨ty, value⟩, hm =>
    match hp : run.state.pending.find? (·.id == to) with
    | none => (hm (by rw [step_unmatched fun p h => by rw [hp] at h; cases h])).elim
    | some p =>
      match hty : Ty.same ty (responseTy p.request.result p.request.rejection) with
      | none => (hm (by rw [step_unmatched fun p' h => by rw [hp] at h; cases h; exact hty])).elim
      | some ⟨h⟩ =>
        have hs := atShapes_tys (hinv.shaped p (List.mem_of_find?_eq_some hp))
        let (ns, w) := run.names.wire p.id
        let (ns, a) := ns.responseWire p.request.result (wire_encodes chk hs.2.1) p.request.rejection
          (fun j hj => wire_encodes chk (hs.2.2 j hj)) (h ▸ value)
        ⟨.response w a, ns, run.requests, none⟩
  | .event i value, _ =>
    let sub := v.subscriptions.get i
    let (ns, w) := run.names.enc (wire_encodes chk (subscribe_wire i)) value
    ⟨.event sub.declaredBy sub.name w, ns, run.requests, none⟩
  | .clock n, _ => ⟨.clock n, run.names, run.requests, none⟩
  | .timer tm, _ =>
    let (ns, w) := run.names.enc (wire_encodes chk (key_wire tm.machine)) tm.key
    ⟨.timer (v.machines.get tm.machine).name w, ns, run.requests, none⟩
where
  request (name : String) (caller : v.caller.den0 T) (value : WireVal T) (hv : value.1 ∈ v.wireTys) : InLine :=
    let id := toString (run.requests + 1)
    let (ns, c) := run.names.enc (wire_encodes chk caller_wire) caller
    let (ns, i) := ns.enc (wire_encodes chk hv) value.2
    ⟨.request id name c i, ns, run.requests + 1, some id⟩

theorem responseWire_canonical (b : PartialBinding) (to : String) (o : Ty) (ho : o.encodes T = true) :
    (rj : Option Ty) → (hj : ∀ j, rj = some j → j.encodes T = true) → (x : (responseTy o rj).den0 T) →
    ∀ w ∈ (Line.response to (b.responseWire o ho rj hj x).2).payloads, w.Canonical
  | some _, _, .inl (x, ()) => by
    simp only [PartialBinding.responseWire, Line.payloads, List.mem_singleton, forall_eq]
    exact b.enc_canonical (t := o) ho x
  | some j, hj, .inr (.inl (x, ())) => by
    simp only [PartialBinding.responseWire, Line.payloads, List.mem_singleton, forall_eq]
    exact b.enc_canonical (t := j) (hj j rfl) x
  | none, _, x => by simp [PartialBinding.responseWire, Line.payloads, PartialBinding.enc_canonical]

theorem Recording.inLine_canonical [Runnable v] (chk : Ir.Checked P W v) (run : Recording v)
    (hinv : PendingInv P run.state)
    (x : Input v) (hm : (step v run.state x).outcome ≠ .halted (.notEnabled .unmatched)) :
    ∀ w ∈ (run.inLine chk hinv x hm).line.payloads, w.Canonical := by
  cases x with
  | command | query =>
    simp [Recording.inLine, Recording.inLine.request, Line.payloads, PartialBinding.enc_canonical]
  | response to wv =>
    obtain ⟨ty, value⟩ := wv
    simp only [Recording.inLine]
    split
    · rename_i hp
      exact (hm (by rw [step_unmatched fun p h => by rw [hp] at h; cases h])).elim
    · rename_i p hp
      split
      · rename_i hty
        exact (hm (by rw [step_unmatched fun p' h => by rw [hp] at h; cases h; exact hty])).elim
      · exact responseWire_canonical _ _ _ _ _ _ _
  | event | timer => simp [Recording.inLine, Line.payloads, PartialBinding.enc_canonical]
  | clock => simp [Recording.inLine, Line.payloads]

def Recording.input [Runnable v] (chk : Ir.Checked P W v) (run : Recording v) (hinv : PendingInv P run.state)
    (x : Input v)
    (hx : (step v run.state x).outcome.taken = true) : Recording v :=
  let i := run.inLine chk hinv x fun h => by rw [h] at hx; cases hx
  ({ run with names := i.names, requests := i.requests } : Recording v).finish' v x i.line i.responseTo
    (step_writes chk hinv x _ fun _ => hx)

def runOf [Runnable v] (chk : Ir.Checked P W v) : (w : Recording v) → PendingInv P w.state → (xs : List (Input v)) →
    TakenRun w.state xs → Recording v
  | w, _, [], _ => w
  | w, hinv, x :: xs, ⟨hx, hxs⟩ =>
    runOf chk (w.input chk hinv x hx) (step_inv chk.sites chk.reach w.state hinv x) xs hxs

theorem runOf_state [Runnable v] (chk : Ir.Checked P W v) : (w : Recording v) → (hinv : PendingInv P w.state) →
    (xs : List (Input v)) →
    (h : TakenRun w.state xs) → (runOf chk w hinv xs h).state = (run v w.state xs).1
  | _, _, [], _ => by simp [runOf, run]
  | w, hinv, x :: xs, ⟨hx, hxs⟩ =>
    (runOf_state chk (w.input chk hinv x hx) (step_inv chk.sites chk.reach w.state hinv x) xs hxs).trans
      (by simp [run]; rfl)

theorem runOf_inv [Runnable v] (chk : Ir.Checked P W v) : (w : Recording v) → (hinv : PendingInv P w.state) →
    (xs : List (Input v)) →
    (h : TakenRun w.state xs) → PendingInv P (runOf chk w hinv xs h).state
  | _, hinv, [], _ => hinv
  | w, hinv, x :: xs, ⟨_, hxs⟩ => runOf_inv chk _ (step_inv chk.sites chk.reach w.state hinv x) xs hxs

def traceOf [Runnable v] (chk : Ir.Checked P W v) (xs : List (Input v)) (h : TakenRun (State.init v) xs) : TraceFile :=
  ⟨v.name, (runOf chk { state := State.init v } init_inv xs h).lines⟩

end

end Tazuna.Trace
