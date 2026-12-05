import Tazuna.Trace.Run
import Tazuna.Semantics.Checked
import Tazuna.Semantics.BehaviorTarget

/-! The writer of a run whose steps take place (`TakenRun`): check's facts make every value it writes of a type that
encodes, so every line has its wire form (`Bind.enc`). Every type a run writes is one of the service's wire types,
whose values check found to encode; an answer's request is pending with the answer's type, since the step takes it. -/

namespace Tazuna.Trace

open Tazuna.Ir Tazuna.Ir.Step

section
variable {T : List TypeDecl} {v : ServiceV}

theorem wire_encodes {P : List AnySite} (chk : Ir.Checked P T v) {t : Ty}
    (ht : t ∈ v.wireTys) : t.encodes T = true := by
  have h := chk.wire
  simp only [ServiceV.wireOk, List.all_eq_true, Bool.and_eq_true] at h
  exact (h t ht).1.1

theorem pendingOf_mem {e : Ty} : (shs : List (PendingShape e)) → (id : Nat) → (x : Ty.alts (shs.map PendingShape.fields)) →
    ∃ sh ∈ shs, ∃ y, pendingOf shs id x = sh.pending id y
  | sh :: _, _, .inl x => ⟨sh, List.mem_cons_self, x, rfl⟩
  | _ :: shs, id, .inr y => by
    obtain ⟨sh, hsh, z, hz⟩ := pendingOf_mem shs id y
    exact ⟨sh, List.mem_cons_of_mem _ hsh, z, hz⟩

/-- A request a state can hold is one an external declares, with its name and types. -/
theorem atShapes_declared {p : Step.Pending v.event} (h : AtShapes (shapes v) p) : ∃ d, (p.external, d) ∈ v.declared ∧
    d.name = p.request.name ∧ d.types = p.request.input :: p.request.output :: p.request.rejection.toList := by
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
    simp only [requestShapes, requestShapesAt, List.mem_flatMap] at hr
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
    | command | query | source => simp at hr
  · simp at hsh

/-- A request a state can hold asks with types the service may request, which are wire types. -/
theorem atShapes_tys {p : Step.Pending v.event} (h : AtShapes (shapes v) p) :
    p.request.input ∈ v.wireTys ∧ p.request.output ∈ v.wireTys ∧ ∀ j, p.request.rejection = some j → j ∈ v.wireTys := by
  obtain ⟨d, hd, -, hts⟩ := atShapes_declared h
  have hdecl : ∀ t ∈ d.types, t ∈ v.wireTys := fun t ht => by
    simp only [ServiceV.wireTys]
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨(p.external, d), hd, ?_⟩))
    cases d <;> cases hrj : p.request.rejection <;> simp_all [DeclaredV.types]
  rw [hts] at hdecl
  exact ⟨hdecl _ (by simp), hdecl _ (by simp), fun j hj => hdecl _ (by simp [hj])⟩

end

section
variable (T : List TypeDecl) {v : ServiceV}

theorem finish_answers {s0 : State v} {r : Except Fault (Acc v)} {w : WireVal} :
    (finish T s0 r).outcome ≠ .halted (.answered w) ∧ (finish T s0 r).outcome ≠ .halted (.rejected w) := by
  rcases finish_outcome (T := T) s0 r with h | ⟨f, h⟩ <;> rw [h] <;> exact ⟨nofun, nofun⟩

/-- A step answers with a query's output and rejects with a command's rejection, which are wire types. -/
theorem step_outcome_tys (s : State v) (x : Input v) :
    (∀ w, (step T v s x).outcome = .halted (.answered w) → w.1 ∈ v.wireTys) ∧
      (∀ w, (step T v s x).outcome = .halted (.rejected w) → w.1 ∈ v.wireTys) := by
  have hc : ∀ i : Fin v.commands.length, (v.commands.get i).rejection ∈ v.wireTys := fun i => by
    exact ServiceV.wire_of_line (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.get_mem _ _,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)))
  have hq : ∀ i : Fin v.queries.length, (v.queries.get i).output ∈ v.wireTys := fun i => by
    exact ServiceV.wire_of_line (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.get_mem _ _,
      List.mem_cons_of_mem _ List.mem_cons_self⟩))
  refine step_cases T (fun r hb => ?_) fun _ _ =>
    ⟨fun w h => absurd h (finish_answers T).1, fun w h => absurd h (finish_answers T).2⟩
  have hk := done_inv T hb
  cases x with
  | command i caller input =>
    obtain ⟨w, rfl, -⟩ | ⟨b, j, rfl, -⟩ | ⟨f, rfl, -⟩ := hk
    · exact ⟨nofun, nofun⟩
    · exact ⟨nofun, fun w h => by cases h; exact hc i⟩
    · exact ⟨nofun, nofun⟩
  | query i caller input =>
    obtain ⟨w, rfl, -⟩ | ⟨o, rfl, -⟩ := hk
    · exact ⟨nofun, nofun⟩
    · exact ⟨fun w h => by cases h; exact hq i, nofun⟩
  | answer to w =>
    obtain ⟨t, value⟩ := w
    obtain ⟨rfl, -⟩ | ⟨p, e, rs, -, -, -, rfl⟩ := hk <;> exact ⟨nofun, nofun⟩
  | event => exact hk.elim
  | clock => obtain ⟨why, -, rfl⟩ | ⟨-, -, rfl⟩ := hk <;> exact ⟨nofun, nofun⟩

end

section
variable {T : List TypeDecl} {v : ServiceV} {P : List AnySite}

theorem caller_wire : v.caller ∈ v.wireTys := ServiceV.wire_of_line (what := "caller") (by simp [ServiceV.lineTypes])

theorem command_wire (i : Fin v.commands.length) : (v.commands.get i).input ∈ v.wireTys := by
  exact ServiceV.wire_of_line (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨_, List.get_mem _ _, List.mem_cons_self⟩)))

theorem query_wire (i : Fin v.queries.length) : (v.queries.get i).input ∈ v.wireTys := by
  exact ServiceV.wire_of_line (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.get_mem _ _, List.mem_cons_self⟩))

theorem subscribe_wire (i : Fin v.subscriptions.length) : (v.subscriptions.get i).event ∈ v.wireTys := by
  simp only [ServiceV.wireTys]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩)))

theorem key_wire (j : Fin v.machines.length) : (v.machines.get j).key ∈ v.wireTys := by
  simp only [ServiceV.wireTys]
  exact List.mem_append_right _ (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩)


/-- A step writes its out lines, its answer too once taken: its answer, its events and the requests it sends are of
wire types. -/
theorem step_writes (chk : Ir.Checked P T v) {s : State v} (hinv : PendingInv P s) (x : Input v)
    (answerTo : Option String) (hx : answerTo.isSome → (step T v s x).outcome.taken = true) :
    (step T v s x).Writes T answerTo where
  answer h := ⟨hx h, fun w h => wire_encodes chk ((step_outcome_tys T s x).1 w h),
    fun w h => wire_encodes chk ((step_outcome_tys T s x).2 w h)⟩
  event := wire_encodes chk (ServiceV.wire_of_line (what := "event") (by simp [ServiceV.lineTypes]))
  out o ho := by
    obtain ⟨p, hp, rfl⟩ := step_outsWait T s x o ho
    exact wire_encodes chk (atShapes_tys ((step_inv T chk.sites chk.reach s hinv x).shaped p hp)).1

/-- An input's in line, and what writing it leaves the run. -/
structure InLine where
  line : Line
  names : Bind
  requests : Nat
  /-- The name of the request whose answer the step's out lines write: a command's or a query's. -/
  answerTo : Option String

/-- An input's in line: what scenarios and the traces explore and search write share, so the two cannot write an input
differently. A request's id is the count of requests so far; an answer names the request by the name the trace gave
its wire id, and the step finds that request pending with the answer's type unless it refuses the answer. -/
def Run.inLine (chk : Ir.Checked P T v) (run : Run v) (hinv : PendingInv P run.state) :
    (x : Input v) → (step T v run.state x).outcome ≠ .halted (.refused .unmatched) → InLine
  | .command i caller input, _ => request (v.commands.get i).name caller ⟨_, input⟩ (command_wire i)
  | .query i caller input, _ => request (v.queries.get i).name caller ⟨_, input⟩ (query_wire i)
  | .answer to ⟨ty, value⟩, hm =>
    match hp : run.state.pending.find? (·.id == to) with
    | none => (hm (by rw [step_unmatched T fun p h => by rw [hp] at h; cases h])).elim
    | some p =>
      match hty : Ty.same ty (answerTy p.request.output p.request.rejection) with
      | none => (hm (by rw [step_unmatched T fun p' h => by rw [hp] at h; cases h; exact hty])).elim
      | some ⟨h⟩ =>
        have hs := atShapes_tys (hinv.shaped p (List.mem_of_find?_eq_some hp))
        let (ns, w) := run.names.wire p.id
        let (ns, a) := ns.answerWire T p.request.output (wire_encodes chk hs.2.1) p.request.rejection
          (fun j hj => wire_encodes chk (hs.2.2 j hj)) (h ▸ value)
        ⟨.answer run.state.now w a, ns, run.requests, none⟩
  | .event i value, _ =>
    let sub := v.subscriptions.get i
    let (ns, w) := run.names.enc T (wire_encodes chk (subscribe_wire i)) value
    ⟨.event run.state.now (v.eventName sub) w, ns, run.requests, none⟩
  | .clock t none, _ => ⟨.clock t none, run.names, run.requests, none⟩
  | .clock t (some tm), _ =>
    let (ns, w) := run.names.enc T (wire_encodes chk (key_wire tm.machine)) tm.key
    ⟨.clock t (some ((v.machines.get tm.machine).name, w)), ns, run.requests, none⟩
where
  request (name : String) (caller : v.caller.den0) (value : WireVal) (hv : value.1 ∈ v.wireTys) : InLine :=
    let id := toString (run.requests + 1)
    let (ns, c) := run.names.enc T (wire_encodes chk caller_wire) caller
    let (ns, i) := ns.enc T (wire_encodes chk hv) value.2
    ⟨.request run.state.now id name c i, ns, run.requests + 1, some id⟩

/-- One input whose step takes place, written as its in line, run, and its out lines. -/
def Run.input (chk : Ir.Checked P T v) (run : Run v) (hinv : PendingInv P run.state) (x : Input v)
    (hx : (step T v run.state x).outcome.taken = true) : Run v :=
  let i := run.inLine chk hinv x fun h => by rw [h] at hx; cases hx
  ({ run with names := i.names, requests := i.requests } : Run v).finish' T v x i.line i.answerTo
    (step_writes chk hinv x _ fun _ => hx)

/-- The writer's run of inputs whose steps take place, from the run `w` on. -/
def runOf (chk : Ir.Checked P T v) : (w : Run v) → PendingInv P w.state → (xs : List (Input v)) →
    TakenRun T w.state xs → Run v
  | w, _, [], _ => w
  | w, hinv, x :: xs, ⟨hx, hxs⟩ =>
    runOf chk (w.input chk hinv x hx) (step_inv T chk.sites chk.reach w.state hinv x) xs hxs

theorem runOf_state (chk : Ir.Checked P T v) : (w : Run v) → (hinv : PendingInv P w.state) → (xs : List (Input v)) →
    (h : TakenRun T w.state xs) → (runOf chk w hinv xs h).state = (run T v w.state xs).1
  | _, _, [], _ => by simp [runOf, run]
  | w, hinv, x :: xs, ⟨hx, hxs⟩ =>
    (runOf_state chk (w.input chk hinv x hx) (step_inv T chk.sites chk.reach w.state hinv x) xs hxs).trans
      (by simp [run]; rfl)

theorem runOf_inv (chk : Ir.Checked P T v) : (w : Run v) → (hinv : PendingInv P w.state) → (xs : List (Input v)) →
    (h : TakenRun T w.state xs) → PendingInv P (runOf chk w hinv xs h).state
  | _, hinv, [], _ => hinv
  | w, hinv, x :: xs, ⟨_, hxs⟩ => runOf_inv chk _ (step_inv T chk.sites chk.reach w.state hinv x) xs hxs

/-- The trace of a run from the initial state whose steps take place: what explore, search and test write, in the
format of snapshots. -/
def traceOf (chk : Ir.Checked P T v) (xs : List (Input v)) (h : TakenRun T (State.init v) xs) : TraceFile :=
  ⟨v.name, (runOf chk { state := State.init v } init_inv xs h).lines⟩

end

end Tazuna.Trace
