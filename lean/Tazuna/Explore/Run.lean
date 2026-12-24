import Tazuna.Explore.Settled
import Std.Data.DHashMap

/-! `bfs` as it runs. Nearly every input tried ends in a refusal, which leaves the node where it is, and most refusals rest
on the input alone, so they are the same at every node. -/

namespace Tazuna.Explore

variable {T : Ir.Program}

open Tazuna.Ir Tazuna.Ir.Step

variable {v : ServiceV T} {sc : Tries T}

/-- What a refusal that rests on the input alone adds to the search: its response's classes and its kind. -/
abbrev Refusal := List BehaviorTarget × InputKind

def refusal (v : ServiceV T) : Input v → Option Refusal
  | .command i caller payload =>
    let c := v.commands.get i
    (admit c.callers c.validates caller payload).map fun w =>
      (responseClasses v (.command i caller payload) (.halted (.invalid w)), .command c.name (kindVariant _ payload))
  | .query i caller payload =>
    let q := v.queries.get i
    (admit q.callers q.validates caller payload).map fun w =>
      (responseClasses v (.query i caller payload) (.halted (.invalid w)), .query q.name (kindVariant _ payload))
  | .response .. | .event .. | .clock _ | .timer _ => none

/-- Inputs to run at a node, and how many more would add nothing to the search but their count. -/
structure Asked (v : ServiceV T) where
  run : List (Input v)
  same : Nat

/-- The inputs, but for each whose refusal an earlier one has. -/
def Asked.of (xs : List (Input v)) (had : List Refusal) : Asked v :=
  match xs with
  | [] => ⟨[], 0⟩
  | x :: xs => match refusal v x with
    | some r => if had.contains r then let a := of xs had; ⟨a.run, a.same + 1⟩ else let a := of xs (r :: had); ⟨x :: a.run, a.same⟩
    | none => let a := of xs had; ⟨x :: a.run, a.same⟩

/-- The commands and queries to run where values are drawn from `d`. -/
def AskedAt (v : ServiceV T) (sc : Tries T) (d : Drawn) := { a : Asked v // a = .of (asked v sc d) [] }

abbrev Askeds (v : ServiceV T) (sc : Tries T) := Std.DHashMap Drawn (AskedAt v sc)

def Askeds.at (as : Askeds v sc) (d : Drawn) : AskedAt v sc d × Askeds v sc :=
  match as.get? d with
  | some a => (a, as)
  | none => let a : AskedAt v sc d := ⟨_, rfl⟩; (a, as.insert d a)

/-- Whether a step with the result leaves its node where it is: it halts, no fault, and shows no id a step made. -/
def stays (x : Input v) (r : Stepped v) : Bool := match r.outcome with
  | .accepted | .halted (.fault _) => false
  | .halted _ => (r.shownIds x).all IdV.isNamed

def visitRun [Runnable v] (w : Written) (cap k i : Nat) (ps : List (Input v)) (n : Node v) (nk : ErlangTerm)
    (st : BfsState v) (x : Input v) : BfsState v :=
  let r := step v n.state x
  let mv := if stays x r then ⟨r, [], none⟩ else moveOf w n x r
  record cap k i ps nk st x mv (mv.next.map fun n' => (n', n'.key)) (inputKind v n.state x)

/-- The search's state with `m` more steps counted. -/
def addSteps (st : BfsState v) (m : Nat) : BfsState v := { st with stepsRun := st.stepsRun + m }

def levelRun [Runnable v] (w : Written) (sc : Tries T) (cap k : Nat) (st : BfsState v) (as : Askeds v sc) (lo hi : Nat) :
    BfsState v × Askeds v sc :=
  (List.range' lo (hi - lo)).foldl (fun (st, as) i => match st.nodes[i]? with
    | some (n, ps) =>
      let nk := n.key
      let d := n.drawn sc
      let (a, as) := as.at d
      let st := a.1.run.foldl (visitRun w cap k i ps n nk) st
      let st := (arriving sc n d).foldl (visitRun w cap k i ps n nk) st
      (addSteps st a.1.same, as)
    | none => (st, as)) (st, as)

def levelsRun [Runnable v] (w : Written) (sc : Tries T) (depth cap k : Nat) (st : BfsState v) (as : Askeds v sc)
    (lo hi : Nat) (sizes : Array Nat) : Levels v :=
  if k < depth then
    if lo = hi then ⟨st, sizes, k, .exhausted⟩
    else
      let (st', as) := levelRun w sc cap k st as lo hi
      let sizes := sizes.push (st'.nodes.size - hi)
      if st'.full then ⟨st', sizes, k + 1, .maxStates⟩
      else levelsRun w sc depth cap (k + 1) st' as hi st'.nodes.size sizes
  else ⟨st, sizes, k, if lo = hi then .exhausted else .maxDepth⟩
termination_by depth - k

/-- `bfs` as it runs (`bfsRun_eq`). -/
def bfsRun (v : ServiceV T) [Runnable v] (w : Written) (sc : Tries T) (depth cap : Nat) : Found v :=
  let st0 := BfsState.init v
  foundOf (levelsRun w sc depth cap 0 st0 {} 0 st0.nodes.size #[st0.nodes.size])

variable {w : Written}

section Visit
variable [Runnable v] {cap k i : Nat} {ps : List (Input v)} {n : Node v} {st : BfsState v} {x : Input v}

/-- A step that leaves its node where it is halts, breaks no deadline and reaches no node of another key. -/
theorem stays_move (chk : Ir.Checked v) (hn : Settled n) (h : stays x (step v n.state x) = true) :
    (∃ hh, step v n.state x = ⟨haltState n.state hh, .halted hh, [], []⟩) ∧ (move w n x).broken = [] ∧
      ∀ n', (move w n x).next = some n' → n'.key = n.key := by
  cases hb : begin n.state x with
  | cascade a =>
    have hr : step v n.state x = finish n.state a := by simp only [step, hb, Begun.finish_cascade]
    rw [hr] at h
    unfold finish ended at h
    split at h <;> (try split at h) <;> simp [stays] at h
  | done hh =>
    have hr := step_done hb
    have hids : ((step v n.state x).shownIds x).all IdV.isNamed = true := by
      rw [hr] at h ⊢
      cases hh <;> first | exact h | cases h
    have hst := hn.halted (r := step v n.state x) (by rw [hr]; cases hh <;> rfl) (by rw [hr]; cases hh <;> rfl)
      (by rw [hr]) hids
    refine ⟨⟨hh, hr⟩, by rw [move, moveOf, hst.1], fun n' hn' => ?_⟩
    rcases move_next_taken_or hn' with ht | rfl
    · rw [move_next_taken hn' ht, hst.1, hst.2, hr]
      cases hh <;> first | rfl | exact hn.below.key_bump chk
    · rfl

theorem visitRun_eq (chk : Ir.Checked v) (hn : Settled n) (hk : st.seen.contains n.key = true) :
    visitRun w cap k i ps n n.key st x = visit w cap k i ps n n.key st x := by
  unfold visitRun visit
  dsimp only
  cases h : stays x (step v n.state x) with
  | false => rfl
  | true =>
    obtain ⟨⟨hh, hr⟩, hb, hkey⟩ := stays_move (w := w) chk hn h
    have hkeep : keep cap ps x st ((move w n x).next.map fun n' => (n', n'.key)) = keep cap ps x st none := by
      cases hm : (move w n x).next with
      | none => rfl
      | some n' => simp [keep, hkey n' hm, hk]
    have hres : (move w n x).result = step v n.state x := rfl
    simp only [↓reduceIte, record, Option.map_none, hkeep, hb, hres, hr]
    cases inputKind v n.state x <;> rfl

omit [Runnable v] in
theorem record_seen {cap k i : Nat} {ps : List (Input v)} {nk : ErlangTerm} {st : BfsState v} {x : Input v} {mv : Move v}
    {next : Option (Node v × ErlangTerm)} {kind : Option InputKind} {key : ErlangTerm} (h : st.seen.contains key = true) :
    (record cap k i ps nk st x mv next kind).seen.contains key = true := by
  simp only [record]
  cases next with
  | none => exact h
  | some q =>
    simp only [keep]
    split
    · exact h
    · split
      · exact h
      · simp [Std.HashSet.contains_insert, h]

/-- Whether the search has all that the refusal adds, at the node of key `nk`. -/
def Had (nk : ErlangTerm) (st : BfsState v) (r : Refusal) : Prop :=
  (∀ c ∈ r.1, st.classes.has c = true) ∧ r.2 ∈ kindsAt st.pairOut nk

omit [Runnable v] in
theorem had_record {nk : ErlangTerm} {r : Refusal} {mv : Move v} {next : Option (Node v × ErlangTerm)} {kind : Option InputKind}
    (h : Had nk st r) : Had nk (record cap k i ps nk st x mv next kind) r := by
  refine ⟨fun c hc => (foldl_addHit _ _ st.classes).1 c (h.1 c hc), ?_⟩
  simp only [record]
  cases kind with
  | none => exact h.2
  | some b =>
    simp only
    split
    · exact h.2
    · exact mem_kindsAt_append h.2

theorem step_refused {r : Refusal} (h : refusal v x = some r) : ∃ why, step v n.state x = ⟨n.state, .halted (.invalid why), [], []⟩ ∧
    responseClasses v x (.halted (.invalid why)) = r.1 ∧ inputKind v n.state x = some r.2 := by
  cases x with
  | command i caller payload =>
    obtain ⟨why, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨why, step_done (h := .invalid why) (by simp only [begin, ha]), rfl, rfl⟩
  | query i caller payload =>
    obtain ⟨why, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨why, step_done (h := .invalid why) (by simp only [begin, execQuery, ha]), rfl, rfl⟩
  | _ => cases h

theorem visitRun_addSteps {nk : ErlangTerm} {m : Nat} :
    visitRun w cap k i ps n nk (addSteps st m) x = addSteps (visitRun w cap k i ps n nk st x) m := by
  simp only [visitRun, record, addSteps, BfsState.mk.injEq]
  exact ⟨rfl, rfl, trivial, trivial, trivial, rfl, by omega, rfl, rfl⟩

theorem foldl_addSteps {nk : ErlangTerm} {m : Nat} : (xs : List (Input v)) → (st : BfsState v) →
    xs.foldl (visitRun w cap k i ps n nk) (addSteps st m) = addSteps (xs.foldl (visitRun w cap k i ps n nk) st) m
  | [], _ => rfl
  | x :: xs, st => by rw [List.foldl_cons, visitRun_addSteps, foldl_addSteps xs, List.foldl_cons]

omit [Runnable v] in
theorem foldl_addHit_had {κ : Type} [BEq κ] {hit : Hit v} : (l : List κ) → (hs : Hits κ v) → (∀ c ∈ l, hs.has c = true) →
    l.foldl (addHit hit) hs = hs
  | [], _, _ => rfl
  | c :: l, hs, h => by
    rw [List.foldl_cons, addHit, ite_eq_left (h c List.mem_cons_self)]
    exact foldl_addHit_had l hs fun c hc => h c (List.mem_cons_of_mem _ hc)

theorem visitRun_refused {nk : ErlangTerm} {r : Refusal} (h : refusal v x = some r) :
    Had nk (visitRun w cap k i ps n nk st x) r ∧
      (Had nk st r → visitRun w cap k i ps n nk st x = addSteps st 1) := by
  obtain ⟨why, hs, hc, hk⟩ := step_refused (n := n) h
  have hst : stays x (step v n.state x) = true := by
    rw [hs]; cases x <;> rfl
  have hcl : classes v x (step v n.state x) = r.1 := by
    rw [hs, ← hc]
    simp only [classes, List.map_nil, List.append_nil]
    cases x <;> exact List.append_nil _
  constructor
  · refine ⟨fun c hc => (foldl_addHit _ _ st.classes).2 c ?_, ?_⟩
    · rw [hst]; exact hcl ▸ hc
    · have ht : (step v n.state x).outcome.taken = true := by rw [hs]; rfl
      simp only [visitRun, record, hst, hk, ↓reduceIte, ht, Bool.not_true, Bool.false_or]
      by_cases hin : (kindsAt st.pairOut nk).contains r.2 = true
      · rw [ite_eq_left hin]; exact List.contains_iff_mem.1 hin
      · rw [ite_eq_right hin]; exact mem_kindsAt_append_self
  · intro hh
    have hkeep : (kindsAt st.pairOut nk).contains r.2 = true := List.contains_iff_mem.2 hh.2
    have hcs := foldl_addHit_had (hit := ⟨k + 1, ps, x⟩) r.1 st.classes hh.1
    simp only [visitRun, record, hst, hk, ↓reduceIte, hcl, hcs, Option.map_none, keep, List.foldl_nil]
    simp only [hs, Outcome.taken, hkeep, Bool.or_true, ↓reduceIte, addSteps]

theorem Asked.of_run {nk : ErlangTerm} : (xs : List (Input v)) → (had : List Refusal) → (st : BfsState v) → (∀ r ∈ had, Had nk st r) →
    xs.foldl (visitRun w cap k i ps n nk) st =
      addSteps ((Asked.of xs had).run.foldl (visitRun w cap k i ps n nk) st) (Asked.of xs had).same
  | [], _, _, _ => rfl
  | x :: xs, had, st, h => by
    have hmono : ∀ r ∈ had, Had nk (visitRun w cap k i ps n nk st x) r := fun r hr => had_record (h r hr)
    rw [Asked.of, List.foldl_cons]
    cases hx : refusal v x with
    | none => exact of_run xs had _ hmono
    | some r =>
      obtain ⟨h1, h2⟩ := visitRun_refused (w := w) (cap := cap) (k := k) (i := i) (ps := ps) (n := n) (st := st) (nk := nk) hx
      dsimp only
      split
      · rename_i hc
        rw [h2 (h r (List.contains_iff_mem.1 hc)), foldl_addSteps, of_run xs had st h]
        simp only [addSteps, BfsState.mk.injEq, true_and, and_true]; omega
      · exact of_run xs (r :: had) _ fun r' hr' => (List.mem_cons.1 hr').elim (fun e => e ▸ h1) (hmono r')

/-- A node's visits as `levelRun` makes them are `level`'s. -/
theorem node_run (chk : Ir.Checked v) (hn : Settled n) (hk : st.seen.contains n.key = true) (a : AskedAt v sc (n.drawn sc)) :
    addSteps ((arriving sc n (n.drawn sc)).foldl (visitRun w cap k i ps n n.key)
      (a.1.run.foldl (visitRun w cap k i ps n n.key) st)) a.1.same =
      (inputsOf sc n).foldl (visit w cap k i ps n n.key) st := by
  have hsame : ∀ (xs : List (Input v)) (st : BfsState v), st.seen.contains n.key = true →
      xs.foldl (visitRun w cap k i ps n n.key) st = xs.foldl (visit w cap k i ps n n.key) st := by
    intro xs
    induction xs with
    | nil => exact fun _ _ => rfl
    | cons x xs ih =>
      intro st hk
      rw [List.foldl_cons, List.foldl_cons, ← visitRun_eq chk hn hk]
      exact ih _ (record_seen hk)
  obtain ⟨_, rfl⟩ := a
  rw [← hsame _ _ hk, inputsOf, List.foldl_append, Asked.of_run (asked v sc (n.drawn sc)) [] st nofun, foldl_addSteps]

end Visit

section Levels
variable [Runnable v]

/-- What `levelRun` takes of the search's state: its nodes are settled and their keys seen. -/
def Kept (st : BfsState v) : Prop := ∀ i (h : i < st.nodes.size), Settled (st.nodes[i]).1 ∧ st.seen.contains (st.nodes[i]).1.key = true

theorem visit_kept (chk : Ir.Checked v) (hv : v.Equivariant) {cap k i : Nat} {ps : List (Input v)} {n : Node v} {st : BfsState v}
    {x : Input v} (h : Kept st) (hn : Settled n) (hx : x ∈ inputsOf sc n) : Kept (visit w cap k i ps n n.key st x) := by
  have hseen := (keep_spec (cap := cap) (ps := ps) (x := x) (st := st) (move w n x).next).1
  intro j hj
  unfold visit record at hj ⊢
  dsimp only at hj ⊢
  rcases keep_cases (cap := cap) (ps := ps) (x := x) (st := st) (move w n x).next with he | ⟨n', hn', -, he, hs⟩
  · simp only [he] at hj ⊢
    exact (h j hj).imp_right (hseen _)
  · simp only [he, hs] at hj ⊢
    by_cases hlt : j < st.nodes.size
    · rw [Array.getElem_push_lt hlt]
      exact (h j hlt).imp_right fun h => by simp [Std.HashSet.contains_insert, h]
    · obtain rfl : j = st.nodes.size := by simp at hj; omega
      rw [Array.getElem_push_eq]
      exact ⟨hn.next chk hv hx hn', by simp [Std.HashSet.contains_insert]⟩

theorem levelRun_eq (chk : Ir.Checked v) (hv : v.Equivariant) {cap k lo hi : Nat} {st : BfsState v} (h : Kept st)
    (as : Askeds v sc) : (levelRun w sc cap k st as lo hi).1 = level w sc cap k st lo hi ∧ Kept (level w sc cap k st lo hi) := by
  unfold levelRun level
  generalize List.range' lo (hi - lo) = is
  induction is generalizing st as with
  | nil => exact ⟨rfl, h⟩
  | cons i is ih =>
    simp only [List.foldl_cons]
    cases hi : st.nodes[i]? with
    | none => exact ih h as
    | some np =>
      obtain ⟨n, ps⟩ := np
      obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.1 hi
      have hn := h i hlt
      rw [he] at hn
      have hrun := node_run (w := w) (cap := cap) (k := k) (i := i) (ps := ps) chk hn.1 hn.2 (as.at (n.drawn sc)).1
      have hkept : Kept ((inputsOf sc n).foldl (visit w cap k i ps n n.key) st) :=
        foldl_inv Kept (· ∈ inputsOf sc n) _ (fun s x hs hx => visit_kept chk hv hs hn.1 hx) _ st (fun _ h => h) h
      have := ih hkept (as.at (n.drawn sc)).2
      dsimp only at this hrun ⊢
      rw [← hrun] at this ⊢
      exact this

theorem levelsRun_eq (chk : Ir.Checked v) (hv : v.Equivariant) {depth cap : Nat} : (fuel k : Nat) → depth - k ≤ fuel →
    (st : BfsState v) → Kept st → (as : Askeds v sc) → (lo hi : Nat) → (sizes : Array Nat) →
    levelsRun w sc depth cap k st as lo hi sizes = levels w sc depth cap k st lo hi sizes
  | 0, k, hf, st, h, as, lo, hi, sizes => by
    unfold levelsRun levels
    simp only [show ¬ k < depth by omega, ↓reduceIte]
  | fuel + 1, k, hf, st, h, as, lo, hi, sizes => by
    obtain ⟨h1, h2⟩ := levelRun_eq (w := w) (cap := cap) (k := k) (lo := lo) (hi := hi) chk hv h as
    unfold levelsRun levels
    simp only [h1]
    rw [levelsRun_eq chk hv fuel (k + 1) (by omega) _ h2]

/-- `bfs` run so finds what `bfs` does. -/
theorem bfsRun_eq (chk : Ir.Checked v) (hv : v.Equivariant) (w : Written) (sc : Tries T) (depth cap : Nat) :
    bfsRun v w sc depth cap = bfs v w sc depth cap := by
  have h0 : Kept (BfsState.init v) := fun j hj => by
    obtain rfl : j = 0 := by simp [BfsState.init] at hj; omega
    exact ⟨.init hv, by simp [BfsState.init]⟩
  unfold bfsRun bfs
  dsimp only
  rw [levelsRun_eq chk hv _ 0 (Nat.le_refl _) _ h0]

end Levels

end Tazuna.Explore
