import Tazuna.Explore.Settled
import Std.Data.DHashMap

/-! `bfs` as it runs. Nearly every input tried ends in a refusal, which leaves the node where it is, and most refusals rest
on the input alone, so they are the same at every node. A level's nodes are split over tasks, each of which runs its nodes'
steps against what the search held when it started, and the steps that add something are joined in the nodes' order. -/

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

/-- What a step did, as the search records it: the node it ran from, by its index, path and key, its input, and what came
of it. -/
structure Did (v : ServiceV T) where
  node : Nat
  path : List (Input v)
  key : ErlangTerm
  input : Input v
  move : Move v
  next : Option (Node v × ErlangTerm)
  kind : Option InputKind

def did [Runnable v] (w : Written) (i : Nat) (ps : List (Input v)) (n : Node v) (nk : ErlangTerm) (x : Input v) : Did v :=
  let r := step v n.state x
  let mv := if stays x r then ⟨r, [], none⟩ else moveOf w n x r
  ⟨i, ps, nk, x, mv, mv.next.map fun n' => (n', n'.key), inputKind v n.state x⟩

def BfsState.add (cap k : Nat) (st : BfsState v) (d : Did v) : BfsState v :=
  record cap k d.node d.path d.key st d.input d.move d.next d.kind

def visitRun [Runnable v] (w : Written) (cap k i : Nat) (ps : List (Input v)) (n : Node v) (nk : ErlangTerm)
    (st : BfsState v) (x : Input v) : BfsState v :=
  st.add cap k (did w i ps n nk x)

/-- The search's state with `m` more steps counted. -/
def addSteps (st : BfsState v) (m : Nat) : BfsState v := { st with stepsRun := st.stepsRun + m }

/-- Something a step can add to the search, which adds nothing the second time. -/
inductive Fact where
  | shows (c : BehaviorTarget)
  | reaches (key : ErlangTerm)
  | into (key : ErlangTerm) (kind : InputKind)
  | out (key : ErlangTerm) (kind : InputKind)
deriving DecidableEq, Hashable

/-- Whether the step neither faults nor breaks a deadline. -/
def Did.fine (d : Did v) : Bool := d.move.broken.isEmpty && match d.move.result.outcome with
  | .halted (.fault _) => false
  | _ => true

/-- What a step that is `fine` adds. -/
def Did.facts (d : Did v) : Option (List Fact) :=
  if !d.fine then none
  else some <| (classes v d.input d.move.result).map .shows ++
    (match d.next with
      | some (_, key) => .reaches key :: match d.kind, d.move.result.outcome with
        | some a, .accepted => if key == d.key then [] else [.into key a]
        | _, _ => []
      | none => []) ++
    match d.kind with
    | some b => if d.move.result.outcome.taken then [.out d.key b] else []
    | none => []

def BfsState.holds (st : BfsState v) : Fact → Bool
  | .shows c => st.classes.has c
  | .reaches key => st.full || st.seen.contains key
  | .into key a => (kindsAt st.pairIn key).any (·.kind == a) || !st.seen.contains key && st.full
  | .out key b => (kindsAt st.pairOut key).contains b

/-- Steps in the order they ran, but for `same` of them that add nothing to a search that has the others. -/
structure Dids (v : ServiceV T) where
  steps : Array (Did v)
  same : Nat
  known : Std.HashSet Fact

/-- `ds` and then `d`, for a search that has all `st` holds. -/
def Dids.push (st : BfsState v) (ds : Dids v) (d : Did v) : Dids v :=
  match d.facts with
  | some fs => if fs.all fun f => ds.known.contains f || st.holds f then { ds with same := ds.same + 1 }
    else { ds with steps := ds.steps.push d, known := fs.foldl (·.insert ·) ds.known }
  | none => { ds with steps := ds.steps.push d }

/-- A node of the search with its index and path. -/
abbrev NodeAt (v : ServiceV T) := Nat × Node v × List (Input v)

/-- The steps run from the nodes, for a search that has all `st` holds. -/
def didsAt [Runnable v] (w : Written) (sc : Tries T) (st : BfsState v) (ns : List (NodeAt v)) : Dids v :=
  (ns.foldl (fun (ds, as) (i, n, ps) =>
    let nk := n.key
    let d := n.drawn sc
    let (a, as) := Askeds.at as d
    let ds := a.1.run.foldl (fun ds x => ds.push st (did w i ps n nk x)) ds
    let ds := (arriving sc n d).foldl (fun ds x => ds.push st (did w i ps n nk x)) ds
    ({ ds with same := ds.same + a.1.same }, as)) (⟨#[], 0, {}⟩, ({} : Askeds v sc))).1

def BfsState.join (cap k : Nat) (st : BfsState v) (ds : Dids v) : BfsState v :=
  addSteps (ds.steps.foldl (·.add cap k ·) st) ds.same

/-- A service a task may hold as its own. -/
structure Copied where
  T : Ir.Program
  v : ServiceV T
  run : Runnable v

/-- Makes the service again, so that a task reads its own: tasks that read one service count the references to its code on
the same memory, and two of them run slower than one. -/
abbrev Copy (v : ServiceV T) [h : Runnable v] := Unit → { s : Copied // s = ⟨T, v, h⟩ }

structure Job (s : Copied) where
  sc : Tries s.T
  st : BfsState s.v
  ns : List (NodeAt s.v)

def didsApart [h : Runnable v] (copy : Copy v) (w : Written) (sc : Tries T) (st : BfsState v) (ns : List (NodeAt v)) : Dids v :=
  let ⟨s, hs⟩ := copy ()
  let job : Job s := cast (congrArg Job hs.symm) (⟨sc, st, ns⟩ : Job ⟨T, v, h⟩)
  cast (congrArg (fun s : Copied => Dids s.v) hs) (@didsAt s.T s.v s.run w job.sc job.st job.ns)

def chunks {α : Type} (size : Nat) (xs : List α) : List (List α) :=
  match xs with
  | [] => []
  | x :: xs => (x :: xs.take size) :: chunks size (xs.drop size)
termination_by xs.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- Joins the steps of each chunk in order. The first of the running tasks is waited for, and then the next chunk starts
from what the search holds by then. -/
def joinAll (cap k : Nat) (start : BfsState v → List (NodeAt v) → Task (Dids v)) (todo : List (List (NodeAt v)))
    (running : List (Task (Dids v))) (st : BfsState v) : BfsState v :=
  match running, todo with
  | [], [] => st
  | [], c :: cs => joinAll cap k start cs [start st c] st
  | t :: ts, [] => joinAll cap k start [] ts (st.join cap k t.get)
  | t :: ts, c :: cs => let st := st.join cap k t.get; joinAll cap k start cs (ts ++ [start st c]) st
termination_by 2 * todo.length + running.length

/-- How many of a level's `n` nodes one task takes: a few tasks for each job, as nodes differ in how long they run, but no
fewer nodes than run for longer than a copy of the service takes to make. -/
def chunkSize (jobs n : Nat) : Nat := max 64 (n / (4 * jobs))

def levelRun [Runnable v] (copy : Copy v) (jobs : Nat) (w : Written) (sc : Tries T) (cap k : Nat) (st : BfsState v)
    (lo hi : Nat) : BfsState v :=
  let cs := chunks (chunkSize jobs (hi - lo)) ((List.range' lo (hi - lo)).filterMap fun i => st.nodes[i]?.map (i, ·))
  let start (st : BfsState v) (c : List (NodeAt v)) : Task (Dids v) :=
    if cs.length ≤ 1 then .pure (didsAt w sc st c)
    else Task.spawn (prio := .dedicated) fun _ => didsApart copy w sc st c
  joinAll cap k start (cs.drop jobs) ((cs.take jobs).map (start st)) st

def levelsRun [Runnable v] (copy : Copy v) (jobs : Nat) (w : Written) (sc : Tries T) (depth cap k : Nat) (st : BfsState v)
    (lo hi : Nat) (sizes : Array Nat) : Levels v :=
  if k < depth then
    if lo = hi then ⟨st, sizes, k, .exhausted⟩
    else
      let st' := levelRun copy jobs w sc cap k st lo hi
      let sizes := sizes.push (st'.nodes.size - hi)
      if st'.full then ⟨st', sizes, k + 1, .maxStates⟩
      else levelsRun copy jobs w sc depth cap (k + 1) st' hi st'.nodes.size sizes
  else ⟨st, sizes, k, if lo = hi then .exhausted else .maxDepth⟩
termination_by depth - k

/-- `bfs` as it runs (`bfsRun_eq`), on `jobs` tasks. -/
def bfsRun (v : ServiceV T) [Runnable v] (copy : Copy v) (jobs : Nat) (w : Written) (sc : Tries T) (depth cap : Nat) : Found v :=
  let st0 := BfsState.init v
  foundOf (levelsRun copy jobs w sc depth cap 0 st0 0 st0.nodes.size #[st0.nodes.size])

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
  unfold visitRun visit BfsState.add did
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
  simp only [visitRun, BfsState.add, record, addSteps, BfsState.mk.injEq]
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
    · simp only [did, hst, ↓reduceIte]; exact hcl ▸ hc
    · have ht : (step v n.state x).outcome.taken = true := by rw [hs]; rfl
      simp only [visitRun, BfsState.add, did, record, hst, hk, ↓reduceIte, ht, Bool.not_true, Bool.false_or]
      by_cases hin : (kindsAt st.pairOut nk).contains r.2 = true
      · rw [ite_eq_left hin]; exact List.contains_iff_mem.1 hin
      · rw [ite_eq_right hin]; exact mem_kindsAt_append_self
  · intro hh
    have hkeep : (kindsAt st.pairOut nk).contains r.2 = true := List.contains_iff_mem.2 hh.2
    have hcs := foldl_addHit_had (hit := ⟨k + 1, ps, x⟩) r.1 st.classes hh.1
    simp only [visitRun, BfsState.add, did, record, hst, hk, ↓reduceIte, hcl, hcs, Option.map_none, keep, List.foldl_nil]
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

section Facts
variable {cap k : Nat} {st : BfsState v} {d : Did v} {f : Fact} {fs : List Fact}

theorem holds_add (h : st.holds f = true) : (st.add cap k d).holds f = true := by
  cases f with
  | shows c => exact (foldl_addHit _ _ st.classes).1 c h
  | reaches key =>
    simp only [BfsState.holds, BfsState.add, record, Bool.or_eq_true] at h ⊢
    cases d.next with
    | none => exact h
    | some q =>
      simp only [keep]
      split
      · exact h
      · split
        · exact .inl rfl
        · rename_i h1 _
          simp only [Bool.or_eq_true, not_or] at h1
          exact .inr (by simp [Std.HashSet.contains_insert, h.resolve_left h1.1])
  | into key a =>
    simp only [BfsState.holds, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with h | h
    · obtain ⟨e, he, hea⟩ := List.any_eq_true.1 h
      refine .inl (List.any_eq_true.2 ⟨e, ?_, hea⟩)
      simp only [BfsState.add, record]
      split
      · split
        · exact he
        · exact mem_kindsAt_append he
      · exact he
    · have hk : keep cap d.path d.input st d.next = (st.nodes, st.seen, st.full) := by
        cases d.next <;> simp [keep, h.2]
      simp only [BfsState.add, record, hk]
      exact .inr h
  | out key b =>
    simp only [BfsState.holds, List.contains_iff_mem] at h ⊢
    simp only [BfsState.add, record]
    split
    · split
      · exact h
      · exact mem_kindsAt_append h
    · exact h

theorem facts_plain (hf : d.facts = some fs) : (∀ f, d.move.result.outcome ≠ .halted (.fault f)) ∧ d.move.broken = [] := by
  unfold Did.facts at hf
  split at hf
  · cases hf
  · rename_i h
    simp only [Did.fine, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨fun f e => by simp [e] at h, h.1⟩

theorem mem_facts (hf : d.facts = some fs) : f ∈ fs ↔ (∃ c ∈ classes v d.input d.move.result, .shows c = f) ∨
    (∃ n' key, d.next = some (n', key) ∧ (f = .reaches key ∨
      ∃ a, d.kind = some a ∧ d.move.result.outcome = .accepted ∧ key ≠ d.key ∧ f = .into key a)) ∨
    ∃ b, d.kind = some b ∧ d.move.result.outcome.taken = true ∧ f = .out d.key b := by
  unfold Did.facts at hf
  split at hf
  · cases hf
  · cases hf
    simp only [List.mem_append, List.mem_map, or_assoc]
    refine or_congr Iff.rfl (or_congr ?_ ?_)
    · cases d.next with
      | none => simp
      | some q =>
        obtain ⟨n', key⟩ := q
        simp only [List.mem_cons, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro (h | h)
          · exact ⟨n', key, ⟨rfl, rfl⟩, .inl h⟩
          · refine ⟨n', key, ⟨rfl, rfl⟩, .inr ?_⟩
            split at h
            · rename_i a hk ho
              split at h
              · cases h
              · rename_i hne
                exact ⟨a, hk, ho, by simpa using hne, List.mem_singleton.1 h⟩
            · cases h
        · rintro ⟨_, _, ⟨rfl, rfl⟩, h | ⟨a, hk, ho, hne, h⟩⟩
          · exact .inl h
          · exact .inr (by simp [hk, ho, hne, h])
    · cases d.kind with
      | none => simp
      | some b => cases d.move.result.outcome.taken <;> simp

theorem add_facts (hf : d.facts = some fs) : ∀ f ∈ fs, (st.add cap k d).holds f = true := by
  intro f h
  rcases (mem_facts hf).1 h with ⟨c, hc, rfl⟩ | ⟨n', key, hn, h⟩ | ⟨b, hk, ht, rfl⟩
  · exact (foldl_addHit _ _ st.classes).2 c hc
  · have hs : (keep cap d.path d.input st d.next).2.2 = true ∨ (keep cap d.path d.input st d.next).2.1.contains key = true := by
      simp only [hn, keep]
      split
      · rename_i h; simpa using h
      · split
        · exact .inl rfl
        · exact .inr (by simp [Std.HashSet.contains_insert])
    rcases h with rfl | ⟨a, hk, ho, hne, rfl⟩
    · simpa [BfsState.holds, BfsState.add, record] using hs
    · simp only [BfsState.holds, BfsState.add, record, hk, ho, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      rw [hn] at hs ⊢
      dsimp only
      split
      · rename_i h
        simp only [beq_iff_eq, hne, or_false] at h
        exact h.imp_right fun h => ⟨h, hs.resolve_right (by simp [h])⟩
      · exact .inl (List.any_eq_true.2 ⟨_, mem_kindsAt_append_self, by simp⟩)
  · simp only [BfsState.holds, BfsState.add, record, hk, ht, Bool.not_true, Bool.false_or, List.contains_iff_mem]
    split
    · assumption
    · exact mem_kindsAt_append_self

theorem add_same (hf : d.facts = some fs) (h : ∀ f ∈ fs, st.holds f = true) : st.add cap k d = addSteps st 1 := by
  obtain ⟨hfault, hbroken⟩ := facts_plain hf
  have hc := foldl_addHit_had (hit := ⟨k + 1, d.path, d.input⟩) _ st.classes fun c hc => h _ ((mem_facts hf).2 (.inl ⟨c, hc, rfl⟩))
  have hkeep : keep cap d.path d.input st d.next = (st.nodes, st.seen, st.full) := by
    cases hn : d.next with
    | none => rfl
    | some q =>
      have := h _ ((mem_facts hf).2 (.inr (.inl ⟨q.1, q.2, hn, .inl rfl⟩)))
      simp only [BfsState.holds] at this
      simp only [keep, this, ↓reduceIte]
  simp only [BfsState.add, record, hc, hbroken, hkeep, List.foldl_nil, addSteps, BfsState.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · split
    · rename_i _ _ _ a n' key hk ho hn
      split
      · rfl
      · rename_i hno
        simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true', Bool.not_eq_false] at hno
        have := h _ ((mem_facts hf).2 (.inr (.inl ⟨n', key, hn, .inr ⟨a, hk, ho, hno.1.2, rfl⟩⟩)))
        simp only [BfsState.holds, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
        rcases this with this | this
        · exact absurd this hno.1.1
        · rw [this.1] at hno; exact absurd hno.2 (by simp)
    · rfl
  · split
    · rename_i b hk
      split
      · rfl
      · rename_i hno
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hno
        exact absurd (h _ ((mem_facts hf).2 (.inr (.inr ⟨b, hk, hno.1, rfl⟩)))) hno.2
    · rfl

end Facts

section Join
variable {cap k : Nat} {st st0 st1 : BfsState v} {ds : Dids v}

theorem add_addSteps {m : Nat} {d : Did v} : (addSteps st m).add cap k d = addSteps (st.add cap k d) m := by
  simp only [BfsState.add, record, addSteps, BfsState.mk.injEq]
  exact ⟨rfl, rfl, trivial, trivial, trivial, rfl, by omega, rfl, rfl⟩

theorem holds_addSteps {m : Nat} (f : Fact) : (addSteps st m).holds f = st.holds f := by cases f <;> rfl

theorem contains_foldl_insert {f : Fact} : (fs : List Fact) → (m : Std.HashSet Fact) →
    (fs.foldl (·.insert ·) m).contains f = true → m.contains f = true ∨ f ∈ fs
  | [], _, h => .inl h
  | g :: fs, m, h => by
    rcases contains_foldl_insert fs _ h with h | h
    · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h
      exact h.symm.imp_right fun (e : g = f) => e ▸ List.mem_cons_self
    · exact .inr (List.mem_cons_of_mem _ h)

/-- `st1` is `st0` with the steps joined, and it holds what `st` held when they started and what they add. -/
structure Joined (cap k : Nat) (st st0 : BfsState v) (ds : Dids v) (st1 : BfsState v) : Prop where
  eq : st0.join cap k ds = st1
  held : ∀ f, st.holds f = true → st1.holds f = true
  known : ∀ f, ds.known.contains f = true → st1.holds f = true

theorem Joined.push (h : Joined cap k st st0 ds st1) (d : Did v) : Joined cap k st st0 (ds.push st d) (st1.add cap k d) := by
  obtain ⟨rfl, held, known⟩ := h
  have hpush : ∀ known', BfsState.join cap k st0 { ds with steps := ds.steps.push d, known := known' } =
      (st0.join cap k ds).add cap k d := fun _ => by
    simp only [BfsState.join, Array.foldl_push, add_addSteps]
  unfold Dids.push
  cases hf : d.facts with
  | none => exact ⟨hpush _, fun f h => holds_add (held f h), fun f h => holds_add (known f h)⟩
  | some fs =>
    dsimp only
    split
    · rename_i hall
      rw [add_same hf fun f h => (Bool.or_eq_true _ _ ▸ List.all_eq_true.1 hall f h : _ ∨ _).elim (known f) (held f)]
      exact ⟨by simp only [BfsState.join, addSteps, Nat.add_assoc], fun f h => held f h |> (holds_addSteps f).trans,
        fun f h => (holds_addSteps f).trans (known f h)⟩
    · exact ⟨hpush _, fun f h => holds_add (held f h), fun f h =>
        (contains_foldl_insert fs _ h).elim (fun h => holds_add (known f h)) (add_facts hf f)⟩

theorem Joined.same (h : Joined cap k st st0 ds st1) (m : Nat) :
    Joined cap k st st0 { ds with same := ds.same + m } (addSteps st1 m) := by
  obtain ⟨rfl, held, known⟩ := h
  exact ⟨by simp only [BfsState.join, addSteps, Nat.add_assoc], fun f h => (holds_addSteps f).trans (held f h),
    fun f h => (holds_addSteps f).trans (known f h)⟩

variable [Runnable v]

theorem Joined.run {i : Nat} {ps : List (Input v)} {n : Node v} {nk : ErlangTerm} : (xs : List (Input v)) → {ds : Dids v} →
    {st1 : BfsState v} → Joined cap k st st0 ds st1 →
    Joined cap k st st0 (xs.foldl (fun ds x => ds.push st (did w i ps n nk x)) ds) (xs.foldl (visitRun w cap k i ps n nk) st1)
  | [], _, _, h => h
  | x :: xs, _, _, h => Joined.run xs (h.push (did w i ps n nk x))

/-- The visits `level` makes at one node. -/
def visits (w : Written) (sc : Tries T) (cap k : Nat) (st : BfsState v) : NodeAt v → BfsState v
  | (i, n, ps) => (inputsOf sc n).foldl (visit w cap k i ps n n.key) st

theorem foldl_visit {P : BfsState v → Prop} {p : NodeAt v} (h : ∀ st x, x ∈ inputsOf sc p.2.1 → P st →
    P (visit w cap k p.1 p.2.2 p.2.1 p.2.1.key st x)) (hst : P st) : P (visits w sc cap k st p) :=
  foldl_inv P (· ∈ inputsOf sc p.2.1) _ (fun st x hst hx => h st x hx hst) _ st (fun _ h => h) hst

theorem visits_seen {p : NodeAt v} {key : ErlangTerm} (h : st.seen.contains key = true) :
    (visits w sc cap k st p).seen.contains key = true :=
  foldl_visit (P := fun st => st.seen.contains key = true) (fun _ _ _ h => record_seen h) h

theorem visits_holds {p : NodeAt v} {f : Fact} (h : st.holds f = true) : (visits w sc cap k st p).holds f = true :=
  foldl_visit (P := fun st => st.holds f = true) (fun _ x _ h => holds_add
    (d := ⟨p.1, p.2.2, p.2.1.key, x, move w p.2.1 x, (move w p.2.1 x).next.map fun n' => (n', n'.key), inputKind v p.2.1.state x⟩) h) h

/-- What the search knows of a node it runs from. -/
def Ready (st : BfsState v) (p : NodeAt v) : Prop := Settled p.2.1 ∧ st.seen.contains p.2.1.key = true

theorem didsAt_joined (chk : Ir.Checked v) (ns : List (NodeAt v)) (hns : ∀ p ∈ ns, Ready st0 p)
    (held : ∀ f, st.holds f = true → st0.holds f = true) :
    Joined cap k st st0 (didsAt w sc st ns) (ns.foldl (visits w sc cap k) st0) := by
  unfold didsAt
  have h0 : Joined cap k st st0 ⟨#[], 0, {}⟩ st0 := ⟨rfl, held, by simp⟩
  suffices ∀ (ns : List (NodeAt v)) (ds : Dids v) (as : Askeds v sc) (st1 : BfsState v), Joined cap k st st0 ds st1 →
      (∀ p ∈ ns, Ready st1 p) → Joined cap k st st0 (ns.foldl _ (ds, as)).1 (ns.foldl (visits w sc cap k) st1) from
    this ns _ _ _ h0 hns
  intro ns
  induction ns with
  | nil => exact fun _ _ _ h _ => h
  | cons p ns ih =>
    intro ds as st1 h hns
    obtain ⟨i, n, ps⟩ := p
    have hn := hns _ List.mem_cons_self
    refine ih _ _ _ ?_ fun q hq => (hns q (List.mem_cons_of_mem _ hq)).imp_right visits_seen
    have := ((h.run (w := w) (i := i) (ps := ps) (n := n) (nk := n.key) (as.at (n.drawn sc)).1.1.run).run
      (w := w) (i := i) (ps := ps) (n := n) (nk := n.key) (arriving sc n (n.drawn sc))).same (as.at (n.drawn sc)).1.1.same
    rw [node_run chk hn.1 hn.2] at this
    exact this

theorem didsApart_eq (copy : Copy v) (w : Written) (sc : Tries T) (st : BfsState v) (ns : List (NodeAt v)) :
    didsApart copy w sc st ns = didsAt w sc st ns := by
  unfold didsApart
  obtain ⟨s, rfl⟩ := copy ()
  rfl

theorem chunks_flatten {α : Type} (size : Nat) (xs : List α) : (chunks size xs).flatten = xs := by
  induction xs using chunks.induct size with
  | case1 => simp [chunks]
  | case2 x xs ih => rw [chunks, List.flatten_cons, ih, List.cons_append, List.take_append_drop]

theorem joinAll_eq (chk : Ir.Checked v) {start : BfsState v → List (NodeAt v) → Task (Dids v)}
    (hs : ∀ st c, (start st c).get = didsAt w sc st c) (todo : List (List (NodeAt v))) (running : List (Task (Dids v)))
    (st : BfsState v) : (cs : List (List (NodeAt v))) →
    Forall2 (fun t c => ∃ st', t.get = didsAt w sc st' c ∧ ∀ f, st'.holds f = true → st.holds f = true) running cs →
    (∀ p ∈ cs.flatten ++ todo.flatten, Ready st p) →
    joinAll cap k start todo running st = (cs.flatten ++ todo.flatten).foldl (visits w sc cap k) st := by
  have hjoin : ∀ {t : Task (Dids v)} {c : List (NodeAt v)} {st : BfsState v},
      (∃ st', t.get = didsAt w sc st' c ∧ ∀ f, st'.holds f = true → st.holds f = true) → (∀ p ∈ c, Ready st p) →
      st.join cap k t.get = c.foldl (visits w sc cap k) st := fun ⟨st', ht, hh⟩ hc => by
    rw [ht]; exact (didsAt_joined chk _ hc hh).eq
  have hseen : ∀ {c : List (NodeAt v)} {st : BfsState v} {p : NodeAt v}, Ready st p →
      Ready (c.foldl (visits w sc cap k) st) p := fun {c} {st} {p} h =>
    foldl_inv (Ready · p) (fun _ => True) _ (fun _ _ h _ => h.imp_right visits_seen) c st (fun _ _ => trivial) h
  have hholds : ∀ {c : List (NodeAt v)} {st : BfsState v} {f : Fact}, st.holds f = true →
      (c.foldl (visits w sc cap k) st).holds f = true := fun {c} {st} {f} h =>
    foldl_inv (fun st => st.holds f = true) (fun _ => True) _ (fun _ _ h _ => visits_holds h) c st (fun _ _ => trivial) h
  induction todo, running, st using joinAll.induct (cap := cap) (k := k) (start := start) with
  | case1 st =>
    intro cs hr _
    cases cs with
    | nil => simp [joinAll]
    | cons => cases hr
  | case2 st c todo ih =>
    intro cs hr hp
    cases cs with
    | cons => cases hr
    | nil =>
      rw [joinAll, ih [c] ⟨⟨st, hs st c, fun _ h => h⟩, trivial⟩ (by simpa using hp)]
      simp
  | case3 st t ts ih =>
    intro cs hr hp
    cases cs with
    | nil => cases hr
    | cons c cs =>
      have hc := hjoin hr.1 fun p h => hp p (by simp [h])
      rw [joinAll, ih cs (hc ▸ forall2_imp (fun _ _ ⟨st', h, hh⟩ => ⟨st', h, fun f hf => hholds (hh f hf)⟩) hr.2)
        (fun p h => hc ▸ hseen (hp p (by simp only [List.flatten_cons, List.append_assoc]; exact List.mem_append_right _ h))), hc]
      simp
  | case4 st t ts c todo st' ih =>
    intro cs hr hp
    cases cs with
    | nil => cases hr
    | cons c0 cs =>
      have hc : st' = _ := hjoin hr.1 fun p h => hp p (by simp [h])
      rw [joinAll, ih (cs ++ [c]) (forall2_append (hc ▸ forall2_imp (fun _ _ ⟨st', h, hh⟩ => ⟨st', h, fun f hf => hholds (hh f hf)⟩) hr.2)
        ⟨⟨st', hs st' c, fun _ h => h⟩, trivial⟩) (fun p h => hc ▸ hseen (hp p (by
          simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] at h ⊢
          exact List.mem_append_right _ h))), hc]
      simp

end Join

section Levels
variable [Runnable v]

/-- The search's nodes are settled and their keys seen. -/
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

/-- The nodes of the indices, with their paths. -/
def nodesAt (st : BfsState v) (is : List Nat) : List (NodeAt v) := is.filterMap fun i => st.nodes[i]?.map (i, ·)

omit [Runnable v] in
theorem mem_nodesAt {st : BfsState v} {is : List Nat} {p : NodeAt v} (h : p ∈ nodesAt st is) :
    ∃ hlt : p.1 < st.nodes.size, st.nodes[p.1] = p.2 := by
  obtain ⟨i, -, h⟩ := List.mem_filterMap.1 h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  exact Array.getElem?_eq_some_iff.1 hq

theorem visits_nodes {cap k : Nat} {st : BfsState v} {p : NodeAt v} {j : Nat} {q : Node v × List (Input v)}
    (h : st.nodes[j]? = some q) : (visits w sc cap k st p).nodes[j]? = some q :=
  foldl_visit (P := fun st => st.nodes[j]? = some q) (fun st x _ h => by
    unfold visit record
    dsimp only
    rcases keep_cases (cap := cap) (ps := p.2.2) (x := x) (st := st) (move w p.2.1 x).next with he | ⟨n', -, -, he, -⟩
    · rw [he]; exact h
    · obtain ⟨hlt, hq⟩ := Array.getElem?_eq_some_iff.1 h
      rw [he, Array.getElem?_push_lt hlt, hq]) h

theorem level_nodes {cap k : Nat} : (is : List Nat) → {st st1 : BfsState v} → (∀ i ∈ is, i < st.nodes.size) →
    (∀ (i : Nat) (q : Node v × List (Input v)), st.nodes[i]? = some q → st1.nodes[i]? = some q) →
    is.foldl (fun (st : BfsState v) i => match st.nodes[i]? with
      | some (n, ps) =>
        let nk := n.key
        (inputsOf sc n).foldl (visit w cap k i ps n nk) st
      | none => st) st1 = (nodesAt st is).foldl (visits w sc cap k) st1
  | [], _, _, _, _ => rfl
  | i :: is, st, st1, hi, h => by
    obtain ⟨⟨n, ps⟩, hq⟩ : ∃ q, st.nodes[i]? = some q := ⟨_, Array.getElem?_eq_getElem (hi i List.mem_cons_self)⟩
    have hn : nodesAt st (i :: is) = (i, n, ps) :: nodesAt st is := by simp only [nodesAt, List.filterMap_cons, hq, Option.map_some]
    rw [hn, List.foldl_cons, List.foldl_cons, h i _ hq]
    exact level_nodes (st1 := visits w sc cap k st1 (i, n, ps)) is (fun j hj => hi j (List.mem_cons_of_mem _ hj))
      fun j q hj => visits_nodes (h j q hj)

theorem levelRun_eq (chk : Ir.Checked v) (hv : v.Equivariant) (copy : Copy v) (jobs : Nat) {cap k lo hi : Nat} {st : BfsState v}
    (h : Kept st) (hhi : hi ≤ st.nodes.size) :
    levelRun copy jobs w sc cap k st lo hi = level w sc cap k st lo hi ∧ Kept (level w sc cap k st lo hi) := by
  have hl : level w sc cap k st lo hi = (nodesAt st (List.range' lo (hi - lo))).foldl (visits w sc cap k) st :=
    level_nodes _ (fun i hi => by have := List.mem_range'_1.1 hi; omega) fun _ _ h => h
  have hready : ∀ p ∈ nodesAt st (List.range' lo (hi - lo)), Ready st p := fun p hp => by
    obtain ⟨hlt, he⟩ := mem_nodesAt hp
    have := h p.1 hlt
    rwa [he] at this
  rw [hl]
  refine ⟨?_, foldl_inv Kept (fun p => Settled p.2.1) _ (fun st p hst hp =>
    foldl_visit (fun st x hx hst => visit_kept chk hv hst hp hx) hst) _ st (fun p hp => (hready p hp).1) h⟩
  unfold levelRun
  dsimp only
  generalize hcs : chunks (chunkSize jobs (hi - lo)) _ = cs
  have hflat : cs.flatten = nodesAt st (List.range' lo (hi - lo)) := by rw [← hcs, chunks_flatten]; rfl
  have hstart : ∀ (st : BfsState v) c, (if cs.length ≤ 1 then Task.pure (didsAt w sc st c)
      else Task.spawn (prio := .dedicated) fun _ => didsApart copy w sc st c).get = didsAt w sc st c := fun st c => by
    split
    · rfl
    · exact didsApart_eq copy w sc st c
  have hall : (cs.take jobs).flatten ++ (cs.drop jobs).flatten = nodesAt st (List.range' lo (hi - lo)) := by
    rw [← List.flatten_append, List.take_append_drop, hflat]
  rw [joinAll_eq chk hstart _ _ st (cs.take jobs) (forall2_map_left_iff.2 (forall2_refl_of fun c _ => ⟨st, hstart st c, fun _ h => h⟩))
    (hall ▸ hready), hall]

theorem levelsRun_eq (chk : Ir.Checked v) (hv : v.Equivariant) (copy : Copy v) (jobs : Nat) {depth cap : Nat} :
    (fuel k : Nat) → depth - k ≤ fuel → (st : BfsState v) → Kept st → (lo hi : Nat) → hi ≤ st.nodes.size → (sizes : Array Nat) →
    levelsRun copy jobs w sc depth cap k st lo hi sizes = levels w sc depth cap k st lo hi sizes
  | 0, k, hf, st, h, lo, hi, hhi, sizes => by
    unfold levelsRun levels
    simp only [show ¬ k < depth by omega, ↓reduceIte]
  | fuel + 1, k, hf, st, h, lo, hi, hhi, sizes => by
    obtain ⟨h1, h2⟩ := levelRun_eq (w := w) (sc := sc) (cap := cap) (k := k) (lo := lo) chk hv copy jobs h hhi
    unfold levelsRun levels
    simp only [h1]
    rw [levelsRun_eq chk hv copy jobs fuel (k + 1) (by omega) _ h2 _ _ (Nat.le_refl _)]

/-- `bfs` run so finds what `bfs` does. -/
theorem bfsRun_eq (chk : Ir.Checked v) (hv : v.Equivariant) (copy : Copy v) (jobs : Nat) (w : Written) (sc : Tries T)
    (depth cap : Nat) : bfsRun v copy jobs w sc depth cap = bfs v w sc depth cap := by
  have h0 : Kept (BfsState.init v) := fun j hj => by
    obtain rfl : j = 0 := by simp [BfsState.init] at hj; omega
    exact ⟨.init hv, by simp [BfsState.init]⟩
  unfold bfsRun bfs
  dsimp only
  rw [levelsRun_eq chk hv copy jobs _ 0 (Nat.le_refl _) _ h0 _ _ (Nat.le_refl _)]

end Levels

end Tazuna.Explore
