import Tazuna.Explore.Settled
import Std.Data.DHashMap

/-! The steps of some of the search's nodes as they run: nearly every input tried ends in a refusal, which leaves the node
where it is, and most refusals rest on the input alone, so they are the same at every node. What is run leaves out what
adds nothing, and joined to the search it gives what `visits` does (`didsAt_joined`). -/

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
structure Distinct (v : ServiceV T) where
  run : List (Input v)
  same : Nat

/-- The inputs, but for each whose refusal an earlier one has. -/
def Distinct.of (xs : List (Input v)) (had : List Refusal) : Distinct v :=
  match xs with
  | [] => ⟨[], 0⟩
  | x :: xs => match refusal v x with
    | some r => if had.contains r then let a := of xs had; ⟨a.run, a.same + 1⟩ else let a := of xs (r :: had); ⟨x :: a.run, a.same⟩
    | none => let a := of xs had; ⟨x :: a.run, a.same⟩

/-- The commands and queries to run where values are drawn from `d`. -/
def DistinctAt (v : ServiceV T) (sc : Tries T) (d : Drawn) := { a : Distinct v // a = .of (asked v sc d) [] }

abbrev Distincts (v : ServiceV T) (sc : Tries T) := Std.DHashMap Drawn (DistinctAt v sc)

def Distincts.at (as : Distincts v sc) (d : Drawn) : DistinctAt v sc d × Distincts v sc :=
  match as.get? d with
  | some a => (a, as)
  | none => let a : DistinctAt v sc d := ⟨_, rfl⟩; (a, as.insert d a)

/-- Whether a step with the result leaves its node where it is: it halts, no fault, and shows no id a step made. -/
def stays (x : Input v) (r : Stepped v) : Bool := match r.outcome with
  | .accepted | .halted (.fault _) => false
  | .halted _ => (r.shownIds x).all IdV.isNamed

/-- What a step did, found with less work where it `stays`. -/
def did [Runnable v] (w : Written) (p : NodeAt v) (x : Input v) : Did v :=
  let r := step v p.2.node.state x
  .of p x (if stays x r then ⟨r, [], none⟩ else moveOf w p.2.node x r)

/-- The search's state with `m` more steps counted. -/
def addSteps (st : BfsState v) (m : Nat) : BfsState v := { st with stepsRun := st.stepsRun + m }

/-- Something a step can add to the search, which adds nothing the second time. -/
inductive Fact where
  | shows (c : BehaviorTarget)
  | faults (f : Fault)
  | breaks (deadline : Nat)
  | reaches (key : ErlangTerm)
  | into (key : ErlangTerm) (kind : InputKind)
  | out (key : ErlangTerm) (kind : InputKind)
deriving DecidableEq, Hashable

/-- What a step adds. -/
def Did.facts (d : Did v) : List Fact :=
  (classes v d.input d.result).map .shows ++
    (match d.result.outcome with
      | .halted (.fault f) => [.faults f]
      | _ => []) ++
    d.broken.map .breaks ++
    (match d.next with
      | some n => .reaches n.key :: match d.kind, d.result.outcome with
        | some a, .accepted => if n.key == d.start.2.key then [] else [.into n.key a]
        | _, _ => []
      | none => []) ++
    match d.kind with
    | some b => if d.result.outcome.taken then [.out d.start.2.key b] else []
    | none => []

def BfsState.holds (st : BfsState v) : Fact → Bool
  | .shows c => st.classes.has c
  | .faults f => st.faults.has f
  | .breaks j => st.deadlines.has j
  | .reaches key => st.full || st.seen.contains key
  | .into key a => (kindsAt st.pairIn key).any (·.kind == a) || st.full && !st.seen.contains key
  | .out key b => (kindsAt st.pairOut key).contains b

/-- Steps in the order they ran, but for `same` of them that add nothing to a search that has the others. -/
structure Dids (v : ServiceV T) where
  steps : Array (Did v)
  same : Nat
  known : Std.HashSet Fact

/-- `ds` and then `d`, for a search that has all `st` holds. -/
def Dids.push (st : BfsState v) (ds : Dids v) (d : Did v) : Dids v :=
  let fs := d.facts
  if fs.all fun f => ds.known.contains f || st.holds f then { ds with same := ds.same + 1 }
  else { ds with steps := ds.steps.push d, known := fs.foldl (·.insert ·) ds.known }

/-- The steps run from the nodes, for a search that has all `st` holds. -/
def didsAt [Runnable v] (w : Written) (sc : Tries T) (st : BfsState v) (ns : List (NodeAt v)) : Dids v :=
  (ns.foldl (fun (ds, as) p =>
    let d := p.2.node.drawn sc
    let (a, as) := Distincts.at as d
    let ds := a.1.run.foldl (fun ds x => ds.push st (did w p x)) ds
    let ds := (arriving sc p.2.node d).foldl (fun ds x => ds.push st (did w p x)) ds
    ({ ds with same := ds.same + a.1.same }, as)) (⟨#[], 0, {}⟩, ({} : Distincts v sc))).1

def BfsState.join (cap k : Nat) (st : BfsState v) (ds : Dids v) : BfsState v :=
  addSteps (ds.steps.foldl (record cap k) st) ds.same

variable {w : Written}

section Visit
variable [Runnable v] {cap k : Nat} {p : NodeAt v} {n : Node v} {st : BfsState v} {x : Input v}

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

/-- `visit` by `did`. -/
def visitRun (w : Written) (cap k : Nat) (p : NodeAt v) (st : BfsState v) (x : Input v) : BfsState v :=
  record cap k st (did w p x)

theorem visitRun_eq (chk : Ir.Checked v) (hn : Settled p.2.node) (hk : st.seen.contains p.2.key = true) :
    visitRun w cap k p st x = visit w cap k p st x := by
  unfold visitRun visit did
  dsimp only
  cases h : stays x (step v p.2.node.state x) with
  | false => rfl
  | true =>
    obtain ⟨⟨hh, hr⟩, hb, hkey⟩ := stays_move (w := w) chk hn h
    have hkeep : keep cap st ((move w p.2.node x).next.map (.of · (x :: p.2.path))) = keep cap st none := by
      cases hm : (move w p.2.node x).next with
      | none => rfl
      | some n' => simp [keep, KeptNode.of, hkey n' hm, ← KeptNode.key_eq, hk]
    have hres : (move w p.2.node x).result = step v p.2.node.state x := rfl
    simp only [↓reduceIte, record, Did.of, Option.map_none, hkeep, hb, hres, hr]
    cases inputKind v p.2.node.state x <;> rfl

/-- Whether the search has all that the refusal adds, at the node of key `nk`. -/
def HasRefusal (nk : ErlangTerm) (st : BfsState v) (r : Refusal) : Prop :=
  (∀ c ∈ r.1, st.classes.has c = true) ∧ r.2 ∈ kindsAt st.pairOut nk

omit [Runnable v] in
theorem HasRefusal.mono {nk : ErlangTerm} {st st' : BfsState v} {r : Refusal} (h : HasRefusal nk st r) (he : Extends st st') :
    HasRefusal nk st' r := ⟨fun c hc => he.classes c (h.1 c hc), he.pairOut _ _ h.2⟩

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

theorem visitRun_addSteps {m : Nat} :
    visitRun w cap k p (addSteps st m) x = addSteps (visitRun w cap k p st x) m := by
  simp only [visitRun, record, addSteps, BfsState.mk.injEq]
  exact ⟨rfl, rfl, trivial, trivial, trivial, rfl, by omega, rfl, rfl⟩

theorem foldl_addSteps {m : Nat} : (xs : List (Input v)) → (st : BfsState v) →
    xs.foldl (visitRun w cap k p) (addSteps st m) = addSteps (xs.foldl (visitRun w cap k p) st) m
  | [], _ => rfl
  | x :: xs, st => by rw [List.foldl_cons, visitRun_addSteps, foldl_addSteps xs, List.foldl_cons]

omit [Runnable v] in
theorem foldl_addHit_had {κ : Type} [BEq κ] {hit : Hit v} : (l : List κ) → (hs : Hits κ v) → (∀ c ∈ l, hs.has c = true) →
    l.foldl (addHit hit) hs = hs
  | [], _, _ => rfl
  | c :: l, hs, h => by
    rw [List.foldl_cons, addHit, ite_eq_left (h c List.mem_cons_self)]
    exact foldl_addHit_had l hs fun c hc => h c (List.mem_cons_of_mem _ hc)

theorem visitRun_refused {r : Refusal} (h : refusal v x = some r) :
    HasRefusal p.2.key (visitRun w cap k p st x) r ∧
      (HasRefusal p.2.key st r → visitRun w cap k p st x = addSteps st 1) := by
  obtain ⟨why, hs, hc, hk⟩ := step_refused (n := p.2.node) h
  have hst : stays x (step v p.2.node.state x) = true := by
    rw [hs]; cases x <;> rfl
  have hcl : classes v x (step v p.2.node.state x) = r.1 := by
    rw [hs, ← hc]
    simp only [classes, List.map_nil, List.append_nil]
    cases x <;> exact List.append_nil _
  constructor
  · refine ⟨fun c hc => (foldl_addHit _ _ st.classes).2 c ?_, ?_⟩
    · simp only [did, Did.of, hst, ↓reduceIte]; exact hcl ▸ hc
    · have ht : (step v p.2.node.state x).outcome.taken = true := by rw [hs]; rfl
      simp only [visitRun, did, Did.of, record, hst, hk, ↓reduceIte, ht, Bool.not_true, Bool.false_or]
      by_cases hin : (kindsAt st.pairOut p.2.key).contains r.2 = true
      · rw [ite_eq_left hin]; exact List.contains_iff_mem.1 hin
      · rw [ite_eq_right hin]; exact mem_kindsAt_append_self
  · intro hh
    have hkeep : (kindsAt st.pairOut p.2.key).contains r.2 = true := List.contains_iff_mem.2 hh.2
    have hcs := foldl_addHit_had (hit := ⟨k + 1, p.2.path, x⟩) r.1 st.classes hh.1
    simp only [visitRun, did, Did.of, record, hst, hk, ↓reduceIte, hcl, hcs, Option.map_none, keep, List.foldl_nil]
    simp only [hs, Outcome.taken, hkeep, Bool.or_true, ↓reduceIte, addSteps]

theorem Distinct.of_run : (xs : List (Input v)) → (had : List Refusal) → (st : BfsState v) → (∀ r ∈ had, HasRefusal p.2.key st r) →
    xs.foldl (visitRun w cap k p) st =
      addSteps ((Distinct.of xs had).run.foldl (visitRun w cap k p) st) (Distinct.of xs had).same
  | [], _, _, _ => rfl
  | x :: xs, had, st, h => by
    have hmono : ∀ r ∈ had, HasRefusal p.2.key (visitRun w cap k p st x) r := fun r hr => (h r hr).mono (record_extends _)
    rw [Distinct.of, List.foldl_cons]
    cases hx : refusal v x with
    | none => exact of_run xs had _ hmono
    | some r =>
      obtain ⟨h1, h2⟩ := visitRun_refused (w := w) (cap := cap) (k := k) (p := p) (st := st) hx
      dsimp only
      split
      · rename_i hc
        rw [h2 (h r (List.contains_iff_mem.1 hc)), foldl_addSteps, of_run xs had st h]
        simp only [addSteps, BfsState.mk.injEq, true_and, and_true]; omega
      · exact of_run xs (r :: had) _ fun r' hr' => (List.mem_cons.1 hr').elim (fun e => e ▸ h1) (hmono r')

/-- A node's visits as `didsAt` makes them are `visits`. -/
theorem visits_eq (chk : Ir.Checked v) (hn : Settled p.2.node) (hk : st.seen.contains p.2.key = true)
    (a : DistinctAt v sc (p.2.node.drawn sc)) :
    addSteps ((arriving sc p.2.node (p.2.node.drawn sc)).foldl (visitRun w cap k p) (a.1.run.foldl (visitRun w cap k p) st)) a.1.same =
      visits w sc cap k st p := by
  have hsame : ∀ (xs : List (Input v)) (st : BfsState v), st.seen.contains p.2.key = true →
      xs.foldl (visitRun w cap k p) st = xs.foldl (visit w cap k p) st := by
    intro xs
    induction xs with
    | nil => exact fun _ _ => rfl
    | cons x xs ih =>
      intro st hk
      rw [List.foldl_cons, List.foldl_cons, ← visitRun_eq chk hn hk]
      exact ih _ ((record_extends _).seen _ hk)
  obtain ⟨_, rfl⟩ := a
  rw [visits, ← hsame _ _ hk, inputsOf, List.foldl_append, Distinct.of_run (asked v sc (p.2.node.drawn sc)) [] st nofun, foldl_addSteps]

end Visit

section Facts
variable {cap k : Nat} {st st' : BfsState v} {d : Did v}

theorem Extends.holds (he : Extends st st') {f : Fact} (h : st.holds f = true) : st'.holds f = true := by
  cases f with
  | shows c => exact he.classes c h
  | faults f => exact he.faults f h
  | breaks j => exact he.deadlines j h
  | reaches key =>
    simp only [BfsState.holds, Bool.or_eq_true] at h ⊢
    exact h.imp (fun h => (he.full h).1) (he.seen key)
  | into key a =>
    simp only [BfsState.holds, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h ⊢
    rcases h with ⟨e, hm, hk⟩ | ⟨hf, hk⟩
    · exact .inl ⟨e, he.pairIn _ _ hm, hk⟩
    · exact .inr ⟨(he.full hf).1, (he.full hf).2 ▸ hk⟩
  | out key b =>
    simp only [BfsState.holds, List.contains_iff_mem] at h ⊢
    exact he.pairOut _ _ h

theorem holds_facts : (∀ f ∈ d.facts, st.holds f = true) ↔ Added st d := by
  have hout : ∀ (o : Outcome T) (P : Fact → Prop), (∀ g ∈ (match o with
      | .halted (.fault f) => [Fact.faults f]
      | _ => []), P g) ↔ ∀ f, o = .halted (.fault f) → P (.faults f) := fun o P => by
    split
    · simp
    · rename_i h; simp only [List.not_mem_nil, false_implies, implies_true, true_iff]; exact fun f e => absurd e (h f)
  have hinto : ∀ (k : Option InputKind) (o : Outcome T) (n nk : ErlangTerm) (P : Fact → Prop), (∀ g ∈ (match k, o with
      | some a, .accepted => if n == nk then [] else [Fact.into n a]
      | _, _ => []), P g) ↔ ∀ a, k = some a → o = .accepted → n ≠ nk → P (.into n a) := fun k o n nk P => by
    split
    · by_cases h : n = nk <;> simp [h]
    · rename_i h; simp only [List.not_mem_nil, false_implies, implies_true, true_iff]; exact fun a e e' => absurd e' (h a e)
  simp only [Did.facts, List.forall_mem_append, List.forall_mem_map, hout]
  refine ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨h1, h2, h3, fun n hn => ?_, fun a n hk ho hn hne => ?_, fun b hk ht => ?_⟩,
    fun h => ⟨⟨⟨⟨h.classes, h.faults⟩, h.deadlines⟩, ?_⟩, ?_⟩⟩
  · rw [hn] at h4
    simpa [BfsState.holds] using h4 _ List.mem_cons_self
  · rw [hn] at h4
    simpa [BfsState.holds] using (hinto _ _ _ _ _).1 (List.forall_mem_cons.1 h4).2 a hk ho hne
  · simpa [hk, ht, BfsState.holds] using h5
  · cases hn : d.next with
    | none => exact nofun
    | some n =>
      exact List.forall_mem_cons.2 ⟨by simpa [BfsState.holds] using h.next n hn, (hinto _ _ _ _ _).2 fun a hk ho hne => by
        simpa [BfsState.holds] using h.pairIn a n hk ho hn hne⟩
  · cases hk : d.kind with
    | none => exact nofun
    | some b =>
      cases ht : d.result.outcome.taken with
      | false => exact nofun
      | true => simpa [BfsState.holds] using h.pairOut b hk ht

theorem record_same (h : Added st d) : record cap k st d = addSteps st 1 := by
  have hkeep : keep cap st d.next = (st.nodes, st.seen, st.full) := by
    cases hn : d.next with
    | none => rfl
    | some n => simp only [keep, Bool.or_eq_true, h.next n hn, ↓reduceIte]
  simp only [record, hkeep, foldl_addHit_had _ _ h.classes, foldl_addHit_had _ _ h.deadlines, addSteps, BfsState.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · split
    · rename_i f hf; rw [addHit, ite_eq_left (h.faults f hf)]
    · rfl
  · split
    · rename_i a n hk ho hn
      refine ite_eq_left ?_
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_true]
      by_cases hne : n.key = d.start.2.key
      · exact .inl (.inr hne)
      · exact (h.pairIn a n hk ho hn hne).imp .inl And.right
    · rfl
  · split
    · rename_i b hk
      refine ite_eq_left ?_
      cases ht : d.result.outcome.taken with
      | false => rfl
      | true => simpa using h.pairOut b hk ht
    · rfl

end Facts

section Join
variable {cap k : Nat} {st st0 st1 : BfsState v} {ds : Dids v}

theorem record_addSteps {m : Nat} {d : Did v} : record cap k (addSteps st m) d = addSteps (record cap k st d) m := by
  simp only [record, addSteps, BfsState.mk.injEq]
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

theorem Joined.push (h : Joined cap k st st0 ds st1) (d : Did v) : Joined cap k st st0 (ds.push st d) (record cap k st1 d) := by
  obtain ⟨rfl, held, known⟩ := h
  have he := record_extends (cap := cap) (k := k) (st := st0.join cap k ds) d
  unfold Dids.push
  dsimp only
  split
  · rename_i hall
    rw [record_same (holds_facts.1 fun f h => (Bool.or_eq_true _ _ ▸ List.all_eq_true.1 hall f h : _ ∨ _).elim (known f) (held f))]
    exact ⟨by simp only [BfsState.join, addSteps, Nat.add_assoc], fun f h => (holds_addSteps f).trans (held f h),
      fun f h => (holds_addSteps f).trans (known f h)⟩
  · exact ⟨by simp only [BfsState.join, Array.foldl_push, record_addSteps], fun f h => he.holds (held f h), fun f h =>
      (contains_foldl_insert _ _ h).elim (fun h => he.holds (known f h)) (holds_facts.2 (record_added d) f)⟩

theorem Joined.same (h : Joined cap k st st0 ds st1) (m : Nat) :
    Joined cap k st st0 { ds with same := ds.same + m } (addSteps st1 m) := by
  obtain ⟨rfl, held, known⟩ := h
  exact ⟨by simp only [BfsState.join, addSteps, Nat.add_assoc], fun f h => (holds_addSteps f).trans (held f h),
    fun f h => (holds_addSteps f).trans (known f h)⟩

variable [Runnable v]

theorem Joined.run {p : NodeAt v} : (xs : List (Input v)) → {ds : Dids v} → {st1 : BfsState v} → Joined cap k st st0 ds st1 →
    Joined cap k st st0 (xs.foldl (fun ds x => ds.push st (did w p x)) ds) (xs.foldl (visitRun w cap k p) st1)
  | [], _, _, h => h
  | x :: xs, _, _, h => Joined.run xs (h.push (did w p x))

theorem visits_extends (st : BfsState v) (p : NodeAt v) : Extends st (visits w sc cap k st p) :=
  foldl_inv (Extends st) (fun _ => True) _ (fun _ _ h _ => h.trans (record_extends _)) _ st (fun _ _ => trivial) (.refl st)

/-- What the search knows of a node it runs from. -/
def Ready (st : BfsState v) (p : NodeAt v) : Prop := Settled p.2.node ∧ st.seen.contains p.2.key = true

omit [Runnable v] in
theorem Ready.mono {st st' : BfsState v} {p : NodeAt v} (h : Ready st p) (he : Extends st st') : Ready st' p :=
  h.imp_right (he.seen _)

theorem didsAt_joined (chk : Ir.Checked v) (ns : List (NodeAt v)) (hns : ∀ p ∈ ns, Ready st0 p)
    (held : ∀ f, st.holds f = true → st0.holds f = true) :
    Joined cap k st st0 (didsAt w sc st ns) (ns.foldl (visits w sc cap k) st0) := by
  unfold didsAt
  have h0 : Joined cap k st st0 ⟨#[], 0, {}⟩ st0 := ⟨rfl, held, by simp⟩
  suffices ∀ (ns : List (NodeAt v)) (ds : Dids v) (as : Distincts v sc) (st1 : BfsState v), Joined cap k st st0 ds st1 →
      (∀ p ∈ ns, Ready st1 p) → Joined cap k st st0 (ns.foldl _ (ds, as)).1 (ns.foldl (visits w sc cap k) st1) from
    this ns _ _ _ h0 hns
  intro ns
  induction ns with
  | nil => exact fun _ _ _ h _ => h
  | cons p ns ih =>
    intro ds as st1 h hns
    have hn := hns _ List.mem_cons_self
    refine ih _ _ _ ?_ fun q hq => (hns q (List.mem_cons_of_mem _ hq)).mono (visits_extends _ _)
    have := ((h.run (w := w) (p := p) (as.at (p.2.node.drawn sc)).1.1.run).run (w := w) (p := p)
      (arriving sc p.2.node (p.2.node.drawn sc))).same (as.at (p.2.node.drawn sc)).1.1.same
    rw [visits_eq chk hn.1 hn.2] at this
    exact this

end Join

end Tazuna.Explore
