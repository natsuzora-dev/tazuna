import Tazuna.Explore.Steps

/-! `bfs` as it runs. A level's nodes are split over tasks, each of which runs its nodes' steps against what the search held
when it started, and the steps that add something are joined in the nodes' order. -/

namespace Tazuna.Explore

variable {T : Ir.Program}

open Tazuna.Ir Tazuna.Ir.Step

variable {v : ServiceV T} {sc : Tries T}

/-- A service a task may hold as its own. -/
structure Copied where
  T : Ir.Program
  v : ServiceV T
  run : Runnable v

/-- Makes the service again, so that a task reads its own: tasks that read one service count the references to its code on
the same memory, and two of them run slower than one. -/
abbrev Copy (v : ServiceV T) [h : Runnable v] := Unit → { s : Copied // s = ⟨T, v, h⟩ }

/-- `didsAt` on the task's own copy. What it reads is cast to the copy: a match on the equation would put `v` itself back
in the copy's place. -/
def didsApart [h : Runnable v] (copy : Copy v) (w : Written) (sc : Tries T) (st : BfsState v) (ns : List (NodeAt v)) : Dids v :=
  let ⟨s, hs⟩ := copy ()
  let Reads (s : Copied) := Tries s.T × BfsState s.v × List (NodeAt s.v)
  let (sc, st, ns) := cast (congrArg Reads hs.symm) ((sc, st, ns) : Reads ⟨T, v, h⟩)
  cast (congrArg (fun s : Copied => Dids s.v) hs) (@didsAt s.T s.v s.run w sc st ns)

/-- The list in lists of `size`, or of one where that is 0. -/
def chunks {α : Type} (size : Nat) (xs : List α) : List (List α) :=
  match xs with
  | [] => []
  | x :: xs => (x :: xs.take (size - 1)) :: chunks size (xs.drop (size - 1))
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
def chunkSize (jobs : { n : Nat // 0 < n }) (n : Nat) : Nat := max 64 (n / (4 * jobs))

def levelRun [Runnable v] (copy : Copy v) (jobs : { n : Nat // 0 < n }) (w : Written) (sc : Tries T) (cap k : Nat) (st : BfsState v)
    (lo hi : Nat) : BfsState v :=
  let cs := chunks (chunkSize jobs (hi - lo)) (nodesAt st lo hi)
  let start (st : BfsState v) (c : List (NodeAt v)) : Task (Dids v) :=
    if cs.length ≤ 1 then .pure (didsAt w sc st c)
    else Task.spawn (prio := .dedicated) fun _ => didsApart copy w sc st c
  joinAll cap k start (cs.drop jobs) ((cs.take jobs).map (start st)) st

/-- `bfs` as it runs (`bfsRun_eq`), on `jobs` tasks. -/
def bfsRun (v : ServiceV T) [Runnable v] (copy : Copy v) (jobs : { n : Nat // 0 < n }) (w : Written) (sc : Tries T)
    (depth cap : Nat) : Found v :=
  foundOf (search v (levelRun copy jobs w sc cap) depth)

variable [Runnable v] {w : Written} {cap k : Nat}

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
  have hext : ∀ {c : List (NodeAt v)} {st : BfsState v}, Extends st (c.foldl (visits w sc cap k) st) := fun {c} {st} =>
    foldl_inv (Extends st) (fun _ => True) _ (fun _ _ h _ => h.trans (visits_extends _ _)) c st (fun _ _ => trivial) (.refl st)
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
      rw [joinAll, ih cs (hc ▸ forall2_imp (fun _ _ ⟨st', h, hh⟩ => ⟨st', h, fun f hf => hext.holds (hh f hf)⟩) hr.2)
        (fun p h => hc ▸ (hp p (by simp only [List.flatten_cons, List.append_assoc]; exact List.mem_append_right _ h)).mono hext), hc]
      simp
  | case4 st t ts c todo st' ih =>
    intro cs hr hp
    cases cs with
    | nil => cases hr
    | cons c0 cs =>
      have hc : st' = _ := hjoin hr.1 fun p h => hp p (by simp [h])
      rw [joinAll, ih (cs ++ [c]) (forall2_append (hc ▸ forall2_imp (fun _ _ ⟨st', h, hh⟩ => ⟨st', h, fun f hf => hext.holds (hh f hf)⟩) hr.2)
        ⟨⟨st', hs st' c, fun _ h => h⟩, trivial⟩) (fun p h => hc ▸ (hp p (by
          simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] at h ⊢
          exact List.mem_append_right _ h)).mono hext), hc]
      simp

theorem levelRun_eq (chk : Ir.Checked v) (hv : v.Equivariant) (copy : Copy v) (jobs : { n : Nat // 0 < n }) {lo hi : Nat}
    {st : BfsState v} (h : Good w sc st) : levelRun copy jobs w sc cap k st lo hi = level w sc cap k st lo hi := by
  have hready : ∀ p ∈ nodesAt st lo hi, Ready st p := fun p hp => by
    obtain ⟨hlt, he⟩ := mem_nodesAt hp
    obtain ⟨_, hr⟩ := h.reach p.1 hlt
    have hk := h.known p.1 hlt
    rw [he] at hr hk
    exact ⟨hr.settled chk hv, p.2.key_eq ▸ hk⟩
  unfold levelRun level
  dsimp only
  generalize hcs : chunks (chunkSize jobs (hi - lo)) _ = cs
  have hstart : ∀ (st : BfsState v) c, (if cs.length ≤ 1 then Task.pure (didsAt w sc st c)
      else Task.spawn (prio := .dedicated) fun _ => didsApart copy w sc st c).get = didsAt w sc st c := fun st c => by
    split
    · rfl
    · exact didsApart_eq copy w sc st c
  have hall : (cs.take jobs).flatten ++ (cs.drop jobs).flatten = nodesAt st lo hi := by
    rw [← List.flatten_append, List.take_append_drop, ← hcs, chunks_flatten]
  rw [joinAll_eq chk hstart _ _ st (cs.take jobs) (forall2_map_left_iff.2 (forall2_refl_of fun c _ => ⟨st, hstart st c, fun _ h => h⟩))
    (hall ▸ hready), hall]

theorem levelsRun_eq (chk : Ir.Checked v) (hv : v.Equivariant) (copy : Copy v) (jobs : { n : Nat // 0 < n }) {depth : Nat} :
    (fuel k : Nat) → depth - k ≤ fuel → (st : BfsState v) → Good w sc st → (lo hi : Nat) → (sizes : Array Nat) →
    levels (levelRun copy jobs w sc cap) depth k st lo hi sizes = levels (level w sc cap) depth k st lo hi sizes
  | 0, k, hf, st, h, lo, hi, sizes => by
    unfold levels
    simp only [show ¬ k < depth by omega, ↓reduceIte]
  | fuel + 1, k, hf, st, h, lo, hi, sizes => by
    unfold levels
    simp only [levelRun_eq chk hv copy jobs h]
    rw [levelsRun_eq chk hv copy jobs fuel (k + 1) (by omega) _ (level_spec h lo hi).1]

/-- `bfs` run so finds what `bfs` does. -/
theorem bfsRun_eq (chk : Ir.Checked v) (hv : v.Equivariant) (copy : Copy v) (jobs : { n : Nat // 0 < n }) (w : Written)
    (sc : Tries T) (depth cap : Nat) (h0 : w.state (State.init v) = true) :
    bfsRun v copy jobs w sc depth cap = bfs v w sc depth cap :=
  congrArg foundOf (levelsRun_eq chk hv copy jobs _ 0 (Nat.le_refl _) _ (good_init h0) _ _ _)

end Tazuna.Explore
