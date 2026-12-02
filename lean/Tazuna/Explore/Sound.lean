import Tazuna.Explore.Move
import Tazuna.Explore.CommuteSound
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas

/-! What `explore` covers: every transition of every run of the scope's inputs within the coverage it reports shows
only classes, faults and broken responses it lists (`explore_sound`). A breadth-first search keeps one node per key;
nodes with equal keys are related (`key_link`), and related nodes move alike (`link_move`), so a run through a node
it did not keep moves as one through the node it kept. -/

namespace Tazuna.Explore

open Tazuna.Ir Tazuna.Ir.Step

variable {T : List TypeDecl} {v : ServiceV} {w : Written} {sc : Tries} {checks : List (Ir.OwnKey × Ir.OwnKey)}

/-- The nodes explore reaches from the initial one in `k` transitions on the scope's inputs, faulting nowhere and
passing no state past the written bounds `w`, the initial one included. -/
inductive Reach (T : List TypeDecl) (w : Written) (sc : Tries) : Nat → Node v → Prop
  | init : w.state (State.init v) = true → Reach T w sc 0 (Node.init v)
  | step {k : Nat} {n n' : Node v} {x : Input v} : Reach T w sc k n → x ∈ inputsOf sc n →
    (move T w n x).next = some n' → Reach T w sc (k + 1) n'

theorem move_next_state {n n' : Node v} {x : Input v} (h : (move T w n x).next = some n') :
    n'.state = (step T v n.state x).state := by
  unfold move moveOf at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h

theorem Reach.inv {P : List AnySite} (hP : SitesUnique P) (hv : v.Reach P) {k : Nat} {n : Node v}
    (h : Reach T w sc k n) : PendingInv P n.state := by
  induction h with
  | init => exact init_inv
  | step _ _ hn ih => rw [move_next_state hn]; exact step_inv T hP hv _ ih _

section Valid

variable {P : PartialBijection}

theorem machineIds_self {r e : Ty} : {ms : List (MachineV r e)} → {l l' : Machines ms} → Machines.Rel P l l' →
    Multi (IdV.Rel P) (l.toSigma.flatMap fun ⟨m, insts⟩ => insts.flatMap fun i => idsIn m.key i.key ++ idsIn m.state i.state)
      (l'.toSigma.flatMap fun ⟨m, insts⟩ => insts.flatMap fun i => idsIn m.key i.key ++ idsIn m.state i.state)
  | [], .nil, .nil, _ => Multi.nil
  | _ :: _, .cons _ _, .cons _ _, h => by
    simp only [PerMachine.toSigma_cons, List.flatMap_cons]
    exact (Multi.flatMap (fun _ _ hab => (idsIn_rel _ _ _ hab.1).append (idsIn_rel _ _ _ hab.2)) h.1.1).append
      (machineIds_self h.2)

/-- Every id a state whose names are below its counter holds is kept by each renaming that keeps those counters. -/
theorem stateIds_self {s : State v} (hs : StateSupp s) {a : IdV} (ha : a ∈ stateIds s) :
    Below (fun P a => IdV.Rel P a a) s.fresh a := by
  obtain ⟨h1, h2, h3⟩ := hs _ (PartialBijection.below_fixes s.fresh)
  have hr : Multi (IdV.Rel (PartialBijection.below s.fresh)) (stateIds s) (stateIds s) :=
    ((idsIn_rel _ _ _ h1).append (machineIds_self h2)).append
      (Multi.flatMap (fun _ _ hab => pendingIds_rel (R := ⟨_, PartialBijection.refl⟩) hab)
        (Multi.of_forall2 (forall2_refl_of _ h3)))
  obtain ⟨b, -, hab⟩ := hr.mem_left ha
  exact fun P hP => IdV.self_of_below hab hP

theorem mem_sortIds {xs : List IdV} {a : IdV} (h : a ∈ sortIds xs) : a ∈ xs := by
  unfold sortIds at h
  rw [List.mem_eraseDups, List.mem_mergeSort] at h
  exact h

/-- Every input explore tries from a node whose state's names are below its counter and whose shown ids its state
holds is valid: an id it carries is a shown one, below the counter, or from outside. -/
theorem inputsOf_valid {P : List AnySite} (chk : Ir.Checked P T v) {n : Node v} (hi : PendingInv P n.state)
    (hs : StateSupp n.state) (hsh : ∀ a ∈ n.shown, a ∈ stateIds n.state) {x : Input v} (hx : x ∈ inputsOf sc n) :
    x.Valid n.state := by
  have hw : ∀ t ∈ v.wireTys, t.comparable = true := fun t ht => (Trace.wire_ordered chk ht).2
  have hself : ∀ R : PartialBijection, R.Fixes n.state.fresh → ∀ (d : Domain), (∃ count, d.ids = n.ids sc count) →
      ∀ p t, t.comparable = true → ∀ y ∈ cands d p t, Ty.rel0 R t y y := by
    intro R hR d ⟨count, hd⟩ p t ht y hy
    have hids : ∀ a ∈ d.ids, IdV.Rel R a a := by
      intro a ha
      rw [hd] at ha
      rcases List.mem_append.1 ha with ha | ha
      · exact stateIds_self hs (hsh a ha) R hR
      · rcases List.mem_append.1 (mem_sortIds ha) with ha | ha
        · obtain ⟨-, hn⟩ := List.mem_filter.1 ha
          cases a with
          | named s => exact .inl ⟨s, rfl, rfl⟩
          | fresh => cases hn
        · obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
          exact .inl ⟨s, rfl, rfl⟩
    exact forall2_self (cands_rel ⟨rfl, rfl, rfl, forall2_refl_of _ hids,
      forall2_refl_of _ fun _ _ => PartialBijection.point_of_eq hR.1 rfl, rfl⟩ p t ht) y hy
  simp only [inputsOf, List.mem_append, List.mem_flatMap, List.mem_map] at hx
  rcases hx with (((⟨i, -, c, hc, y, hy, rfl⟩ | ⟨i, -, c, hc, y, hy, rfl⟩) | ⟨p, hp, y, hy, rfl⟩) |
    ⟨i, -, y, hy, rfl⟩) | ⟨t, -, hx⟩
  · exact fun R hR => ⟨hself R hR _ ⟨_, rfl⟩ _ _ (hw _ Trace.caller_wire) c hc,
      hself R hR _ ⟨_, rfl⟩ _ _ (hw _ (Trace.command_wire i)) y hy⟩
  · trivial
  · have htys := Trace.atShapes_tys (hi.shaped p hp)
    exact fun R hR => hself R hR _ ⟨_, rfl⟩ _ _
      (answerTy_comparable (hw _ htys.2.1) fun j hj => hw _ (htys.2.2 j hj)) y hy
  · exact fun R hR => hself R hR _ ⟨_, rfl⟩ _ _ (hw _ (Trace.subscribe_wire i)) y hy
  · simp only [clockLines, List.mem_cons, List.mem_flatMap, List.mem_map] at hx
    rcases hx with rfl | ⟨_, -, _, -, rfl⟩ <;> trivial

theorem move_next_shown {n n' : Node v} {x : Input v} (h : (move T w n x).next = some n') :
    n'.shown = shownNext T n (step T v n.state x) := by
  unfold move moveOf at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h

/-- Every node explore reaches has its names below its counter and holds the ids it shows, as its inputs are valid. -/
theorem Reach.supp {P : List AnySite} (chk : Ir.Checked P T v) (hv : v.Equivariant) {k : Nat}
    {n : Node v} (h : Reach T w sc k n) : StateSupp n.state ∧ ∀ a ∈ n.shown, a ∈ stateIds n.state := by
  induction h with
  | init _ => exact ⟨init_supp hv, by simp [Node.init]⟩
  | @step _ n n' x hn hx hm ih =>
    refine ⟨?_, fun a ha => ?_⟩
    · rw [move_next_state hm]
      have hi := hn.inv chk.sites chk.reach
      exact step_supp T hv ih.1 hi.below x (inputsOf_valid chk hi ih.1 ih.2 hx)
    · rw [move_next_shown hm] at ha
      unfold shownNext at ha
      rw [move_next_state hm]
      simpa using (List.mem_filter.1 (mem_sortIds ha)).2

end Valid

-- A key with no pair entry has seen no kind yet: the empty list is the meaning, as in `visit`.
set_option linter.tazuna.silentDefault false in
/-- The search keeps the transition from `n` on `x`: each class it shows, the fault it ends in and each response it
breaks; its kind as a pair's first, at the key it reaches, where it is accepted and changes the key; and its kind as a
pair's second, at the key of `n`, where it takes place. -/
structure Recorded (T : List TypeDecl) (w : Written) (st : BfsState v) (n : Node v) (x : Input v) : Prop where
  classes : ∀ c ∈ classes T v x (move T w n x).result, st.classes.has c = true
  faults : ∀ f, (move T w n x).result.outcome = .fault f → st.faults.has f = true
  responses : ∀ j ∈ (move T w n x).broken, st.responses.has j = true
  pairIn : ∀ a n', inputKind T v n.state x = some a → (move T w n x).result.outcome = .accepted →
    (move T w n x).next = some n' → n'.key ≠ n.key → ∃ e ∈ st.pairIn.getD n'.key [], e.1 = a
  pairOut : ∀ b, inputKind T v n.state x = some b → (move T w n x).result.outcome.taken = true →
    b ∈ st.pairOut.getD n.key []
  commutes : (move T w n x).result.outcome = .accepted → ∀ c k1 k2, st.checks[c]? = some (k1, k2) →
    (commuteBreak T n.state x k1 k2).isSome = true → st.commutes.has c = true

-- A key with no pair entry has seen no kind yet: the empty list is the meaning, as in `visit`.
set_option linter.tazuna.silentDefault false in
/-- `st'` keeps everything `st` keeps. -/
structure Extends (st st' : BfsState v) : Prop where
  classes : ∀ c, st.classes.has c = true → st'.classes.has c = true
  faults : ∀ f, st.faults.has f = true → st'.faults.has f = true
  responses : ∀ j, st.responses.has j = true → st'.responses.has j = true
  seen : ∀ key, st.seen.contains key = true → st'.seen.contains key = true
  size : st.nodes.size ≤ st'.nodes.size
  nodes : ∀ i (h : i < st.nodes.size), st'.nodes[i]'(Nat.lt_of_lt_of_le h size) = st.nodes[i]
  pairIn : ∀ key e, e ∈ st.pairIn.getD key [] → e ∈ st'.pairIn.getD key []
  pairOut : ∀ key b, b ∈ st.pairOut.getD key [] → b ∈ st'.pairOut.getD key []
  checks : st'.checks = st.checks
  commutes : ∀ c, st.commutes.has c = true → st'.commutes.has c = true

theorem Extends.refl (st : BfsState v) : Extends st st :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, Nat.le_refl _, fun _ _ => rfl, fun _ _ h => h,
    fun _ _ h => h, rfl, fun _ h => h⟩

theorem Extends.trans {st st' st'' : BfsState v} (h : Extends st st') (h' : Extends st' st'') : Extends st st'' :=
  ⟨fun c hc => h'.classes c (h.classes c hc), fun f hf => h'.faults f (h.faults f hf),
    fun j hj => h'.responses j (h.responses j hj), fun k hk => h'.seen k (h.seen k hk), Nat.le_trans h.size h'.size,
    fun i hi => (h'.nodes i (Nat.lt_of_lt_of_le hi h.size)).trans (h.nodes i hi),
    fun k e he => h'.pairIn k e (h.pairIn k e he), fun k b hb => h'.pairOut k b (h.pairOut k b hb),
    h'.checks.trans h.checks, fun c hc => h'.commutes c (h.commutes c hc)⟩

theorem Recorded.mono {st st' : BfsState v} (h : Extends st st') {n : Node v} {x : Input v} (hr : Recorded T w st n x) :
    Recorded T w st' n x :=
  ⟨fun c hc => h.classes c (hr.classes c hc), fun f hf => h.faults f (hr.faults f hf),
    fun j hj => h.responses j (hr.responses j hj),
    fun a n' hk ha hn hne => (hr.pairIn a n' hk ha hn hne).imp fun e he => ⟨h.pairIn _ e he.1, he.2⟩,
    fun b hk hf => h.pairOut _ b (hr.pairOut b hk hf),
    fun ha c k1 k2 hc hb => h.commutes c (hr.commutes ha c k1 k2 (h.checks ▸ hc) hb)⟩

/-- What the search keeps true: every key it holds is a kept node's, and every node it keeps is reached. -/
structure Good (T : List TypeDecl) (w : Written) (sc : Tries) (st : BfsState v) : Prop where
  seen : ∀ key, st.seen.contains key = true → ∃ i, ∃ h : i < st.nodes.size, (st.nodes[i]).1.key = key
  reach : ∀ i (h : i < st.nodes.size), ∃ k, Reach T w sc k (st.nodes[i]).1

section AddHit
variable {κ : Type} [BEq κ] [LawfulBEq κ] (hit : Hit v)

theorem Hits.has_iff {hs : Hits κ v} {c : κ} : hs.has c = true ↔ ∃ h, (c, h) ∈ hs.toList := by
  simp only [Hits.has, ← Array.any_toList, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨d, h⟩, hm, e⟩ => ⟨h, e ▸ hm⟩, fun ⟨h, hm⟩ => ⟨(c, h), hm, rfl⟩⟩

theorem addHit_mono (hs : Hits κ v) (c d : κ) (h : hs.has d = true) : (addHit hit hs c).has d = true := by
  unfold addHit
  split
  · exact h
  · simp_all [Hits.has]

theorem addHit_self (hs : Hits κ v) (c : κ) : (addHit hit hs c).has c = true := by
  unfold addHit
  split
  · assumption
  · simp [Hits.has]

theorem foldl_addHit (l : List κ) : (hs : Hits κ v) →
    (∀ d, hs.has d = true → (l.foldl (addHit hit) hs).has d = true) ∧
    (∀ c ∈ l, (l.foldl (addHit hit) hs).has c = true) := by
  induction l with
  | nil => intro hs; exact ⟨fun _ h => h, by simp⟩
  | cons c l ih =>
    intro hs
    obtain ⟨h1, h2⟩ := ih (addHit hit hs c)
    refine ⟨fun d hd => h1 d (addHit_mono hit hs c d hd), fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact h1 d (addHit_self hit hs d)
    · exact h2 d hd

end AddHit

section Visit
variable {cap k i : Nat} {n : Node v} {st : BfsState v} {x : Input v}

/-- What `keep` does: keeps the keys, keeps the nodes or adds the node reached, and holds its key unless the level hit
the cap. -/
theorem keep_spec (next : Option (Node v)) :
    (∀ key, st.seen.contains key = true → (keep cap i x st next).2.1.contains key = true) ∧
    ((keep cap i x st next).1 = st.nodes ∧
        (∀ key, (keep cap i x st next).2.1.contains key = true → st.seen.contains key = true) ∨
      ∃ n', next = some n' ∧ (keep cap i x st next).1 = st.nodes.push (n', i, some x) ∧
        ∀ key, (keep cap i x st next).2.1.contains key = true → st.seen.contains key = true ∨ n'.key = key) ∧
    (∀ n', next = some n' → (keep cap i x st next).2.2 = true ∨ (keep cap i x st next).2.1.contains n'.key = true) ∧
    (st.full = true → (keep cap i x st next).2.2 = true) := by
  cases next with
  | none => exact ⟨fun _ h => h, .inl ⟨rfl, fun _ h => h⟩, (fun _ h => nomatch h), fun h => h⟩
  | some n' =>
    simp only [keep]
    by_cases h1 : (st.full || st.seen.contains n'.key) = true
    · rw [ite_eq_left_iff.2 (fun h => absurd h1 h)]
      refine ⟨fun _ h => h, .inl ⟨rfl, fun _ h => h⟩, fun m hm => ?_, fun h => h⟩
      cases hm
      simpa [Bool.or_eq_true] using h1
    · rw [ite_eq_right_iff.2 (fun h => absurd h h1)]
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h1
      by_cases h2 : st.nodes.size ≥ cap
      · rw [ite_eq_left_iff.2 (fun h => absurd h2 h)]
        exact ⟨fun _ h => h, .inl ⟨rfl, fun _ h => h⟩, fun _ _ => .inl rfl, fun h => absurd h (by simp [h1.1])⟩
      · rw [ite_eq_right_iff.2 (fun h => absurd h h2)]
        refine ⟨fun key h => ?_, .inr ⟨n', rfl, rfl, fun key h => ?_⟩, fun m hm => ?_, fun h => ?_⟩
        · simp [Std.HashSet.contains_insert, h]
        · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h
          exact h.symm
        · cases hm
          exact .inr (by simp [Std.HashSet.contains_insert])
        · simp [h1.1] at h

-- A key with no pair entry has seen no kind yet: the empty list is the meaning, as in `visit`.
set_option linter.tazuna.silentDefault false in
theorem mem_getD_append {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] {m : Std.HashMap κ (List α)} {k k' : κ}
    {a e : α} (he : e ∈ m.getD k' []) : e ∈ (m.insert k (m.getD k [] ++ [a])).getD k' [] := by
  rw [Std.HashMap.getD_insert]
  split
  · rename_i h
    rw [beq_iff_eq] at h
    subst h
    exact List.mem_append_left _ he
  · exact he

-- A key with no pair entry has seen no kind yet: the empty list is the meaning, as in `visit`.
set_option linter.tazuna.silentDefault false in
theorem mem_getD_append_self {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] {m : Std.HashMap κ (List α)} {k : κ}
    {a : α} : a ∈ (m.insert k (m.getD k [] ++ [a])).getD k [] := by
  simp

-- A key with no pair entry has seen no kind yet: the empty list is the meaning, as in `visit`.
set_option linter.tazuna.silentDefault false in
/-- A transition keeps every pair entry, adds its kind as a first at the key it reaches where it is accepted and
changes the key, and as a second at the node's key where it takes place. -/
theorem visit_pairs :
    (∀ key e, e ∈ st.pairIn.getD key [] → e ∈ (visit T w cap k i n n.key st x).pairIn.getD key []) ∧
    (∀ key b, b ∈ st.pairOut.getD key [] → b ∈ (visit T w cap k i n n.key st x).pairOut.getD key []) ∧
    (∀ a n', inputKind T v n.state x = some a → (move T w n x).result.outcome = .accepted →
      (move T w n x).next = some n' → n'.key ≠ n.key →
      ∃ e ∈ (visit T w cap k i n n.key st x).pairIn.getD n'.key [], e.1 = a) ∧
    (∀ b, inputKind T v n.state x = some b → (move T w n x).result.outcome.taken = true →
      b ∈ (visit T w cap k i n n.key st x).pairOut.getD n.key []) := by
  refine ⟨fun key e he => ?_, fun key b hb => ?_, fun a n' hk ho hn hne => ?_, fun b hk hf => ?_⟩
  · simp only [visit, moveChecked_eq]
    split
    · split
      · exact he
      · exact mem_getD_append he
    · exact he
  · simp only [visit, moveChecked_eq]
    split
    · split
      · exact hb
      · exact mem_getD_append hb
    · exact hb
  · simp only [visit, moveChecked_eq, hk, ho, hn]
    split
    · rename_i hc
      have hany : (st.pairIn.getD n'.key []).any (·.1 == a) = true := by
        simpa [hne] using hc
      obtain ⟨e, he, hea⟩ := List.any_eq_true.1 hany
      exact ⟨e, he, by simpa using hea⟩
    · exact ⟨(a, i, x), mem_getD_append_self, rfl⟩
  · simp only [visit, moveChecked_eq, hk, hf, Bool.not_true, Bool.false_or]
    split
    · next hc => simpa using hc
    · exact mem_getD_append_self

theorem visit_spec (hg : Good T w sc st) (hn : ∃ k, Reach T w sc k n) (hx : x ∈ inputsOf sc n) :
    Good T w sc (visit T w cap k i n n.key st x) ∧ Extends st (visit T w cap k i n n.key st x) ∧
      Recorded T w (visit T w cap k i n n.key st x) n x ∧
      (∀ n', (move T w n x).next = some n' →
        (visit T w cap k i n n.key st x).full = true ∨ (visit T w cap k i n n.key st x).seen.contains n'.key = true) ∧
      (st.full = true → (visit T w cap k i n n.key st x).full = true) := by
  obtain ⟨p1, p2, p3, p4⟩ := visit_pairs (T := T) (cap := cap) (k := k) (i := i) (n := n) (st := st) (x := x)
  obtain ⟨kk, hkk⟩ := hn
  have hc := foldl_addHit ⟨k + 1, i, x⟩ (classes T v x (move T w n x).result) st.classes
  have hr := foldl_addHit ⟨k + 1, i, x⟩ (move T w n x).broken st.responses
  have hb := foldl_addHit ⟨k + 1, i, x⟩ (match st.checks, (move T w n x).result.outcome with
    | _ :: _, .accepted => commuteBreaks T st.checks n.state x
    | _, _ => []) st.commutes
  have hf : (∀ f, st.faults.has f = true → (match (move T w n x).result.outcome with
        | .fault f => addHit ⟨k + 1, i, x⟩ st.faults f
        | _ => st.faults).has f = true) ∧
      (∀ f, (move T w n x).result.outcome = .fault f → (match (move T w n x).result.outcome with
        | .fault f => addHit ⟨k + 1, i, x⟩ st.faults f
        | _ => st.faults).has f = true) := by
    generalize (move T w n x).result.outcome = o
    cases o with
    | fault f =>
      refine ⟨fun d hd => addHit_mono _ _ f d hd, fun d hd => ?_⟩
      simp only [Outcome.fault.injEq] at hd
      subst hd
      exact addHit_self _ _ _
    | _ => exact ⟨fun _ h => h, fun _ h => nomatch h⟩
  have hk := keep_spec (cap := cap) (i := i) (x := x) (st := st) (move T w n x).next
  unfold visit at p1 p2 p3 p4 ⊢
  simp only [moveChecked_eq] at p1 p2 p3 p4 ⊢
  obtain ⟨hk1, hk2, hk3, hk4⟩ := hk
  refine ⟨⟨fun key hkey => ?_, fun j hj => ?_⟩,
    ⟨hc.1, hf.1, hr.1, hk1, ?_, ?_, p1, p2, rfl, hb.1⟩, ⟨hc.2, hf.2, hr.2, p3, p4, ?_⟩, hk3, hk4⟩
  · rcases hk2 with ⟨he, hs⟩ | ⟨n', hnext, he, hs⟩
    · obtain ⟨j, hj, e⟩ := hg.seen key (hs key hkey)
      exact ⟨j, by rw [he]; exact hj, by simp only [he]; exact e⟩
    · rcases hs key hkey with hs | hs
      · obtain ⟨j, hj, e⟩ := hg.seen key hs
        exact ⟨j, by rw [he]; simp; omega, by simp only [he, Array.getElem_push_lt hj]; exact e⟩
      · exact ⟨st.nodes.size, by rw [he]; simp, by simp only [he, Array.getElem_push_eq]; exact hs⟩
  · rcases hk2 with ⟨he, -⟩ | ⟨n', hnext, he, -⟩
    · simp only [he] at hj ⊢; exact hg.reach j hj
    · simp only [he] at hj ⊢
      by_cases hlt : j < st.nodes.size
      · rw [Array.getElem_push_lt hlt]; exact hg.reach j hlt
      · have : j = st.nodes.size := by simp at hj; omega
        subst this
        rw [Array.getElem_push_eq]
        exact ⟨kk + 1, .step hkk hx hnext⟩
  · rcases hk2 with ⟨he, -⟩ | ⟨n', -, he, -⟩ <;> simp [he]
  · intro j hj
    rcases hk2 with ⟨he, -⟩ | ⟨n', -, he, -⟩
    · simp only [he]
    · simp only [he, Array.getElem_push_lt hj]
  · intro ha c k1 k2 hc hbr
    refine hb.2 c ?_
    have hm := mem_commuteBreaks hc hbr
    revert hm
    cases hch : st.checks with
    | nil => simp [hch] at hc
    | cons k0 ks => intro hm; simpa [ha] using hm

theorem foldl_spec {α σ : Type} (f : σ → α → σ) (I : σ → Prop) (E : σ → σ → Prop) (Q : σ → α → Prop)
    (hrefl : ∀ s, E s s) (htrans : ∀ s s' s'', E s s' → E s' s'' → E s s'') (hQ : ∀ s s' a, E s s' → Q s a → Q s' a) :
    (l : List α) → (∀ s a, a ∈ l → I s → I (f s a) ∧ E s (f s a) ∧ Q (f s a) a) → ∀ s, I s →
    I (l.foldl f s) ∧ E s (l.foldl f s) ∧ ∀ a ∈ l, Q (l.foldl f s) a
  | [], _, s, hs => ⟨hs, hrefl s, fun _ h => nomatch h⟩
  | a :: l, hstep, s, hs => by
    obtain ⟨h1, h2, h3⟩ := hstep s a List.mem_cons_self hs
    obtain ⟨h4, h5, h6⟩ := foldl_spec f I E Q hrefl htrans hQ l (fun s b hb => hstep s b (List.mem_cons_of_mem _ hb))
      (f s a) h1
    refine ⟨h4, htrans _ _ _ h2 h5, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hQ _ _ _ h5 h3
    · exact h6 b hb

/-- The transition from `n` on `x` is kept, and the node it reaches is kept unless the level hit the cap. -/
def Done (T : List TypeDecl) (w : Written) (st : BfsState v) (n : Node v) (x : Input v) : Prop :=
  Recorded T w st n x ∧ ∀ n', (move T w n x).next = some n' → st.full = true ∨ st.seen.contains n'.key = true

/-- `st'` keeps everything `st` keeps, and holds the cap once `st` does. -/
def Extends' (st st' : BfsState v) : Prop := Extends st st' ∧ (st.full = true → st'.full = true)

theorem Done.mono {st st' : BfsState v} (h : Extends' st st') {n : Node v} {x : Input v} (hd : Done T w st n x) :
    Done T w st' n x :=
  ⟨hd.1.mono h.1, fun n' hn => (hd.2 n' hn).imp (h.2 ·) (h.1.seen _ ·)⟩

theorem level_spec {cap k : Nat} {st : BfsState v} (hg : Good T w sc st) (lo hi : Nat) (hhi : hi ≤ st.nodes.size) :
    Good T w sc (level T w sc cap k st lo hi) ∧ Extends' st (level T w sc cap k st lo hi) ∧
      ∀ i (h : i < st.nodes.size), lo ≤ i → i < hi → ∀ x ∈ inputsOf sc (st.nodes[i]).1,
        Done T w (level T w sc cap k st lo hi) (st.nodes[i]).1 x := by
  have hext' : ∀ s : BfsState v, Extends' s s := fun s => ⟨Extends.refl s, id⟩
  have htr : ∀ s s' s'' : BfsState v, Extends' s s' → Extends' s' s'' → Extends' s s'' :=
    fun _ _ _ h h' => ⟨h.1.trans h'.1, h'.2 ∘ h.2⟩
  obtain ⟨h1, h2, h3⟩ := foldl_spec (l := List.range' lo (hi - lo))
    (I := fun s => Good T w sc s ∧ Extends' st s)
    (E := Extends')
    (Q := fun s i => ∀ (h : i < st.nodes.size), ∀ x ∈ inputsOf sc (st.nodes[i]).1, Done T w s (st.nodes[i]).1 x)
    (f := fun st i => match st.nodes[i]? with
      | some (n, _, _) =>
        let nk := n.key
        (inputsOf sc n).foldl (visit T w cap k i n nk) st
      | none => st)
    hext' htr (fun s s' i h hq hi x hx => (hq hi x hx).mono h) (fun s i hi ⟨hgs, hes⟩ => by
      have hilt : i < st.nodes.size := by simp [List.mem_range'] at hi; omega
      have hsi : s.nodes[i]? = some st.nodes[i] := by
        rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hilt hes.1.size), hes.1.nodes i hilt]
      simp only [hsi]
      have hreach := hg.reach i hilt
      obtain ⟨g1, g2, g3⟩ := foldl_spec (l := inputsOf sc (st.nodes[i]).1)
        (I := Good T w sc) (E := Extends') (Q := fun s x => Done T w s (st.nodes[i]).1 x)
        (f := visit T w cap k i (st.nodes[i]).1 (st.nodes[i]).1.key) hext' htr (fun _ _ _ h hq => hq.mono h)
        (fun s x hx hgs => by
          obtain ⟨v1, v2, v3, v4, v5⟩ := visit_spec (cap := cap) (k := k) (i := i) (st := s) hgs hreach hx
          exact ⟨v1, ⟨v2, v5⟩, v3, v4⟩) s hgs
      exact ⟨⟨g1, htr _ _ _ hes g2⟩, g2, fun _ x hx => g3 x hx⟩) st ⟨hg, hext' st⟩
  exact ⟨h1.1, h2, fun i hs hlo hhi' x hx => h3 i (List.mem_range'_1.2 ⟨hlo, by omega⟩) hs x hx⟩

end Visit

section Sim
variable {P : List AnySite}

/-- Linked nodes of states with the step invariant. -/
def Lk (P : List AnySite) (a b : Node v) : Prop := Link a b ∧ PendingInv P a.state ∧ PendingInv P b.state

/-- Nodes a chain of links relates: no run tells them apart. -/
inductive Sim (P : List AnySite) : Node v → Node v → Prop
  | refl (a : Node v) : Sim P a a
  | tail {a b c : Node v} : Sim P a b → Lk P b c → Sim P a c

theorem Lk.symm {a b : Node v} (h : Lk P a b) : Lk P b a := ⟨h.1.symm, h.2.2, h.2.1⟩

theorem Sim.trans {a b c : Node v} (h1 : Sim P a b) (h2 : Sim P b c) : Sim P a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hl ih => exact .tail ih hl

/-- A chain of links read backwards is one: no run tells the nodes apart either way. -/
theorem Sim.symm {a b : Node v} (h : Sim P a b) : Sim P b a := by
  induction h with
  | refl => exact .refl _
  | tail _ hl ih => exact (Sim.tail (.refl _) hl.symm).trans ih

theorem option_rel_refl {α : Type} {r : α → α → Prop} (hr : ∀ a, r a a) : (x : Option α) → Option.Rel r x x
  | none => .none
  | some a => .some (hr a)

/-- Related nodes move alike, through any chain of links. -/
theorem sim_move (chk : Ir.Checked P T v) (ho : Ordered T v) {a b : Node v} (h : Sim P a b) {x : Input v} (hx : x ∈ inputsOf sc a) :
    ∃ x' ∈ inputsOf sc b, classes T v x (move T w a x).result = classes T v x' (move T w b x').result ∧
      (∀ f, (move T w a x).result.outcome = .fault f ↔ (move T w b x').result.outcome = .fault f) ∧
      (move T w a x).broken = (move T w b x').broken ∧ Option.Rel (Sim P) (move T w a x).next (move T w b x').next ∧
      ((move T w a x).result.outcome = .accepted ↔ (move T w b x').result.outcome = .accepted) ∧
      inputKind T v a.state x = inputKind T v b.state x' ∧
      (∀ k1 k2, (commuteBreak T a.state x k1 k2).isSome = (commuteBreak T b.state x' k1 k2).isSome) ∧
      (move T w a x).result.outcome.taken = (move T w b x').result.outcome.taken := by
  induction h with
  | refl => exact ⟨x, hx, rfl, fun _ => Iff.rfl, rfl, option_rel_refl Sim.refl _, Iff.rfl, rfl, fun _ _ => rfl, rfl⟩
  | @tail b c h1 hl ih =>
    obtain ⟨xb, hxb, e1, e2, e3, e4, e5, e6, e7, e8⟩ := ih
    obtain ⟨xc, hxc, f1, f2, f3, f4, f5, f6, f7, f8⟩ := link_move chk ho w sc hl.1 hl.2.1 hxb
    refine ⟨xc, hxc, e1.trans f1, fun f => (e2 f).trans (f2 f), e3.trans f3, ?_, e5.trans f5, e6.trans f6,
      fun k1 k2 => (e7 k1 k2).trans (f7 k1 k2), e8.trans f8⟩
    have hb' : ∀ n', (move T w b xb).next = some n' → PendingInv P n'.state := fun n' hn => by
      rw [move_next_state hn]; exact step_inv T chk.sites chk.reach _ hl.2.1 _
    have hc' : ∀ n', (move T w c xc).next = some n' → PendingInv P n'.state := fun n' hn => by
      rw [move_next_state hn]; exact step_inv T chk.sites chk.reach _ hl.2.2 _
    revert e4 f4 hb' hc'
    generalize (move T w a x).next = na
    generalize (move T w b xb).next = nb
    generalize (move T w c xc).next = nc
    intro e4 f4 hb' hc'
    cases e4 with
    | none => cases f4; exact .none
    | some hs =>
      cases f4 with
      | some hl' => exact .some (.tail hs ⟨hl', hb' _ rfl, hc' _ rfl⟩)

/-- A transition from a node related to a kept node whose transitions reach kept keys reaches a node related to a
kept node. -/
theorem sim_step (chk : Ir.Checked P T v) (hv : v.Equivariant) {st : BfsState v} (hg : Good T w sc st) {i : Nat}
    (hi : i < st.nodes.size)
    (hcl : ∀ x ∈ inputsOf sc (st.nodes[i]).1, ∀ n', (move T w (st.nodes[i]).1 x).next = some n' →
      st.seen.contains n'.key = true)
    {m0 m : Node v} (hs : Sim P m0 (st.nodes[i]).1) {x : Input v}
    (hx : x ∈ inputsOf sc m0) (hn : (move T w m0 x).next = some m) :
    ∃ i' : Nat, ∃ h : i' < st.nodes.size, Sim P m (st.nodes[i']).1 := by
  have ho : Ordered T v := ⟨hv, fun m hm => (chk.keys m hm).2⟩
  obtain ⟨x', hx', -, -, -, hrel, -⟩ := sim_move chk ho hs hx
  rw [hn] at hrel
  revert hrel
  generalize hnext : (move T w (st.nodes[i]).1 x').next = o
  intro hrel
  cases hrel with
  | some hsim =>
    rename_i n''
    obtain ⟨i', hi', hkey⟩ := hg.seen _ (hcl x' hx' n'' hnext)
    obtain ⟨k, hk⟩ := hg.reach i hi
    obtain ⟨k', hk'⟩ := hg.reach i' hi'
    have hn'' : Reach T w sc (k + 1) n'' := .step hk hx' hnext
    exact ⟨i', hi', .tail hsim ⟨key_link chk hv (hn''.inv chk.sites chk.reach) (hk'.inv chk.sites chk.reach) hkey.symm,
      hn''.inv chk.sites chk.reach, hk'.inv chk.sites chk.reach⟩⟩

/-- Where every kept node's transitions are kept and reach kept keys, every node reached relates to a kept node. -/
theorem closed_all (chk : Ir.Checked P T v) (hv : v.Equivariant) {st : BfsState v} (hg : Good T w sc st)
    (hcl : ∀ i (h : i < st.nodes.size), ∀ x ∈ inputsOf sc (st.nodes[i]).1, ∀ n',
      (move T w (st.nodes[i]).1 x).next = some n' → st.seen.contains n'.key = true)
    (h0 : w.state (State.init v) = true → ∃ i, ∃ h : i < st.nodes.size, Sim P (Node.init v) (st.nodes[i]).1) :
    ∀ {j : Nat} {m : Node v}, Reach T w sc j m → ∃ i, ∃ h : i < st.nodes.size, Sim P m (st.nodes[i]).1 := by
  intro j m hm
  induction hm with
  | init h => exact h0 h
  | step hm0 hx hn ih =>
    obtain ⟨i, hi, hs⟩ := ih
    exact sim_step chk hv hg hi (hcl i hi) hs hx hn

/-- Every transition from `n` is kept. -/
def Closed (T : List TypeDecl) (w : Written) (sc : Tries) (st : BfsState v) (n : Node v) : Prop :=
  ∀ x ∈ inputsOf sc n, Recorded T w st n x

/-- What the search's end covers, given the inputs of the runs it covered (`covered`, or any where it stopped `exhausted`): every
node a run reaches within them relates to a kept node whose transitions are all kept, and one input short of them the
kept node can be picked so that each of its transitions reaches the key of a kept node whose transitions are all kept
too. -/
def Covers (P : List AnySite) (T : List TypeDecl) (w : Written) (sc : Tries) (st : BfsState v) (covered : Nat)
    (stopped : Stopped) : Prop :=
  Good T w sc st ∧
  (∀ j m, Reach T w sc j m → (j < covered ∨ stopped = .exhausted) → ∃ e ∈ st.nodes, Sim P m e.1 ∧ Closed T w sc st e.1) ∧
  (∀ j m, Reach T w sc j m → (j + 1 < covered ∨ stopped = .exhausted) →
    ∃ i, ∃ h : i < st.nodes.size, Sim P m (st.nodes[i]).1 ∧ Closed T w sc st (st.nodes[i]).1 ∧
      ∀ x ∈ inputsOf sc (st.nodes[i]).1, ∀ n', (move T w (st.nodes[i]).1 x).next = some n' →
        ∃ i', ∃ h' : i' < st.nodes.size, (st.nodes[i']).1.key = n'.key ∧ Closed T w sc st (st.nodes[i']).1)

/-- Where the search stops with the nodes below `lo` closed and `k` levels covered, and the nodes below `pl` reaching
only keys of nodes below `lo`: what it covers. -/
theorem stop_case (chk : Ir.Checked P T v) (hv : v.Equivariant) {st : BfsState v} {k pl lo hi : Nat}
    (hg : Good T w sc st) (hhi : hi = st.nodes.size) (hpl : pl ≤ lo)
    (hC : ∀ i (h : i < st.nodes.size), i < lo → ∀ x ∈ inputsOf sc (st.nodes[i]).1,
      Recorded T w st (st.nodes[i]).1 x ∧
        ∀ n', (move T w (st.nodes[i]).1 x).next = some n' → st.seen.contains n'.key = true)
    (hT : ∀ i (h : i < st.nodes.size), i < pl → ∀ x ∈ inputsOf sc (st.nodes[i]).1, ∀ n',
      (move T w (st.nodes[i]).1 x).next = some n' → ∃ i', ∃ h' : i' < st.nodes.size, i' < lo ∧ (st.nodes[i']).1.key = n'.key)
    (hE : ∀ j, j + 1 < k → ∀ m, Reach T w sc j m → ∃ i, ∃ h : i < st.nodes.size, i < pl ∧ Sim P m (st.nodes[i]).1)
    (hD1 : ∀ j < k, ∀ m, Reach T w sc j m → ∃ i, ∃ h : i < st.nodes.size, i < lo ∧ Sim P m (st.nodes[i]).1)
    (hD2 : ∀ j ≤ k, ∀ m, Reach T w sc j m → ∃ i, ∃ h : i < st.nodes.size, Sim P m (st.nodes[i]).1)
    {e : Stopped} (he : e = .exhausted → lo = hi) : Covers P T w sc st k e := by
  have hcl : ∀ i (h : i < st.nodes.size), i < lo → Closed T w sc st (st.nodes[i]).1 :=
    fun i h hi x hx => (hC i h hi x hx).1
  have hall : e = .exhausted → (∀ i (h : i < st.nodes.size), i < lo) ∧
      ∀ {j : Nat} {m : Node v}, Reach T w sc j m → ∃ i, ∃ h : i < st.nodes.size, Sim P m (st.nodes[i]).1 := by
    intro he'
    have hlh := he he'
    have ha : ∀ i (h : i < st.nodes.size), i < lo := fun i h => by omega
    exact ⟨ha, fun hm => closed_all chk hv hg (fun i h x hx n' hn => (hC i h (ha i h) x hx).2 n' hn)
      (fun h => hD2 0 (Nat.zero_le _) _ (.init h)) hm⟩
  refine ⟨hg, fun j m hm hcov => ?_, fun j m hm hcov => ?_⟩
  · rcases hcov with hj | he'
    · obtain ⟨i, hi, hil, hs⟩ := hD1 j hj m hm
      exact ⟨_, Array.getElem_mem hi, hs, hcl i hi hil⟩
    · obtain ⟨ha, hr⟩ := hall he'
      obtain ⟨i, hi, hs⟩ := hr hm
      exact ⟨_, Array.getElem_mem hi, hs, hcl i hi (ha i hi)⟩
  · rcases hcov with hj | he'
    · obtain ⟨i, hi, hip, hs⟩ := hE j hj m hm
      refine ⟨i, hi, hs, hcl i hi (by omega), fun x hx n' hn => ?_⟩
      obtain ⟨i', hi', hil', hk⟩ := hT i hi hip x hx n' hn
      exact ⟨i', hi', hk, hcl i' hi' hil'⟩
    · obtain ⟨ha, hr⟩ := hall he'
      obtain ⟨i, hi, hs⟩ := hr hm
      refine ⟨i, hi, hs, hcl i hi (ha i hi), fun x hx n' hn => ?_⟩
      obtain ⟨i', hi', hk⟩ := hg.seen _ ((hC i hi (ha i hi) x hx).2 n' hn)
      exact ⟨i', hi', hk, hcl i' hi' (ha i' hi')⟩

/-- What the levels from `k` on cover (`Covers`). -/
theorem levels_spec (chk : Ir.Checked P T v) (hv : v.Equivariant) {depth cap : Nat} :
    (fuel k : Nat) → (st : BfsState v) → (pl lo hi : Nat) → (sizes : Array Nat) → depth - k ≤ fuel →
    Good T w sc st → hi = st.nodes.size → pl ≤ lo → lo ≤ hi →
    (∀ i (h : i < st.nodes.size), i < lo → ∀ x ∈ inputsOf sc (st.nodes[i]).1,
      Recorded T w st (st.nodes[i]).1 x ∧
        ∀ n', (move T w (st.nodes[i]).1 x).next = some n' → st.seen.contains n'.key = true) →
    (∀ i (h : i < st.nodes.size), i < pl → ∀ x ∈ inputsOf sc (st.nodes[i]).1, ∀ n',
      (move T w (st.nodes[i]).1 x).next = some n' →
        ∃ i', ∃ h' : i' < st.nodes.size, i' < lo ∧ (st.nodes[i']).1.key = n'.key) →
    (∀ j, j + 1 < k → ∀ m, Reach T w sc j m → ∃ i, ∃ h : i < st.nodes.size, i < pl ∧ Sim P m (st.nodes[i]).1) →
    (∀ j < k, ∀ m, Reach T w sc j m → ∃ i, ∃ h : i < st.nodes.size, i < lo ∧ Sim P m (st.nodes[i]).1) →
    (∀ j ≤ k, ∀ m, Reach T w sc j m → ∃ i, ∃ h : i < st.nodes.size, Sim P m (st.nodes[i]).1) →
    Covers P T w sc (levels T w sc depth cap k st lo hi sizes).st (levels T w sc depth cap k st lo hi sizes).covered
      (levels T w sc depth cap k st lo hi sizes).stopped := by
  intro fuel
  induction fuel with
  | zero =>
    intro k st pl lo hi sizes hf hg hhi hpl hlo hC hT hE hD1 hD2
    have hk : ¬ k < depth := by omega
    unfold levels
    simp only [hk, ↓reduceIte]
    exact stop_case chk hv hg hhi hpl hC hT hE hD1 hD2 (by split <;> simp_all)
  | succ fuel ih =>
    intro k st pl lo hi sizes hf hg hhi hpl hlo hC hT hE hD1 hD2
    unfold levels
    by_cases hk : k < depth
    · simp only [hk, ↓reduceIte]
      by_cases he : lo = hi
      · simp only [he, ↓reduceIte]
        subst he
        exact stop_case chk hv hg hhi hpl hC hT hE hD1 hD2 (fun _ => rfl)
      · simp only [he, ↓reduceIte]
        obtain ⟨g1, ⟨hext, gf⟩, gd⟩ := level_spec (cap := cap) (k := k) hg lo hi (by omega)
        obtain ⟨st1, hst1⟩ : ∃ st1, level T w sc cap k st lo hi = st1 := ⟨_, rfl⟩
        rw [hst1] at g1 hext gf gd
        rw [hst1]
        have hnode : ∀ i (h : i < st.nodes.size), st1.nodes[i]'(Nat.lt_of_lt_of_le h hext.size) = st.nodes[i] :=
          hext.nodes
        have hdone : ∀ i (h : i < st.nodes.size), i < hi → ∀ x ∈ inputsOf sc (st.nodes[i]).1,
            Recorded T w st1 (st.nodes[i]).1 x ∧ (∀ n', (move T w (st.nodes[i]).1 x).next = some n' →
              st1.full = true ∨ st1.seen.contains n'.key = true) := by
          intro i hi' hih x hx
          by_cases hil : i < lo
          · obtain ⟨r1, r2⟩ := hC i hi' hil x hx
            exact ⟨r1.mono hext, fun n' hn => .inr (hext.seen _ (r2 n' hn))⟩
          · exact gd i hi' (by omega) hih x hx
        have hkeys : ∀ i (h : i < st.nodes.size), i < lo → ∀ x ∈ inputsOf sc (st.nodes[i]).1, ∀ n',
            (move T w (st.nodes[i]).1 x).next = some n' →
              ∃ i', ∃ h' : i' < st.nodes.size, i' < hi ∧ (st.nodes[i']).1.key = n'.key := by
          intro i hi' hil x hx n' hn
          obtain ⟨i', hi'', hk'⟩ := hg.seen _ ((hC i hi' hil x hx).2 n' hn)
          exact ⟨i', hi'', by omega, hk'⟩
        have hcl1 : ∀ i (h : i < st.nodes.size), i < hi →
            Closed T w sc st1 (st1.nodes[i]'(Nat.lt_of_lt_of_le h hext.size)).1 := by
          intro i hi' hih x hx
          rw [hnode i hi'] at hx ⊢
          exact (hdone i hi' hih x hx).1
        by_cases hfull : st1.full = true
        · simp only [hfull, ↓reduceIte]
          refine ⟨g1, fun j m hm hcov => ?_, fun j m hm hcov => ?_⟩
          · have hj : j ≤ k := by simp at hcov; omega
            obtain ⟨i, hi', hs⟩ := hD2 j hj m hm
            refine ⟨st.nodes[i], ?_, hs, fun x hx => (hdone i hi' (by omega) x hx).1⟩
            rw [← hnode i hi']
            exact Array.getElem_mem _
          · have hj : j < k := by simp at hcov; omega
            obtain ⟨i, hi', hil, hs⟩ := hD1 j hj m hm
            refine ⟨i, Nat.lt_of_lt_of_le hi' hext.size, by rw [hnode i hi']; exact hs, hcl1 i hi' (by omega),
              fun x hx n' hn => ?_⟩
            rw [hnode i hi'] at hx hn
            obtain ⟨i', hi'', hih, hk'⟩ := hkeys i hi' hil x hx n' hn
            exact ⟨i', Nat.lt_of_lt_of_le hi'' hext.size, by rw [hnode i' hi'']; exact hk', hcl1 i' hi'' hih⟩
        · simp only [hfull, Bool.false_eq_true, ↓reduceIte]
          have hC' : ∀ i (h : i < st1.nodes.size), i < hi → ∀ x ∈ inputsOf sc (st1.nodes[i]).1,
              Recorded T w st1 (st1.nodes[i]).1 x ∧
                ∀ n', (move T w (st1.nodes[i]).1 x).next = some n' → st1.seen.contains n'.key = true := by
            intro i hi1 hih x hx
            have hi' : i < st.nodes.size := by omega
            rw [hnode i hi'] at hx ⊢
            obtain ⟨d1, d2⟩ := hdone i hi' hih x hx
            exact ⟨d1, fun n' hn => (d2 n' hn).resolve_left hfull⟩
          refine ih (k + 1) st1 lo hi st1.nodes.size _ (by omega) g1 rfl (by omega) (by have := hext.size; omega) hC'
            (fun i hi1 hil x hx n' hn => ?_) (fun j hj m hm => ?_) (fun j' hj' m' hm' => ?_) (fun j' hj' m' hm' => ?_)
          · have hi' : i < st.nodes.size := by omega
            rw [hnode i hi'] at hx hn
            obtain ⟨i', hi'', hih, hk'⟩ := hkeys i hi' hil x hx n' hn
            exact ⟨i', Nat.lt_of_lt_of_le hi'' hext.size, hih, by rw [hnode i' hi'']; exact hk'⟩
          · obtain ⟨i, hi', hil, hs⟩ := hD1 j (by omega) m hm
            exact ⟨i, Nat.lt_of_lt_of_le hi' hext.size, hil, by rw [hnode i hi']; exact hs⟩
          · obtain ⟨i, hi', hs⟩ := hD2 j' (by omega) m' hm'
            exact ⟨i, Nat.lt_of_lt_of_le hi' hext.size, by omega, by rw [hnode i hi']; exact hs⟩
          · by_cases hj'' : j' ≤ k
            · obtain ⟨i, hi', hs⟩ := hD2 j' hj'' m' hm'
              exact ⟨i, Nat.lt_of_lt_of_le hi' hext.size, by rw [hnode i hi']; exact hs⟩
            · obtain rfl : j' = k + 1 := by omega
              cases hm' with
              | step hm0 hx hn =>
                obtain ⟨i, hi', hs⟩ := hD2 k (Nat.le_refl _) _ hm0
                have hi1 : i < st1.nodes.size := Nat.lt_of_lt_of_le hi' hext.size
                rw [← hnode i hi'] at hs
                exact sim_step chk hv g1 hi1 (fun x hx n' hn => (hC' i hi1 (by omega) x hx).2 n' hn) hs hx hn
    · simp only [hk, ↓reduceIte]
      exact stop_case chk hv hg hhi hpl hC hT hE hD1 hD2 (by split <;> simp_all)
theorem good_init : Good T w sc (BfsState.init v w checks) := by
  by_cases h0 : w.state (State.init v) = true
  · refine ⟨fun key h => ⟨0, by simp [BfsState.init, h0], ?_⟩, fun i h => ⟨0, ?_⟩⟩
    · simp only [BfsState.init, h0, ↓reduceIte, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · simpa [BfsState.init, h0] using h
      · simp at h
    · have : i = 0 := by simp [BfsState.init, h0] at h; omega
      subst this
      simpa [BfsState.init, h0] using Reach.init h0
  · refine ⟨fun key h => ?_, fun i h => ?_⟩
    · simp [BfsState.init, h0] at h
    · simp [BfsState.init, h0] at h

/-- What the whole search covers (`Covers`). -/
theorem levels_spec_init {P : List AnySite} (chk : Ir.Checked P T v) (hv : v.Equivariant)
    (depth cap : Nat) :
    Covers P T w sc (levels T w sc depth cap 0 (BfsState.init v w checks) 0 (BfsState.init v w checks).nodes.size
        #[(BfsState.init v w checks).nodes.size]).st
      (levels T w sc depth cap 0 (BfsState.init v w checks) 0 (BfsState.init v w checks).nodes.size
        #[(BfsState.init v w checks).nodes.size]).covered
      (levels T w sc depth cap 0 (BfsState.init v w checks) 0 (BfsState.init v w checks).nodes.size
        #[(BfsState.init v w checks).nodes.size]).stopped :=
  levels_spec (P := P) chk hv (depth := depth) (cap := cap) depth 0 (BfsState.init v w checks) 0 0
    (BfsState.init v w checks).nodes.size #[(BfsState.init v w checks).nodes.size]
    (by omega) good_init rfl (Nat.le_refl _) (by omega) (fun i _ h => absurd h (Nat.not_lt_zero _))
    (fun i _ h => absurd h (Nat.not_lt_zero _)) (fun j h => absurd h (by omega))
    (fun j h => absurd h (Nat.not_lt_zero _)) (fun j hj m hm => by
      obtain rfl : j = 0 := by omega
      cases hm with
      | init h0 => exact ⟨0, by simp [BfsState.init, h0], by simpa [BfsState.init, h0] using .refl _⟩)

/-- search's result is read off the state `levels` ends in, which covers the coverage the result reports. -/
theorem bfs_covers {P : List AnySite} (chk : Ir.Checked P T v) (hv : v.Equivariant) (sc : Tries) (depth cap : Nat) :
    ∃ st, st = (levels T w sc depth cap 0 (BfsState.init v w checks) 0 (BfsState.init v w checks).nodes.size
        #[(BfsState.init v w checks).nodes.size]).st ∧
      Covers P T w sc st (bfs T v w sc depth cap checks).coverage.depth (bfs T v w sc depth cap checks).coverage.stopped ∧
      (bfs T v w sc depth cap checks).classes = st.classes.toList ∧
      (bfs T v w sc depth cap checks).faults = st.faults.toList ∧
      (bfs T v w sc depth cap checks).responses = st.responses.toList.mergeSort (fun a b => a.1 ≤ b.1) ∧
      (bfs T v w sc depth cap checks).commutes = st.commutes.toList.mergeSort (fun a b => a.1 ≤ b.1) ∧
      (bfs T v w sc depth cap checks).pairs = kindPairs st := by
  have hl := levels_spec_init (P := P) (checks := checks) (w := w) chk hv (sc := sc) depth cap
  unfold bfs
  dsimp only
  revert hl
  generalize levels T w sc depth cap 0 (BfsState.init v w checks) 0 (BfsState.init v w checks).nodes.size
    #[(BfsState.init v w checks).nodes.size] = r
  obtain ⟨st, sizes, covered, stopped⟩ := r
  exact fun hl => ⟨st, rfl, hl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every transition from a node reached within the coverage shows only classes, faults and broken responses the search
kept. -/
theorem explore_covers {P : List AnySite} (chk : Ir.Checked P T v) (hv : v.Equivariant)
    (sc : Tries) (depth cap : Nat) {j : Nat} {m : Node v} (hm : Reach T w sc j m)
    (hcov : j < (bfs T v w sc depth cap checks).coverage.depth ∨ (bfs T v w sc depth cap checks).coverage.stopped = .exhausted)
    {x : Input v} (hx : x ∈ inputsOf sc m) :
    (∀ c ∈ classes T v x (move T w m x).result, ∃ h, (c, h) ∈ (bfs T v w sc depth cap checks).classes) ∧
      (∀ f, (move T w m x).result.outcome = .fault f → ∃ h, (f, h) ∈ (bfs T v w sc depth cap checks).faults) ∧
      (∀ r ∈ (move T w m x).broken, ∃ h, (r, h) ∈ (bfs T v w sc depth cap checks).responses) := by
  have ho : Ordered T v := ⟨hv, fun m hm => (chk.keys m hm).2⟩
  obtain ⟨st, -, ⟨hg, hc2, -⟩, hcl, hf, hrs, -, -⟩ := bfs_covers (P := P) (checks := checks) chk hv sc depth cap
  rw [hcl, hf, hrs]
  obtain ⟨e, -, hs, hrec⟩ := hc2 j m hm hcov
  obtain ⟨x', hx', e1, e2, e3, -⟩ := sim_move chk ho hs hx
  have hr := hrec x' hx'
  refine ⟨fun c hc => ?_, fun f hf => ?_, fun r hr' => ?_⟩
  · exact Hits.has_iff.1 (hr.classes c (e1 ▸ hc))
  · exact Hits.has_iff.1 (hr.faults f ((e2 f).1 hf))
  · obtain ⟨h, hh⟩ := Hits.has_iff.1 (hr.responses r (e3 ▸ hr'))
    exact ⟨h, (List.mergeSort_perm _ _).symm.subset hh⟩

/-- explore covers what it reports: every transition of a run of the scope's inputs that faults nowhere and stays within
the written bounds before it, from a node reached within `coverage.depth` transitions, or at any depth where
`coverage.stopped` is `exhausted` (no state was left), shows only classes of out line among `classes` and faults only by
a fault among `faults`. -/
theorem explore_sound {P : List AnySite} (chk : Ir.Checked P T v) (hv : v.Equivariant)
    (sc : Tries) (depth cap : Nat) {j : Nat} {m : Node v} (hm : Reach T w sc j m)
    (hcov : j < (bfs T v w sc depth cap checks).coverage.depth ∨ (bfs T v w sc depth cap checks).coverage.stopped = .exhausted)
    {x : Input v} (hx : x ∈ inputsOf sc m) :
    (∀ c ∈ classes T v x (move T w m x).result, ∃ h, (c, h) ∈ (bfs T v w sc depth cap checks).classes) ∧
      (∀ f, (move T w m x).result.outcome = .fault f → ∃ h, (f, h) ∈ (bfs T v w sc depth cap checks).faults) :=
  have h := explore_covers chk hv sc depth cap hm hcov hx
  ⟨h.1, h.2.1⟩

section Watch
variable (resp : ResponseV v.records v.event)

/-- Whether watching from the waiting triggers `trs` some step breaks the response. -/
def watchBreaks : List (v.event.den0 × Int) → List (Moment v.event) → Bool
  | _, [] => false
  | trs, m :: ms => (watchStep resp m trs).1 || watchBreaks (watchStep resp m trs).2 ms

/-- A waiting trigger comes due: some step comes past its deadline with no step before answering it. -/
def LateFrom (trs : List (v.event.den0 × Int)) (ms : List (Moment v.event)) : Prop :=
  ∃ p ∈ trs, ∃ j, ∃ hj : j < ms.length, ms[j].time > p.2 + (resp.withinNat : Int) ∧
    ∀ l (hl : l < j), resp.answers p.1 ms[l] = false

/-- The watch misses no violation: a run that violates the response, or lets a waiting trigger come due, breaks it at
some step. -/
theorem watchBreaks_of : (ms : List (Moment v.event)) → (trs : List (v.event.den0 × Int)) →
    resp.Violated ms ∨ LateFrom resp trs ms → watchBreaks resp trs ms = true
  | [], _, h => by
    rcases h with ⟨_, _, _, _, hj, _⟩ | ⟨_, _, _, hj, _⟩ <;> simp at hj
  | m :: ms, trs, h => by
    unfold watchBreaks
    by_cases hl : (watchStep resp m trs).1 = true
    · simp [hl]
    · simp only [hl, Bool.false_or]
      refine watchBreaks_of ms _ ?_
      have hnl : ∀ p ∈ trs, decide (m.time > p.2 + (resp.withinNat : Int)) = false := by
        intro p hp
        cases hc : decide (m.time > p.2 + (resp.withinNat : Int))
        · rfl
        · exact absurd (by simp only [watchStep, List.any_eq_true]; exact ⟨p, hp, hc⟩) hl
      rcases h with ⟨i, j, trig, hij, hj, hev, hop, ht, hans⟩ | ⟨p, hp, j, hj, ht, hans⟩
      · cases i with
        | zero =>
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          refine .inr ⟨(trig, m.time), ?_, j', by simpa using hj, by simpa using ht,
            fun l hl' => by simpa using hans (l + 1) (by omega) (by omega)⟩
          have ha0 : resp.answers trig m = false := hans 0 (Nat.le_refl _) hij
          simp only [watchStep, List.mem_append, List.mem_map, List.mem_filter]
          exact .inr ⟨trig, ⟨by simpa using hev, by simp [hop, ha0]⟩, rfl⟩
        | succ i =>
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          exact .inl ⟨i, j', trig, by omega, by simpa using hj, by simpa using hev, hop, by simpa using ht,
            fun l h1 h2 => by simpa using hans (l + 1) (by omega) (by omega)⟩
      · cases j with
        | zero => exact absurd (by simpa using ht) (by simpa using hnl p hp)
        | succ j' =>
          refine .inr ⟨p, ?_, j', by simpa using hj, by simpa using ht, fun l hl' => by simpa using hans (l + 1) (by omega)⟩
          have ha0 : resp.answers p.1 m = false := hans 0 (by omega)
          simp only [watchStep, List.mem_append, List.mem_filter]
          exact .inl ⟨hp, by simp [hnl p hp, ha0]⟩

end Watch

/-- The inputs `xs` run from `n` as explore runs them: each among those it tries, none faulting or ending past the
written bounds `w`. -/
inductive Path (T : List TypeDecl) (w : Written) (sc : Tries) : Node v → List (Input v) → Prop
  | nil (n : Node v) : Path T w sc n []
  | cons {n n' : Node v} {x : Input v} {xs : List (Input v)} : x ∈ inputsOf sc n → (move T w n x).next = some n' →
    Path T w sc n' xs → Path T w sc n (x :: xs)

theorem path_breaks {P : List AnySite} (chk : Ir.Checked P T v) (hv : v.Equivariant)
    (sc : Tries) (depth cap : Nat) {resp : ResponseV v.records v.event} {r : Nat}
    (hr : v.responses[r]? = some resp) : {n : Node v} → {xs : List (Input v)} → Path T w sc n xs → {k : Nat} →
    Reach T w sc k n → (k + xs.length ≤ (bfs T v w sc depth cap checks).coverage.depth ∨
      (bfs T v w sc depth cap checks).coverage.stopped = .exhausted) →
    n.watch.length = v.responses.length → {trs : List (v.event.den0 × Int)} → n.watch[r]? = some trs →
    watchBreaks resp trs ((run T v n.state xs).2.map Result.moment) = true →
    ∃ h, (r, h) ∈ (bfs T v w sc depth cap checks).responses
  | _, [], .nil _, _, _, _, _, _, _, hb => by simp [run, watchBreaks] at hb
  | n, x :: xs, .cons hx hn hp, k, hk, hcov, hlen, trs, htrs, hb => by
    have hsteps : ((v.responses.zip n.watch).map fun (resp, trs) =>
        watchStep resp (step T v n.state x).moment trs)[r]? = some (watchStep resp (step T v n.state x).moment trs) := by
      simp only [List.getElem?_map]
      rw [(List.getElem?_zip_eq_some (z := (resp, trs))).2 ⟨hr, htrs⟩]
      rfl
    simp only [run, List.map_cons, watchBreaks, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · have hbr : r ∈ (move T w n x).broken := by
        show r ∈ (watchNext n (step T v n.state x)).1
        simp only [watchNext, List.mem_map, List.mem_filter]
        refine ⟨((watchStep resp (step T v n.state x).moment trs), r), ?_, rfl⟩
        refine ⟨List.mem_iff_getElem?.2 ⟨r, ?_⟩, hb⟩
        rw [List.getElem?_zipIdx, hsteps]
        simp
      exact (explore_covers chk hv sc depth cap hk (hcov.imp_left fun h => by simp only [List.length_cons] at h; omega)
        hx).2.2 r hbr
    · have hn' := hn
      unfold move moveOf at hn'
      simp only at hn'
      split at hn'
      · cases hn'
      · split at hn'
        rotate_left
        · cases hn'
        cases hn'
        refine path_breaks chk hv sc depth cap hr hp (.step hk hx hn)
          (hcov.imp_left fun h => by simp only [List.length_cons] at h; omega)
          (by simp [watchNext, hlen]) ?_ hb
        simp only [watchNext, List.getElem?_map, hsteps]
        rfl

/-- explore's responses cover what it reports: no run of the scope's inputs within the coverage, from the initial
state, faulting nowhere and staying within the written bounds, the initial state included, violates a response the search did not see broken, as
`ResponseV.Violated` defines it. A clock line past a firing bound is refused, so it leaves the state and the moments as
they were. -/
theorem explore_response_sound {P : List AnySite} (chk : Ir.Checked P T v)
    (hv : v.Equivariant) (sc : Tries) (depth cap : Nat) (h0 : w.state (State.init v) = true) {xs : List (Input v)}
    (hp : Path T w sc (Node.init v) xs) (hcov : xs.length ≤ (bfs T v w sc depth cap checks).coverage.depth ∨ (bfs T v w sc depth cap checks).coverage.stopped = .exhausted)
    {r : Nat} {resp : ResponseV v.records v.event}
    (hr : v.responses[r]? = some resp) (hviol : resp.Violated ((run T v (State.init v) xs).2.map Result.moment)) :
    ∃ h, (r, h) ∈ (bfs T v w sc depth cap checks).responses :=
  path_breaks chk hv sc depth cap hr hp (.init h0) (by simpa using hcov) (by simp [Node.init])
    (by simp [Node.init, List.getElem?_map, hr]) (watchBreaks_of resp _ [] (.inl hviol))

end Sim

section Commutes

theorem level_checks (cap k : Nat) (st : BfsState v) (lo hi : Nat) : (level T w sc cap k st lo hi).checks = st.checks := by
  unfold level
  have hv : ∀ (i : Nat) (n : Node v) (l : List (Input v)) (s : BfsState v),
      (l.foldl (visit T w cap k i n n.key) s).checks = s.checks := by
    intro i n l
    induction l with
    | nil => intro s; rfl
    | cons y l ih => intro s; rw [List.foldl_cons, ih]; rfl
  generalize List.range' lo (hi - lo) = is
  induction is generalizing st with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldl_cons, ih]
    split
    · exact hv _ _ _ _
    · rfl

theorem levels_checks {depth cap : Nat} : (fuel k : Nat) → depth - k ≤ fuel → (st : BfsState v) → (lo hi : Nat) →
    (sizes : Array Nat) → (levels T w sc depth cap k st lo hi sizes).st.checks = st.checks
  | 0, k, hf, st, lo, hi, sizes => by
    unfold levels
    simp only [show ¬ k < depth by omega, ↓reduceIte]
  | fuel + 1, k, hf, st, lo, hi, sizes => by
    unfold levels
    split
    · split
      · rfl
      · dsimp only
        split
        · rw [level_checks]
        · rw [levels_checks fuel (k + 1) (by omega), level_checks]
    · rfl

/-- explore's commute checks cover every node a run of the scope's inputs reaches within the coverage: where some
order of the cascade of an accepted transition from such a node reaches, within its fuel, a step in progress with two
waiting own effects of a commute target's kinds whose orders show that they do not commute, the target is among the
search's `commutes`. The check misses no such step in progress (`commuteBreak_of`), the node relates, by a chain of the
renamings `step_ren` takes, to a kept node whose accepted transitions all had their cascades checked, and related
transitions break the same targets (`commuteBreak_ren`). -/
theorem explore_commute_covers {P : List AnySite} (chk : Ir.Checked P T v)
    (hv : v.Equivariant) (sc : Tries) (depth cap : Nat) {j : Nat} {m : Node v} (hm : Reach T w sc j m)
    (hcov : j < (bfs T v w sc depth cap checks).coverage.depth ∨
      (bfs T v w sc depth cap checks).coverage.stopped = .exhausted) :
    ∀ x ∈ inputsOf sc m, (move T w m x).result.outcome = .accepted →
      ∀ c k1 k2, checks[c]? = some (k1, k2) → ∀ a, begins T m.state x = some a →
        ∀ b, Diamond.Within (ownSys T v) v.cascadeNat a b → ∀ i j (hi : i < b.own.length) (hj : j < b.own.length),
        i ≠ j → ownKindOf k1 b.own[i] = true → ownKindOf k2 b.own[j] = true →
        (commuteOrders T { b with own := dropTwo b.own i j } b.own[i] b.own[j]).violated = true →
        ∃ h, (c, h) ∈ (bfs T v w sc depth cap checks).commutes := by
  have ho : Ordered T v := ⟨hv, fun m hm => (chk.keys m hm).2⟩
  obtain ⟨st, hst, ⟨-, hc2, -⟩, -, -, -, hco, -⟩ := bfs_covers (P := P) (checks := checks) (w := w) chk hv sc depth cap
  have hch : st.checks = checks := hst ▸ levels_checks (T := T) (w := w) (sc := sc) (depth := depth) (cap := cap) depth 0
    (by omega) (BfsState.init v w checks) 0 _ _
  rw [hco]
  obtain ⟨e, -, hs, hrec⟩ := hc2 j m hm hcov
  intro x0 hx0 ha0 c k1 k2 hc a ha b hb i j hi hj hij h1 h2 hviol
  have hb0 := commuteBreak_of ha hb hi hj hij h1 h2 hviol
  obtain ⟨x, hx, -, -, -, -, hacc, -, hcb, -⟩ := sim_move chk ho hs hx0
  have hcon := (hrec x hx).commutes (hacc.1 ha0) c k1 k2 (by rw [hch]; exact hc) ((hcb k1 k2).symm.trans hb0)
  obtain ⟨h, hh⟩ := Hits.has_iff.1 hcon
  exact ⟨h, (List.mergeSort_perm _ _).symm.subset hh⟩

/-- explore's commute verdicts speak for every order of the cascades they cover: from a node a run of the scope's
inputs reaches within the coverage, on an accepted input explore tries, where every two own effects that wait together
at a step in progress some order of the cascade reaches within its fuel are of the kinds of a commute target the search
did not find broken, every order of the cascade ends as `settle` does, up to renaming the names it made, or both
fault. The inputs explore tries are valid, so the node's names stay below its counter (`Reach.supp`). The search
checks every such step in progress (`explore_commute_covers`), orders it reads as not violated commute
(`commuteOrders_sound`), and effects that commute in twos wherever they wait give every order one end
(`cascade_agrees`). -/
theorem explore_cascades_agree {P : List AnySite} (chk : Ir.Checked P T v) (hv : v.Equivariant) (sc : Tries)
    (depth cap : Nat) {j : Nat} {m : Node v} (hm : Reach T w sc j m)
    (hcov : j < (bfs T v w sc depth cap checks).coverage.depth ∨
      (bfs T v w sc depth cap checks).coverage.stopped = .exhausted)
    {x : Input v} (hx : x ∈ inputsOf sc m) (hacc : (move T w m x).result.outcome = .accepted)
    {a : Acc v} (ha : begins T m.state x = some a)
    (hpairs : ∀ b, Diamond.Within (ownSys T v) v.cascadeNat a b → ∀ i k (hi : i < b.own.length)
      (hk : k < b.own.length), i ≠ k → ∃ c k1 k2, checks[c]? = some (k1, k2) ∧ ownKindOf k1 b.own[i] = true ∧
        ownKindOf k2 b.own[k] = true ∧ ∀ h, (c, h) ∉ (bfs T v w sc depth cap checks).commutes)
    {r : Except Fault (Acc v)} (hr : Diamond.Runs (ownSys T v) v.cascadeNat a r) :
    Diamond.Agree (Same a.state.fresh a.state.nextId) r (settle T v.cascadeNat a) := by
  have hinv := hm.inv chk.sites chk.reach
  obtain ⟨hs, hsh⟩ := hm.supp chk hv
  refine cascade_agrees T hv (J := fun n b => PendingInv P b.state ∧ QueueOk P b ∧
      ∀ c, Diamond.Within (ownSys T v) n b c → Diamond.Within (ownSys T v) v.cascadeNat a c)
    (fun n b ⟨i, hi⟩ d ⟨hbi, hbq, hbw⟩ hd => ?_) (fun n b hsb ⟨hbi, hbq, hbw⟩ i k hi hk hik => ?_) v.cascadeNat a
    (begins_supp T hv hs hinv.below (inputsOf_valid chk hinv hs hsh hx) ha)
    ⟨begins_stepInv T chk.sites chk.reach hinv ha, begins_queue T chk.sites chk.reach hinv ha, fun _ h => h⟩ hr
  · have hd' := hd
    simp only [ownSys, Fin.getElem_fin] at hd'
    have hq' : QueueOk P { b with own := b.own.eraseIdx i } := fun y hy => hbq y (List.mem_of_mem_eraseIdx hy)
    exact ⟨runOwn_inv T chk.sites chk.reach { b with own := b.own.eraseIdx i } hbi _ hd',
      runOwn_queue T chk.sites chk.reach { b with own := b.own.eraseIdx i } hbi hq' _ hd',
      fun c hc => hbw c (.step ⟨i, hi⟩ hd hc)⟩
  · refine commuteOrders_sound chk hv (a0 := { b with own := dropTwo b.own i k })
      (fun P hP => (hsb P hP).sub_own fun y hy => mem_dropTwo hy) hbi
      (fun y hy => hbq y (mem_dropTwo hy)) (fun P hP => (hsb P hP).2.2 _ (List.getElem_mem hi))
      (fun P hP => (hsb P hP).2.2 _ (List.getElem_mem hk)) ?_
    obtain ⟨c, k1, k2, hc, h1, h2, hn⟩ := hpairs b (hbw b .refl) i k hi hk hik
    cases hviol : (commuteOrders T { b with own := dropTwo b.own i k } b.own[i] b.own[k]).violated with
    | false => rfl
    | true =>
      obtain ⟨h, hh⟩ := explore_commute_covers chk hv sc depth cap hm hcov x hx hacc c k1 k2 hc a ha b
        (hbw b .refl) i k hi hk hik h1 h2 hviol
      exact (hn h hh).elim

end Commutes

section Pairs
variable {κ ν : Type} [BEq κ] [Hashable κ]

theorem foldl_contains {α : Type} (f : Std.HashMap κ ν → α → Std.HashMap κ ν)
    (hf : ∀ acc y k, acc.contains k = true → (f acc y).contains k = true) :
    (l : List α) → (acc : Std.HashMap κ ν) → (k : κ) → acc.contains k = true → (l.foldl f acc).contains k = true
  | [], _, _, h => h
  | y :: l, acc, k, h => foldl_contains f hf l (f acc y) k (hf acc y k h)

theorem foldl_contains_of_mem {α : Type} (f : Std.HashMap κ ν → α → Std.HashMap κ ν)
    (hf : ∀ acc y k, acc.contains k = true → (f acc y).contains k = true) {y : α} {k : κ}
    (hy : ∀ acc, (f acc y).contains k = true) :
    (l : List α) → y ∈ l → (acc : Std.HashMap κ ν) → (l.foldl f acc).contains k = true
  | z :: l, hm, acc => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact foldl_contains f hf l _ k (hy acc)
    · exact foldl_contains_of_mem f hf hy l hm (f acc z)

end Pairs

section PairsFound
variable {T : List TypeDecl} {v : ServiceV}

/-- The step `kindPairs` takes for the second kind `b` after the first kind's entry `(a, i, x)`. -/
theorem kindPairs_step (a b : InputKind) (i : Nat) (x : Input v) (acc : Std.HashMap (InputKind × InputKind) (Nat × Input v))
    (k : InputKind × InputKind) :
    (acc.contains k = true → (match acc.get? (a, b) with
      | some (i', _) => if i' ≤ i then acc else acc.insert (a, b) (i, x)
      | none => acc.insert (a, b) (i, x)).contains k = true) ∧
    (match acc.get? (a, b) with
      | some (i', _) => if i' ≤ i then acc else acc.insert (a, b) (i, x)
      | none => acc.insert (a, b) (i, x)).contains (a, b) = true := by
  constructor
  · intro h
    split
    · split
      · exact h
      · simp [Std.HashMap.contains_insert, h]
    · simp [Std.HashMap.contains_insert, h]
  · split
    · rename_i hg
      split
      · rw [Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, hg]; rfl
      · simp [Std.HashMap.contains_insert]
    · simp [Std.HashMap.contains_insert]

-- A key with no pair entry has seen no kind yet: the empty list is the meaning, as in `visit`.
set_option linter.tazuna.silentDefault false in
/-- Where a kept node's key holds `a` as a first and `b` as a second, `kindPairs` holds the pair. -/
theorem kindPairs_contains (st : BfsState v) {j : Nat} (hj : j < st.nodes.size) {a b : InputKind} {i : Nat}
    {x : Input v} (hin : (a, i, x) ∈ st.pairIn.getD (st.nodes[j]).1.key [])
    (hout : b ∈ st.pairOut.getD (st.nodes[j]).1.key []) : (kindPairs st).contains (a, b) = true := by
  unfold kindPairs
  have inner : ∀ (a' : InputKind) (i' : Nat) (x' : Input v) (bs : List InputKind)
      (acc : Std.HashMap (InputKind × InputKind) (Nat × Input v)) k, acc.contains k = true →
      (bs.foldl (fun acc b => match acc.get? (a', b) with
        | some (i'', _) => if i'' ≤ i' then acc else acc.insert (a', b) (i', x')
        | none => acc.insert (a', b) (i', x')) acc).contains k = true :=
    fun a' i' x' bs => foldl_contains _ (fun acc b k h => (kindPairs_step a' b i' x' acc k).1 h) bs
  have middle : ∀ (bs : List InputKind) (es : List (InputKind × Nat × Input v))
      (acc : Std.HashMap (InputKind × InputKind) (Nat × Input v)) k, acc.contains k = true →
      (es.foldl (fun acc (e : InputKind × Nat × Input v) => bs.foldl (fun acc b => match acc.get? (e.1, b) with
        | some (i'', _) => if i'' ≤ e.2.1 then acc else acc.insert (e.1, b) (e.2.1, e.2.2)
        | none => acc.insert (e.1, b) (e.2.1, e.2.2)) acc) acc).contains k = true :=
    fun bs es => foldl_contains _ (fun acc e k h => inner e.1 e.2.1 e.2.2 bs acc k h) es
  refine foldl_contains_of_mem _ (fun acc j' k h => ?_) (y := j) (fun acc => ?_) _ (List.mem_range.2 hj) _
  · dsimp only
    split
    · exact middle _ _ acc k h
    · exact h
  · dsimp only
    rw [Array.getElem?_eq_getElem hj]
    dsimp only
    refine foldl_contains_of_mem _ (fun acc e k h => inner e.1 e.2.1 e.2.2 _ acc k h) (y := (a, i, x))
      (fun acc => ?_) _ hin acc
    exact foldl_contains_of_mem _ (fun acc b' k h => (kindPairs_step a b' i x acc k).1 h) (y := b)
      (fun acc => (kindPairs_step a b i x acc (a, b)).2) _ hout acc

/-- explore's pairs of input kinds miss no run of its coverage: from a node reached in `j` inputs, where `j + 2`
inputs are within `coverage.depth` or no state was left, an accepted input of kind `a` that changes the state (no
chain of renamings relates the states before and after it) followed by an input of kind `b` whose step takes place
(neither faults nor is refused) is a pair the search kept. So a pair it did not keep (`Explore.pairUnreached`) has no such run within the coverage. -/
theorem explore_pairs_sound {P : List AnySite} (chk : Ir.Checked P T v)
    (hv : v.Equivariant) (sc : Tries) (depth cap : Nat) {j : Nat} {m : Node v} (hm : Reach T w sc j m)
    (hcov : j + 1 < (bfs T v w sc depth cap checks).coverage.depth ∨ (bfs T v w sc depth cap checks).coverage.stopped = .exhausted)
    {x : Input v} (hx : x ∈ inputsOf sc m) {a : InputKind} (ha : inputKind T v m.state x = some a)
    (hacc : (move T w m x).result.outcome = .accepted) {m' : Node v} (hn : (move T w m x).next = some m')
    (hch : ¬ Sim P m m') {y : Input v} (hy : y ∈ inputsOf sc m') {b : InputKind}
    (hb : inputKind T v m'.state y = some b) (htk : (move T w m' y).result.outcome.taken = true) :
    (bfs T v w sc depth cap checks).pairs.contains (a, b) = true := by
  have ho : Ordered T v := ⟨hv, fun m hm => (chk.keys m hm).2⟩
  obtain ⟨st, -, ⟨hg, -, hc3⟩, -, -, -, -, hp⟩ := bfs_covers (P := P) (checks := checks) chk hv sc depth cap
  rw [hp]
  obtain ⟨i, hi, hs, hcl, htg⟩ := hc3 j m hm hcov
  obtain ⟨x', hx', -, -, -, hrel, hacc', hk, -⟩ := sim_move chk ho hs hx
  rw [hn] at hrel
  revert hrel
  generalize hnext : (move T w (st.nodes[i]).1 x').next = o
  intro hrel
  cases hrel with
  | some hsim =>
    rename_i n''
    obtain ⟨i', hi', hkey, hcl'⟩ := htg x' hx' n'' hnext
    obtain ⟨k0, hk0⟩ := hg.reach i hi
    have hinv'' := (Reach.step hk0 hx' hnext).inv chk.sites chk.reach
    have hinvi := hk0.inv chk.sites chk.reach
    have hne : n''.key ≠ (st.nodes[i]).1.key := fun he =>
      hch (hs.trans (Sim.tail hsim ⟨key_link chk hv hinv'' hinvi he, hinv'', hinvi⟩).symm)
    obtain ⟨⟨a', i0, x0⟩, he, hea⟩ := (hcl x' hx').pairIn a n'' (hk.symm.trans ha) (hacc'.1 hacc) hnext hne
    cases hea
    obtain ⟨k1, hk1⟩ := hg.reach i' hi'
    have hinvi' := hk1.inv chk.sites chk.reach
    have hs' : Sim P m' (st.nodes[i']).1 :=
      Sim.tail hsim ⟨key_link chk hv hinv'' hinvi' hkey.symm, hinv'', hinvi'⟩
    obtain ⟨y', hy', -, -, -, -, -, hk2, -, ht2⟩ := sim_move chk ho hs' hy
    have hout := (hcl' y' hy').pairOut b (hk2.symm.trans hb) (ht2.symm.trans htk)
    rw [← hkey] at he
    exact kindPairs_contains st hi' he hout

end PairsFound

end Tazuna.Explore
