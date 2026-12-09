import Tazuna.Explore.Move
import Tazuna.Explore.Link
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas

namespace Tazuna.Explore

open Tazuna.Ir Tazuna.Ir.Step

variable {T : List TypeDecl} {v : ServiceV} {w : Written} {sc : Tries}

inductive Reach (w : Written) (sc : Tries) : Nat → Node v → Prop
  | init : w.state (State.init v) = true → Reach w sc 0 (Node.init v)
  | step {k : Nat} {n n' : Node v} {x : Input v} : Reach w sc k n → x ∈ inputsOf sc n →
    (move w n x).next = some n' → Reach w sc (k + 1) n'

/-- A step that does not take place keeps the state it halts in, and shows no event and sends nothing. -/
theorem step_untaken {s : State v} {x : Input v} (h : (step v s x).outcome.taken = false) :
    (step v s x).state = haltState s x ∧ (step v s x).events = [] ∧ (step v s x).out = [] := by
  revert h
  refine step_cases (motive := fun r => r.outcome.taken = false → r.state = haltState s x ∧ r.events = [] ∧ r.out = [])
    (fun _ _ _ => ⟨rfl, rfl, rfl⟩) (fun a _ h => ?_)
  unfold finish ended at *
  split at h <;> (try split at h) <;> simp_all [Outcome.taken]

/-- A refused step leaves the state as it was: only a command, never refused, moves the fresh-id counter. -/
theorem step_refused {s : State v} {x : Input v} {why : NotEnabled} (h : (step v s x).outcome = .halted (.refused why)) :
    (step v s x).state = s ∧ (step v s x).events = [] := by
  obtain ⟨hs, he, -⟩ := step_untaken (by rw [h]; rfl)
  refine ⟨?_, he⟩
  rw [hs]
  cases x with
  | command i c inp =>
    exfalso
    revert h
    refine step_cases (motive := fun r => r.outcome = .halted (.refused why) → False) (fun hh hb ho => ?_)
      (fun a _ ho => ?_)
    · obtain ⟨w, rfl, -⟩ | ⟨b, j, rfl, -⟩ | ⟨f, rfl, -⟩ := done_inv hb <;> cases ho
    · rcases finish_outcome _ a with h | ⟨f, h⟩ <;> rw [h] at ho <;> cases ho
  | _ => rfl

theorem move_next_state {n n' : Node v} {x : Input v} (h : (move w n x).next = some n') :
    n'.state = (step v n.state x).state := by
  unfold move moveOf at h
  simp only at h
  split at h
  · cases h
  · rename_i ho
    cases h
    exact (step_refused ho).1.symm
  · split at h
    · cases h; rfl
    · cases h

theorem Reach.inv {P : List AnySite} (hP : SitesUnique P) (hv : v.Reach P) {k : Nat} {n : Node v}
    (h : Reach w sc k n) : PendingInv P n.state := by
  induction h with
  | init => exact init_inv
  | step _ _ hn ih => rw [move_next_state hn]; exact step_inv hP hv _ ih _

section Valid

variable {P : ValRen}

end Valid

structure Recorded (w : Written) (st : BfsState v) (n : Node v) (x : Input v) : Prop where
  classes : ∀ c ∈ classes v x (move w n x).result, st.classes.has c = true
  faults : ∀ f, (move w n x).result.outcome = .halted (.fault f) → st.faults.has f = true
  responses : ∀ j ∈ (move w n x).broken, st.responses.has j = true
  pairIn : ∀ a n', inputKind v n.state x = some a → (move w n x).result.outcome = .accepted →
    (move w n x).next = some n' → n'.key ≠ n.key → ∃ e ∈ kindsAt st.pairIn n'.key, e.1 = a
  pairOut : ∀ b, inputKind v n.state x = some b → (move w n x).result.outcome.taken = true →
    b ∈ kindsAt st.pairOut n.key

structure Extends (st st' : BfsState v) : Prop where
  classes : ∀ c, st.classes.has c = true → st'.classes.has c = true
  faults : ∀ f, st.faults.has f = true → st'.faults.has f = true
  responses : ∀ j, st.responses.has j = true → st'.responses.has j = true
  seen : ∀ key, st.seen.contains key = true → st'.seen.contains key = true
  size : st.nodes.size ≤ st'.nodes.size
  nodes : ∀ i (h : i < st.nodes.size), st'.nodes[i]'(Nat.lt_of_lt_of_le h size) = st.nodes[i]
  pairIn : ∀ key e, e ∈ kindsAt st.pairIn key → e ∈ kindsAt st'.pairIn key
  pairOut : ∀ key b, b ∈ kindsAt st.pairOut key → b ∈ kindsAt st'.pairOut key
  full : st.full = true → st'.full = true

theorem Extends.refl (st : BfsState v) : Extends st st :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, Nat.le_refl _, fun _ _ => rfl, fun _ _ h => h,
    fun _ _ h => h, id⟩

theorem Extends.trans {st st' st'' : BfsState v} (h : Extends st st') (h' : Extends st' st'') : Extends st st'' :=
  ⟨fun c hc => h'.classes c (h.classes c hc), fun f hf => h'.faults f (h.faults f hf),
    fun j hj => h'.responses j (h.responses j hj), fun k hk => h'.seen k (h.seen k hk), Nat.le_trans h.size h'.size,
    fun i hi => (h'.nodes i (Nat.lt_of_lt_of_le hi h.size)).trans (h.nodes i hi),
    fun k e he => h'.pairIn k e (h.pairIn k e he), fun k b hb => h'.pairOut k b (h.pairOut k b hb),
    h'.full ∘ h.full⟩

theorem Recorded.mono {st st' : BfsState v} (h : Extends st st') {n : Node v} {x : Input v} (hr : Recorded w st n x) :
    Recorded w st' n x :=
  ⟨fun c hc => h.classes c (hr.classes c hc), fun f hf => h.faults f (hr.faults f hf),
    fun j hj => h.responses j (hr.responses j hj),
    fun a n' hk ha hn hne => (hr.pairIn a n' hk ha hn hne).imp fun e he => ⟨h.pairIn _ e he.1, he.2⟩,
    fun b hk hf => h.pairOut _ b (hr.pairOut b hk hf)⟩

structure Good (w : Written) (sc : Tries) (st : BfsState v) : Prop where
  seen : ∀ key, st.seen.contains key = true → ∃ i, ∃ h : i < st.nodes.size, (st.nodes[i]).1.key = key
  reach : ∀ i (h : i < st.nodes.size), ∃ k, Reach w sc k (st.nodes[i]).1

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
variable {cap k i : Nat} {ps : List (Input v)} {n : Node v} {st : BfsState v} {x : Input v}

theorem keep_spec (next : Option (Node v)) :
    (∀ key, st.seen.contains key = true → (keep cap ps x st (next.map fun n' => (n', n'.key))).2.1.contains key = true) ∧
    ((keep cap ps x st (next.map fun n' => (n', n'.key))).1 = st.nodes ∧
        (∀ key, (keep cap ps x st (next.map fun n' => (n', n'.key))).2.1.contains key = true → st.seen.contains key = true) ∨
      ∃ n', next = some n' ∧ (keep cap ps x st (next.map fun n' => (n', n'.key))).1 = st.nodes.push (n', x :: ps) ∧
        ∀ key, (keep cap ps x st (next.map fun n' => (n', n'.key))).2.1.contains key = true → st.seen.contains key = true ∨ n'.key = key) ∧
    (∀ n', next = some n' → (keep cap ps x st (next.map fun n' => (n', n'.key))).2.2 = true ∨ (keep cap ps x st (next.map fun n' => (n', n'.key))).2.1.contains n'.key = true) ∧
    (st.full = true → (keep cap ps x st (next.map fun n' => (n', n'.key))).2.2 = true) := by
  cases next with
  | none => exact ⟨fun _ h => h, .inl ⟨rfl, fun _ h => h⟩, (fun _ h => nomatch h), fun h => h⟩
  | some n' =>
    simp only [Option.map, keep]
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

theorem mem_kindsAt_append {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] {m : Std.HashMap κ (List α)} {k k' : κ}
    {a e : α} (he : e ∈ kindsAt m k') : e ∈ kindsAt (m.insert k (kindsAt m k ++ [a])) k' := by
  unfold kindsAt at he ⊢
  rw [Std.HashMap.getD_insert]
  split
  · rename_i h
    rw [beq_iff_eq] at h
    subst h
    exact List.mem_append_left _ he
  · exact he

theorem mem_kindsAt_append_self {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] {m : Std.HashMap κ (List α)} {k : κ}
    {a : α} : a ∈ kindsAt (m.insert k (kindsAt m k ++ [a])) k := by
  simp [kindsAt]

theorem visit_pairs :
    (∀ key e, e ∈ kindsAt st.pairIn key → e ∈ kindsAt (visit w cap k i ps n n.key st x).pairIn key) ∧
    (∀ key b, b ∈ kindsAt st.pairOut key → b ∈ kindsAt (visit w cap k i ps n n.key st x).pairOut key) ∧
    (∀ a n', inputKind v n.state x = some a → (move w n x).result.outcome = .accepted →
      (move w n x).next = some n' → n'.key ≠ n.key →
      ∃ e ∈ kindsAt (visit w cap k i ps n n.key st x).pairIn n'.key, e.1 = a) ∧
    (∀ b, inputKind v n.state x = some b → (move w n x).result.outcome.taken = true →
      b ∈ kindsAt (visit w cap k i ps n n.key st x).pairOut n.key) := by
  refine ⟨fun key e he => ?_, fun key b hb => ?_, fun a n' hk ho hn hne => ?_, fun b hk hf => ?_⟩
  · simp only [visit]
    split
    · split
      · exact he
      · exact mem_kindsAt_append he
    · exact he
  · simp only [visit]
    split
    · split
      · exact hb
      · exact mem_kindsAt_append hb
    · exact hb
  · simp only [visit, hk, ho, hn, Option.map]
    split
    · rename_i hc
      have hany : (kindsAt st.pairIn n'.key).any (·.1 == a) = true := by
        simpa [hne] using hc
      obtain ⟨e, he, hea⟩ := List.any_eq_true.1 hany
      exact ⟨e, he, by simpa using hea⟩
    · exact ⟨(a, i, ps, x), mem_kindsAt_append_self, rfl⟩
  · simp only [visit, hk, hf, Bool.not_true, Bool.false_or]
    split
    · next hc => simpa using hc
    · exact mem_kindsAt_append_self

theorem visit_spec (hg : Good w sc st) (hn : ∃ k, Reach w sc k n) (hx : x ∈ inputsOf sc n) :
    Good w sc (visit w cap k i ps n n.key st x) ∧ Extends st (visit w cap k i ps n n.key st x) ∧
      Recorded w (visit w cap k i ps n n.key st x) n x ∧
      (∀ n', (move w n x).next = some n' →
        (visit w cap k i ps n n.key st x).full = true ∨ (visit w cap k i ps n n.key st x).seen.contains n'.key = true) := by
  obtain ⟨p1, p2, p3, p4⟩ := visit_pairs (w := w) (cap := cap) (k := k) (i := i) (n := n) (st := st) (x := x)
  obtain ⟨kk, hkk⟩ := hn
  have hc := foldl_addHit ⟨k + 1, ps, x⟩ (classes v x (move w n x).result) st.classes
  have hr := foldl_addHit ⟨k + 1, ps, x⟩ (move w n x).broken st.responses
  have hf : (∀ f, st.faults.has f = true → (match (move w n x).result.outcome with
        | .halted (.fault f) => addHit ⟨k + 1, ps, x⟩ st.faults f
        | _ => st.faults).has f = true) ∧
      (∀ f, (move w n x).result.outcome = .halted (.fault f) → (match (move w n x).result.outcome with
        | .halted (.fault f) => addHit ⟨k + 1, ps, x⟩ st.faults f
        | _ => st.faults).has f = true) := by
    generalize (move w n x).result.outcome = o
    cases o with
    | accepted => exact ⟨fun _ h => h, fun _ h => nomatch h⟩
    | halted o =>
      cases o with
      | fault f =>
        refine ⟨fun d hd => addHit_mono _ _ f d hd, fun d hd => ?_⟩
        simp only [Outcome.halted.injEq, Halt.fault.injEq] at hd
        subst hd
        exact addHit_self _ _ _
      | _ => exact ⟨fun _ h => h, fun _ h => nomatch h⟩
  have hk := keep_spec (cap := cap) (ps := ps) (x := x) (st := st) (move w n x).next
  unfold visit at p1 p2 p3 p4 ⊢
  dsimp only at p1 p2 p3 p4 ⊢
  obtain ⟨hk1, hk2, hk3, hk4⟩ := hk
  refine ⟨⟨fun key hkey => ?_, fun j hj => ?_⟩,
    ⟨hc.1, hf.1, hr.1, hk1, ?_, ?_, p1, p2, hk4⟩, ⟨hc.2, hf.2, hr.2, p3, p4⟩, hk3⟩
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

def Done (w : Written) (st : BfsState v) (n : Node v) (x : Input v) : Prop :=
  Recorded w st n x ∧ ∀ n', (move w n x).next = some n' → st.full = true ∨ st.seen.contains n'.key = true

theorem Done.mono {st st' : BfsState v} (h : Extends st st') {n : Node v} {x : Input v} (hd : Done w st n x) :
    Done w st' n x :=
  ⟨hd.1.mono h, fun n' hn => (hd.2 n' hn).imp (h.full ·) (h.seen _ ·)⟩

theorem level_spec {cap k : Nat} {st : BfsState v} (hg : Good w sc st) (lo hi : Nat) (hhi : hi ≤ st.nodes.size) :
    Good w sc (level w sc cap k st lo hi) ∧ Extends st (level w sc cap k st lo hi) ∧
      ∀ i (h : i < st.nodes.size), lo ≤ i → i < hi → ∀ x ∈ inputsOf sc (st.nodes[i]).1,
        Done w (level w sc cap k st lo hi) (st.nodes[i]).1 x := by
  have hext' : ∀ s : BfsState v, Extends s s := Extends.refl
  have htr : ∀ s s' s'' : BfsState v, Extends s s' → Extends s' s'' → Extends s s'' := fun _ _ _ h h' => h.trans h'
  obtain ⟨h1, h2, h3⟩ := foldl_spec (l := List.range' lo (hi - lo))
    (I := fun s => Good w sc s ∧ Extends st s)
    (E := Extends)
    (Q := fun s i => ∀ (h : i < st.nodes.size), ∀ x ∈ inputsOf sc (st.nodes[i]).1, Done w s (st.nodes[i]).1 x)
    (f := fun st i => match st.nodes[i]? with
      | some (n, ps) =>
        let nk := n.key
        (inputsOf sc n).foldl (visit w cap k i ps n nk) st
      | none => st)
    hext' htr (fun s s' i h hq hi x hx => (hq hi x hx).mono h) (fun s i hi ⟨hgs, hes⟩ => by
      have hilt : i < st.nodes.size := by simp [List.mem_range'] at hi; omega
      have hsi : s.nodes[i]? = some st.nodes[i] := by
        rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hilt hes.size), hes.nodes i hilt]
      simp only [hsi]
      have hreach := hg.reach i hilt
      obtain ⟨g1, g2, g3⟩ := foldl_spec (l := inputsOf sc (st.nodes[i]).1)
        (I := Good w sc) (E := Extends) (Q := fun s x => Done w s (st.nodes[i]).1 x)
        (f := visit w cap k i (st.nodes[i]).2 (st.nodes[i]).1 (st.nodes[i]).1.key) hext' htr (fun _ _ _ h hq => hq.mono h)
        (fun s x hx hgs => by
          obtain ⟨v1, v2, v3, v4⟩ := visit_spec (cap := cap) (k := k) (i := i) (ps := (st.nodes[i]).2) (st := s) hgs hreach hx
          exact ⟨v1, v2, v3, v4⟩) s hgs
      exact ⟨⟨g1, htr _ _ _ hes g2⟩, g2, fun _ x hx => g3 x hx⟩) st ⟨hg, hext' st⟩
  exact ⟨h1.1, h2, fun i hs hlo hhi' x hx => h3 i (List.mem_range'_1.2 ⟨hlo, by omega⟩) hs x hx⟩

end Visit

section Sim
variable {P : List AnySite}

def LinkInv (P : List AnySite) (a b : Node v) : Prop := Link a b ∧ PendingInv P a.state ∧ PendingInv P b.state

inductive Sim (P : List AnySite) : Node v → Node v → Prop
  | refl (a : Node v) : Sim P a a
  | tail {a b c : Node v} : Sim P a b → LinkInv P b c → Sim P a c

theorem LinkInv.symm {a b : Node v} (h : LinkInv P a b) : LinkInv P b a := ⟨h.1.symm, h.2.2, h.2.1⟩

theorem Sim.trans {a b c : Node v} (h1 : Sim P a b) (h2 : Sim P b c) : Sim P a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hl ih => exact .tail ih hl

theorem Sim.symm {a b : Node v} (h : Sim P a b) : Sim P b a := by
  induction h with
  | refl => exact .refl _
  | tail _ hl ih => exact (Sim.tail (.refl _) hl.symm).trans ih

theorem option_rel_refl {α : Type} {r : α → α → Prop} (hr : ∀ a, r a a) : (x : Option α) → Option.Rel r x x
  | none => .none
  | some a => .some (hr a)

theorem sim_move (chk : Ir.Checked P v) (ho : Ordered v) {a b : Node v} (h : Sim P a b) {x : Input v} (hx : x ∈ inputsOf sc a) :
    ∃ x' ∈ inputsOf sc b, classes v x (move w a x).result = classes v x' (move w b x').result ∧
      (∀ f, (move w a x).result.outcome = .halted (.fault f) ↔ (move w b x').result.outcome = .halted (.fault f)) ∧
      (move w a x).broken = (move w b x').broken ∧ Option.Rel (Sim P) (move w a x).next (move w b x').next ∧
      ((move w a x).result.outcome = .accepted ↔ (move w b x').result.outcome = .accepted) ∧
      inputKind v a.state x = inputKind v b.state x' ∧
      (move w a x).result.outcome.taken = (move w b x').result.outcome.taken := by
  induction h with
  | refl => exact ⟨x, hx, rfl, fun _ => Iff.rfl, rfl, option_rel_refl Sim.refl _, Iff.rfl, rfl, rfl⟩
  | @tail b c h1 hl ih =>
    obtain ⟨xb, hxb, e1, e2, e3, e4, e5, e6, e8⟩ := ih
    obtain ⟨xc, hxc, f1, f2, f3, f4, f5, f6, f8⟩ := link_move chk ho w sc hl.1 hl.2.1 hxb
    refine ⟨xc, hxc, e1.trans f1, fun f => (e2 f).trans (f2 f), e3.trans f3, ?_, e5.trans f5, e6.trans f6,
      e8.trans f8⟩
    have hb' : ∀ n', (move w b xb).next = some n' → PendingInv P n'.state := fun n' hn => by
      rw [move_next_state hn]; exact step_inv chk.sites chk.reach _ hl.2.1 _
    have hc' : ∀ n', (move w c xc).next = some n' → PendingInv P n'.state := fun n' hn => by
      rw [move_next_state hn]; exact step_inv chk.sites chk.reach _ hl.2.2 _
    revert e4 f4 hb' hc'
    generalize (move w a x).next = na
    generalize (move w b xb).next = nb
    generalize (move w c xc).next = nc
    intro e4 f4 hb' hc'
    cases e4 with
    | none => cases f4; exact .none
    | some hs =>
      cases f4 with
      | some hl' => exact .some (.tail hs ⟨hl', hb' _ rfl, hc' _ rfl⟩)

theorem sim_step (chk : Ir.Checked P v) (hv : v.Equivariant) {st : BfsState v} (hg : Good w sc st) {i : Nat}
    (hi : i < st.nodes.size)
    (hcl : ∀ x ∈ inputsOf sc (st.nodes[i]).1, ∀ n', (move w (st.nodes[i]).1 x).next = some n' →
      st.seen.contains n'.key = true)
    {m0 m : Node v} (hs : Sim P m0 (st.nodes[i]).1) {x : Input v}
    (hx : x ∈ inputsOf sc m0) (hn : (move w m0 x).next = some m) :
    ∃ i' : Nat, ∃ h : i' < st.nodes.size, Sim P m (st.nodes[i']).1 := by
  have ho : Ordered v := ⟨hv, fun m hm => (chk.keys m hm).2⟩
  obtain ⟨x', hx', -, -, -, hrel, -⟩ := sim_move chk ho hs hx
  rw [hn] at hrel
  revert hrel
  generalize hnext : (move w (st.nodes[i]).1 x').next = o
  intro hrel
  cases hrel with
  | some hsim =>
    rename_i n''
    obtain ⟨i', hi', hkey⟩ := hg.seen _ (hcl x' hx' n'' hnext)
    obtain ⟨k, hk⟩ := hg.reach i hi
    obtain ⟨k', hk'⟩ := hg.reach i' hi'
    have hn'' : Reach w sc (k + 1) n'' := .step hk hx' hnext
    exact ⟨i', hi', .tail hsim ⟨key_link chk hv (hn''.inv chk.sites chk.reach) (hk'.inv chk.sites chk.reach) hkey.symm,
      hn''.inv chk.sites chk.reach, hk'.inv chk.sites chk.reach⟩⟩

theorem closed_all (chk : Ir.Checked P v) (hv : v.Equivariant) {st : BfsState v} (hg : Good w sc st)
    (hcl : ∀ i (h : i < st.nodes.size), ∀ x ∈ inputsOf sc (st.nodes[i]).1, ∀ n',
      (move w (st.nodes[i]).1 x).next = some n' → st.seen.contains n'.key = true)
    (h0 : w.state (State.init v) = true → ∃ i, ∃ h : i < st.nodes.size, Sim P (Node.init v) (st.nodes[i]).1) :
    ∀ {j : Nat} {m : Node v}, Reach w sc j m → ∃ i, ∃ h : i < st.nodes.size, Sim P m (st.nodes[i]).1 := by
  intro j m hm
  induction hm with
  | init h => exact h0 h
  | step hm0 hx hn ih =>
    obtain ⟨i, hi, hs⟩ := ih
    exact sim_step chk hv hg hi (hcl i hi) hs hx hn

def Closed (w : Written) (sc : Tries) (st : BfsState v) (n : Node v) : Prop :=
  ∀ x ∈ inputsOf sc n, Recorded w st n x

def Covers (P : List AnySite) (w : Written) (sc : Tries) (st : BfsState v) (covered : Nat)
    (stopped : Stopped) : Prop :=
  Good w sc st ∧
  (∀ j m, Reach w sc j m → (j < covered ∨ stopped = .exhausted) → ∃ e ∈ st.nodes, Sim P m e.1 ∧ Closed w sc st e.1) ∧
  (∀ j m, Reach w sc j m → (j + 1 < covered ∨ stopped = .exhausted) →
    ∃ i, ∃ h : i < st.nodes.size, Sim P m (st.nodes[i]).1 ∧ Closed w sc st (st.nodes[i]).1 ∧
      ∀ x ∈ inputsOf sc (st.nodes[i]).1, ∀ n', (move w (st.nodes[i]).1 x).next = some n' →
        ∃ i', ∃ h' : i' < st.nodes.size, (st.nodes[i']).1.key = n'.key ∧ Closed w sc st (st.nodes[i']).1)

theorem stop_case (chk : Ir.Checked P v) (hv : v.Equivariant) {st : BfsState v} {k pl lo hi : Nat}
    (hg : Good w sc st) (hhi : hi = st.nodes.size) (hpl : pl ≤ lo)
    (hC : ∀ i (h : i < st.nodes.size), i < lo → ∀ x ∈ inputsOf sc (st.nodes[i]).1,
      Recorded w st (st.nodes[i]).1 x ∧
        ∀ n', (move w (st.nodes[i]).1 x).next = some n' → st.seen.contains n'.key = true)
    (hT : ∀ i (h : i < st.nodes.size), i < pl → ∀ x ∈ inputsOf sc (st.nodes[i]).1, ∀ n',
      (move w (st.nodes[i]).1 x).next = some n' → ∃ i', ∃ h' : i' < st.nodes.size, i' < lo ∧ (st.nodes[i']).1.key = n'.key)
    (hE : ∀ j, j + 1 < k → ∀ m, Reach w sc j m → ∃ i, ∃ h : i < st.nodes.size, i < pl ∧ Sim P m (st.nodes[i]).1)
    (hD1 : ∀ j < k, ∀ m, Reach w sc j m → ∃ i, ∃ h : i < st.nodes.size, i < lo ∧ Sim P m (st.nodes[i]).1)
    (hD2 : ∀ j ≤ k, ∀ m, Reach w sc j m → ∃ i, ∃ h : i < st.nodes.size, Sim P m (st.nodes[i]).1)
    {e : Stopped} (he : e = .exhausted → lo = hi) : Covers P w sc st k e := by
  have hcl : ∀ i (h : i < st.nodes.size), i < lo → Closed w sc st (st.nodes[i]).1 :=
    fun i h hi x hx => (hC i h hi x hx).1
  have hall : e = .exhausted → (∀ i (h : i < st.nodes.size), i < lo) ∧
      ∀ {j : Nat} {m : Node v}, Reach w sc j m → ∃ i, ∃ h : i < st.nodes.size, Sim P m (st.nodes[i]).1 := by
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

theorem levels_spec (chk : Ir.Checked P v) (hv : v.Equivariant) {depth cap : Nat} :
    (fuel k : Nat) → (st : BfsState v) → (pl lo hi : Nat) → (sizes : Array Nat) → depth - k ≤ fuel →
    Good w sc st → hi = st.nodes.size → pl ≤ lo → lo ≤ hi →
    (∀ i (h : i < st.nodes.size), i < lo → ∀ x ∈ inputsOf sc (st.nodes[i]).1,
      Recorded w st (st.nodes[i]).1 x ∧
        ∀ n', (move w (st.nodes[i]).1 x).next = some n' → st.seen.contains n'.key = true) →
    (∀ i (h : i < st.nodes.size), i < pl → ∀ x ∈ inputsOf sc (st.nodes[i]).1, ∀ n',
      (move w (st.nodes[i]).1 x).next = some n' →
        ∃ i', ∃ h' : i' < st.nodes.size, i' < lo ∧ (st.nodes[i']).1.key = n'.key) →
    (∀ j, j + 1 < k → ∀ m, Reach w sc j m → ∃ i, ∃ h : i < st.nodes.size, i < pl ∧ Sim P m (st.nodes[i]).1) →
    (∀ j < k, ∀ m, Reach w sc j m → ∃ i, ∃ h : i < st.nodes.size, i < lo ∧ Sim P m (st.nodes[i]).1) →
    (∀ j ≤ k, ∀ m, Reach w sc j m → ∃ i, ∃ h : i < st.nodes.size, Sim P m (st.nodes[i]).1) →
    Covers P w sc (levels w sc depth cap k st lo hi sizes).st (levels w sc depth cap k st lo hi sizes).covered
      (levels w sc depth cap k st lo hi sizes).stopped := by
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
        obtain ⟨g1, hext, gd⟩ := level_spec (cap := cap) (k := k) hg lo hi (by omega)
        obtain ⟨st1, hst1⟩ : ∃ st1, level w sc cap k st lo hi = st1 := ⟨_, rfl⟩
        rw [hst1] at g1 hext gd
        rw [hst1]
        have hnode : ∀ i (h : i < st.nodes.size), st1.nodes[i]'(Nat.lt_of_lt_of_le h hext.size) = st.nodes[i] :=
          hext.nodes
        have hdone : ∀ i (h : i < st.nodes.size), i < hi → ∀ x ∈ inputsOf sc (st.nodes[i]).1,
            Recorded w st1 (st.nodes[i]).1 x ∧ (∀ n', (move w (st.nodes[i]).1 x).next = some n' →
              st1.full = true ∨ st1.seen.contains n'.key = true) := by
          intro i hi' hih x hx
          by_cases hil : i < lo
          · obtain ⟨r1, r2⟩ := hC i hi' hil x hx
            exact ⟨r1.mono hext, fun n' hn => .inr (hext.seen _ (r2 n' hn))⟩
          · exact gd i hi' (by omega) hih x hx
        have hkeys : ∀ i (h : i < st.nodes.size), i < lo → ∀ x ∈ inputsOf sc (st.nodes[i]).1, ∀ n',
            (move w (st.nodes[i]).1 x).next = some n' →
              ∃ i', ∃ h' : i' < st.nodes.size, i' < hi ∧ (st.nodes[i']).1.key = n'.key := by
          intro i hi' hil x hx n' hn
          obtain ⟨i', hi'', hk'⟩ := hg.seen _ ((hC i hi' hil x hx).2 n' hn)
          exact ⟨i', hi'', by omega, hk'⟩
        have hcl1 : ∀ i (h : i < st.nodes.size), i < hi →
            Closed w sc st1 (st1.nodes[i]'(Nat.lt_of_lt_of_le h hext.size)).1 := by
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
              Recorded w st1 (st1.nodes[i]).1 x ∧
                ∀ n', (move w (st1.nodes[i]).1 x).next = some n' → st1.seen.contains n'.key = true := by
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
theorem good_init (h0 : w.state (State.init v) = true) : Good w sc (BfsState.init v) := by
  refine ⟨fun key h => ⟨0, by simp [BfsState.init], ?_⟩, fun i h => ⟨0, ?_⟩⟩
  · simp only [BfsState.init, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · simpa [BfsState.init] using h
    · simp at h
  · have : i = 0 := by simp [BfsState.init] at h; omega
    subst this
    simpa [BfsState.init] using Reach.init h0

/-- Every node a search reaches comes from the initial state, so that state is within the written bounds. -/
theorem Reach.initWithin {k : Nat} {n : Node v} : Reach w sc k n → w.state (State.init v) = true
  | .init h0 => h0
  | .step h _ _ => h.initWithin

theorem levels_spec_init {P : List AnySite} (chk : Ir.Checked P v) (hv : v.Equivariant)
    (depth cap : Nat) (h0 : w.state (State.init v) = true) :
    Covers P w sc (levels w sc depth cap 0 (BfsState.init v) 0 (BfsState.init v).nodes.size
        #[(BfsState.init v).nodes.size]).st
      (levels w sc depth cap 0 (BfsState.init v) 0 (BfsState.init v).nodes.size
        #[(BfsState.init v).nodes.size]).covered
      (levels w sc depth cap 0 (BfsState.init v) 0 (BfsState.init v).nodes.size
        #[(BfsState.init v).nodes.size]).stopped :=
  levels_spec (P := P) chk hv (depth := depth) (cap := cap) depth 0 (BfsState.init v) 0 0
    (BfsState.init v).nodes.size #[(BfsState.init v).nodes.size]
    (by omega) (good_init h0) rfl (Nat.le_refl _) (by omega) (fun i _ h => absurd h (Nat.not_lt_zero _))
    (fun i _ h => absurd h (Nat.not_lt_zero _)) (fun j h => absurd h (by omega))
    (fun j h => absurd h (Nat.not_lt_zero _)) (fun j hj m hm => by
      obtain rfl : j = 0 := by omega
      cases hm with
      | init h0 => exact ⟨0, by simp [BfsState.init], by simpa [BfsState.init, h0] using .refl _⟩)

theorem bfs_covers {P : List AnySite} (chk : Ir.Checked P v) (hv : v.Equivariant) (sc : Tries) (depth cap : Nat)
    (h0 : w.state (State.init v) = true) :
    ∃ st, st = (levels w sc depth cap 0 (BfsState.init v) 0 (BfsState.init v).nodes.size
        #[(BfsState.init v).nodes.size]).st ∧
      Covers P w sc st (bfs v w sc depth cap).coverage.depth (bfs v w sc depth cap).coverage.stopped ∧
      (bfs v w sc depth cap).classes = st.classes.toList ∧
      (bfs v w sc depth cap).faults = st.faults.toList ∧
      (bfs v w sc depth cap).responses = st.responses.toList.mergeSort (fun a b => a.1 ≤ b.1) ∧
      (bfs v w sc depth cap).pairs = kindPairs st := by
  have hl := levels_spec_init (P := P) (w := w) chk hv (sc := sc) depth cap h0
  unfold bfs
  dsimp only
  revert hl
  generalize levels w sc depth cap 0 (BfsState.init v) 0 (BfsState.init v).nodes.size
    #[(BfsState.init v).nodes.size] = r
  obtain ⟨st, sizes, covered, stopped⟩ := r
  exact fun hl => ⟨st, rfl, hl, rfl, rfl, rfl, rfl⟩

theorem explore_covers {P : List AnySite} (chk : Ir.Checked P v) (hv : v.Equivariant)
    (sc : Tries) (depth cap : Nat) {j : Nat} {m : Node v} (hm : Reach w sc j m)
    (hcov : j < (bfs v w sc depth cap).coverage.depth ∨ (bfs v w sc depth cap).coverage.stopped = .exhausted)
    {x : Input v} (hx : x ∈ inputsOf sc m) :
    (∀ c ∈ classes v x (move w m x).result, ∃ h, (c, h) ∈ (bfs v w sc depth cap).classes) ∧
      (∀ f, (move w m x).result.outcome = .halted (.fault f) → ∃ h, (f, h) ∈ (bfs v w sc depth cap).faults) ∧
      (∀ r ∈ (move w m x).broken, ∃ h, (r, h) ∈ (bfs v w sc depth cap).responses) := by
  have ho : Ordered v := ⟨hv, fun m hm => (chk.keys m hm).2⟩
  obtain ⟨st, -, ⟨hg, hc2, -⟩, hcl, hf, hrs, -⟩ := bfs_covers (P := P) chk hv sc depth cap hm.initWithin
  rw [hcl, hf, hrs]
  obtain ⟨e, -, hs, hrec⟩ := hc2 j m hm hcov
  obtain ⟨x', hx', e1, e2, e3, -⟩ := sim_move chk ho hs hx
  have hr := hrec x' hx'
  refine ⟨fun c hc => ?_, fun f hf => ?_, fun r hr' => ?_⟩
  · exact Hits.has_iff.1 (hr.classes c (e1 ▸ hc))
  · exact Hits.has_iff.1 (hr.faults f ((e2 f).1 hf))
  · obtain ⟨h, hh⟩ := Hits.has_iff.1 (hr.responses r (e3 ▸ hr'))
    exact ⟨h, (List.mergeSort_perm _ _).symm.subset hh⟩

theorem explore_sound {P : List AnySite} (chk : Ir.Checked P v) (hv : v.Equivariant)
    (sc : Tries) (depth cap : Nat) {j : Nat} {m : Node v} (hm : Reach w sc j m)
    (hcov : j < (bfs v w sc depth cap).coverage.depth ∨ (bfs v w sc depth cap).coverage.stopped = .exhausted)
    {x : Input v} (hx : x ∈ inputsOf sc m) :
    (∀ c ∈ classes v x (move w m x).result, ∃ h, (c, h) ∈ (bfs v w sc depth cap).classes) ∧
      (∀ f, (move w m x).result.outcome = .halted (.fault f) →
        ∃ h, (f, h) ∈ (bfs v w sc depth cap).faults) :=
  have h := explore_covers chk hv sc depth cap hm hcov hx
  ⟨h.1, h.2.1⟩

section Watch
variable (resp : ResponseV v.records v.event)

def watchBreaks : List (v.event.den0 × Int) → List (Moment v.event) → Bool
  | _, [] => false
  | trs, m :: ms => (watchStep resp m trs).1 || watchBreaks (watchStep resp m trs).2 ms

theorem watchBreaks_mono : (ms : List (Moment v.event)) → (trs trs' : List (v.event.den0 × Int)) →
    (∀ p ∈ trs, p ∈ trs') → watchBreaks resp trs ms = true → watchBreaks resp trs' ms = true
  | [], _, _, _, h => h
  | m :: ms, trs, trs', hsub, h => by
    unfold watchBreaks at h ⊢
    simp only [Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · left
      simp only [watchStep, List.any_eq_true] at h ⊢
      obtain ⟨p, hp, hl⟩ := h
      exact ⟨p, hsub p hp, hl⟩
    · right
      refine watchBreaks_mono ms _ _ (fun p hp => ?_) h
      simp only [watchStep, List.mem_append, List.mem_filter] at hp ⊢
      exact hp.imp_left fun hp => ⟨hsub p hp.1, hp.2⟩

def LateFrom (trs : List (v.event.den0 × Int)) (ms : List (Moment v.event)) : Prop :=
  ∃ p ∈ trs, ∃ j, ∃ hj : j < ms.length, ms[j].time > p.2 + (resp.withinNat : Int) ∧
    ∀ l (hl : l < j), resp.answers p.1 ms[l] = false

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

/-- A run explore tries from `n`, ending at `n'`: each input is one the scope generates at the node the run has reached,
and no step faults or leaves the written bounds. -/
inductive Tried (w : Written) (sc : Tries) : Node v → List (Input v) → Node v → Prop
  | nil (n : Node v) : Tried w sc n [] n
  | cons {n m n' : Node v} {x : Input v} {xs : List (Input v)} : x ∈ inputsOf sc n → (move w n x).next = some m →
    Tried w sc m xs n' → Tried w sc n (x :: xs) n'

theorem Tried.reach {n n' : Node v} {xs : List (Input v)} (h : Tried w sc n xs n') :
    {k : Nat} → Reach w sc k n → Reach w sc (k + xs.length) n' := by
  induction h with
  | nil => exact fun hk => hk
  | cons hx hm _ ih =>
    intro k hk
    have := ih (.step hk hx hm)
    simp only [List.length_cons]
    rwa [Nat.add_comm _ 1, ← Nat.add_assoc]

theorem Tried.state {n n' : Node v} {xs : List (Input v)} (h : Tried w sc n xs n') : n'.state = (run v n.state xs).1 := by
  induction h with
  | nil => rfl
  | cons _ hm _ ih => rw [ih, move_next_state hm]; simp [run]

theorem tried_breaks {P : List AnySite} (chk : Ir.Checked P v) (hv : v.Equivariant)
    (sc : Tries) (depth cap : Nat) {resp : ResponseV v.records v.event} {r : Nat}
    (hr : v.responses[r]? = some resp) : {n n' : Node v} → {xs : List (Input v)} → Tried w sc n xs n' → {k : Nat} →
    Reach w sc k n → (k + xs.length ≤ (bfs v w sc depth cap).coverage.depth ∨
      (bfs v w sc depth cap).coverage.stopped = .exhausted) →
    n.watch.length = v.responses.length → {trs : List (v.event.den0 × Int)} → n.watch[r]? = some trs →
    watchBreaks resp trs ((run v n.state xs).2.map Result.moment) = true →
    ∃ h, (r, h) ∈ (bfs v w sc depth cap).responses
  | _, _, [], .nil _, _, _, _, _, _, _, hb => by simp [run, watchBreaks] at hb
  | n, _, x :: xs, .cons hx hn hp, k, hk, hcov, hlen, trs, htrs, hb => by
    have hsteps : ((v.responses.zip n.watch).map fun (resp, trs) =>
        watchStep resp (step v n.state x).moment trs)[r]? = some (watchStep resp (step v n.state x).moment trs) := by
      simp only [List.getElem?_map]
      rw [(List.getElem?_zip_eq_some (z := (resp, trs))).2 ⟨hr, htrs⟩]
      rfl
    simp only [run, List.map_cons, watchBreaks, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · have hbr : r ∈ (move w n x).broken := by
        show r ∈ (watchNext n (step v n.state x)).1
        simp only [watchNext, List.mem_map, List.mem_filter]
        refine ⟨((watchStep resp (step v n.state x).moment trs), r), ?_, rfl⟩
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
      · rename_i ho
        cases hn'
        obtain ⟨hs, hev⟩ := step_refused ho
        rw [hs] at hb
        refine tried_breaks chk hv sc depth cap hr hp (.step hk hx hn)
          (hcov.imp_left fun h => by simp only [List.length_cons] at h; omega) hlen htrs
          (watchBreaks_mono resp _ _ _ (fun p hp => ?_) hb)
        simp only [watchStep, hev, Result.moment, List.filter_nil, List.map_nil, List.append_nil,
          List.mem_filter] at hp
        exact hp.1
      · split at hn'
        rotate_left
        · cases hn'
        cases hn'
        refine tried_breaks chk hv sc depth cap hr hp (.step hk hx hn)
          (hcov.imp_left fun h => by simp only [List.length_cons] at h; omega)
          (by simp [watchNext, hlen]) ?_ hb
        simp only [watchNext, List.getElem?_map, hsteps]
        rfl

theorem explore_response_sound {P : List AnySite} (chk : Ir.Checked P v)
    (hv : v.Equivariant) (sc : Tries) (depth cap : Nat) (h0 : w.state (State.init v) = true) {xs : List (Input v)}
    {n : Node v} (hp : Tried w sc (Node.init v) xs n) (hcov : xs.length ≤ (bfs v w sc depth cap).coverage.depth ∨ (bfs v w sc depth cap).coverage.stopped = .exhausted)
    {r : Nat} {resp : ResponseV v.records v.event}
    (hr : v.responses[r]? = some resp) (hviol : resp.Violated ((run v (State.init v) xs).2.map Result.moment)) :
    ∃ h, (r, h) ∈ (bfs v w sc depth cap).responses :=
  tried_breaks chk hv sc depth cap hr hp (.init h0) (by simpa using hcov) (by simp [Node.init])
    (by simp [Node.init, List.getElem?_map, hr]) (watchBreaks_of resp _ [] (.inl hviol))

end Sim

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

theorem kindPairs_step (a b : InputKind) (i : Nat) (x : List (Input v) × Input v)
    (acc : Std.HashMap (InputKind × InputKind) (Nat × List (Input v) × Input v))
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

theorem kindPairs_contains (st : BfsState v) {j : Nat} (hj : j < st.nodes.size) {a b : InputKind} {i : Nat}
    {x : List (Input v) × Input v} (hin : (a, i, x) ∈ kindsAt st.pairIn (st.nodes[j]).1.key)
    (hout : b ∈ kindsAt st.pairOut (st.nodes[j]).1.key) : (kindPairs st).contains (a, b) = true := by
  unfold kindPairs
  have inner : ∀ (a' : InputKind) (i' : Nat) (x' : List (Input v) × Input v) (bs : List InputKind)
      (acc : Std.HashMap (InputKind × InputKind) (Nat × List (Input v) × Input v)) k, acc.contains k = true →
      (bs.foldl (fun acc b => match acc.get? (a', b) with
        | some (i'', _) => if i'' ≤ i' then acc else acc.insert (a', b) (i', x')
        | none => acc.insert (a', b) (i', x')) acc).contains k = true :=
    fun a' i' x' bs => foldl_contains _ (fun acc b k h => (kindPairs_step a' b i' x' acc k).1 h) bs
  have middle : ∀ (bs : List InputKind) (es : List (InputKind × Nat × List (Input v) × Input v))
      (acc : Std.HashMap (InputKind × InputKind) (Nat × List (Input v) × Input v)) k, acc.contains k = true →
      (es.foldl (fun acc (e : InputKind × Nat × List (Input v) × Input v) => bs.foldl (fun acc b => match acc.get? (e.1, b) with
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

theorem explore_pairs_sound {P : List AnySite} (chk : Ir.Checked P v)
    (hv : v.Equivariant) (sc : Tries) (depth cap : Nat) {j : Nat} {m : Node v} (hm : Reach w sc j m)
    (hcov : j + 1 < (bfs v w sc depth cap).coverage.depth ∨ (bfs v w sc depth cap).coverage.stopped = .exhausted)
    {x : Input v} (hx : x ∈ inputsOf sc m) {a : InputKind} (ha : inputKind v m.state x = some a)
    (hacc : (move w m x).result.outcome = .accepted) {m' : Node v} (hn : (move w m x).next = some m')
    (hch : ¬ Sim P m m') {y : Input v} (hy : y ∈ inputsOf sc m') {b : InputKind}
    (hb : inputKind v m'.state y = some b) (htk : (move w m' y).result.outcome.taken = true) :
    (bfs v w sc depth cap).pairs.contains (a, b) = true := by
  have ho : Ordered v := ⟨hv, fun m hm => (chk.keys m hm).2⟩
  obtain ⟨st, -, ⟨hg, -, hc3⟩, -, -, -, hp⟩ := bfs_covers (P := P) chk hv sc depth cap hm.initWithin
  rw [hp]
  obtain ⟨i, hi, hs, hcl, htg⟩ := hc3 j m hm hcov
  obtain ⟨x', hx', -, -, -, hrel, hacc', hk, -⟩ := sim_move chk ho hs hx
  rw [hn] at hrel
  revert hrel
  generalize hnext : (move w (st.nodes[i]).1 x').next = o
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
    obtain ⟨y', hy', -, -, -, -, -, hk2, ht2⟩ := sim_move chk ho hs' hy
    have hout := (hcl' y' hy').pairOut b (hk2.symm.trans hb) (ht2.symm.trans htk)
    rw [← hkey] at he
    exact kindPairs_contains st hi' he hout

end PairsFound

/-- Every fault the search recorded is a step's: some state and input fault by it. -/
def FaultsOfSteps (st : BfsState v) : Prop :=
  ∀ p ∈ st.faults.toList, ∃ (s : State v) (x : Input v), (step v s x).outcome = .halted (.fault p.1)

theorem visit_faultsOfSteps {cap k i : Nat} {ps : List (Input v)} {n : Node v} {nk : ErlangTerm} {st : BfsState v}
    (h : FaultsOfSteps st) (x : Input v) : FaultsOfSteps (visit w cap k i ps n nk st x) := by
  intro p hp
  simp only [visit] at hp
  split at hp
  · rename_i f hf
    unfold addHit at hp
    split at hp
    · exact h p hp
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact h _ hp
      · exact ⟨n.state, x, hf⟩
  · exact h p hp

theorem level_faultsOfSteps {cap k : Nat} (lo hi : Nat) {st : BfsState v} (h : FaultsOfSteps st) :
    FaultsOfSteps (level w sc cap k st lo hi) := by
  unfold level
  refine foldl_inv FaultsOfSteps (fun _ => True) _ (fun st i hst _ => ?_) _ st (fun _ _ => trivial) h
  split
  · exact foldl_inv FaultsOfSteps (fun _ => True) _ (fun st x hst _ => visit_faultsOfSteps hst x) _ st
      (fun _ _ => trivial) hst
  · exact hst

theorem levels_faultsOfSteps {depth cap : Nat} : (fuel k : Nat) → depth - k ≤ fuel → (st : BfsState v) →
    (lo hi : Nat) → (sizes : Array Nat) → FaultsOfSteps st → FaultsOfSteps (levels w sc depth cap k st lo hi sizes).st
  | 0, k, hf, st, lo, hi, sizes, h => by
    unfold levels
    have hk : ¬ k < depth := by omega
    simp only [hk, ↓reduceIte]
    exact h
  | fuel + 1, k, hf, st, lo, hi, sizes, h => by
    unfold levels
    split
    · split
      · exact h
      · have h' := level_faultsOfSteps (w := w) (sc := sc) (cap := cap) (k := k) lo hi h
        simp only
        split
        · exact h'
        · exact levels_faultsOfSteps fuel (k + 1) (by omega) _ _ _ _ h'
    · exact h

/-- Every fault explore met is a step's. -/
theorem bfs_faults (depth cap : Nat) :
    ∀ p ∈ (bfs v w sc depth cap).faults, ∃ (s : State v) (x : Input v), (step v s x).outcome = .halted (.fault p.1) :=
  levels_faultsOfSteps _ 0 (Nat.le_refl _) _ _ _ _ (fun _ hp => by simp [BfsState.init] at hp)

end Tazuna.Explore
