import Tazuna.Explore.LinkKey
import Tazuna.Explore.KeysShown

namespace Tazuna.Explore

open Tazuna.Ir Tazuna.Ir.Step Tazuna.Trace

variable {v : ServiceV} {w : Written} {sc : Tries}

section Runs

/-- The ids a run's trace has written after `seen`: the ones `knownRun` lets a later input name. -/
def seenAfter [Runnable v] : List IdV → State v → List (Input v) → List IdV
  | seen, _, [] => seen
  | seen, s, x :: xs => seenAfter (seen ++ (step v s x).writtenIds x) (step v s x).state xs

theorem seenAfter_snoc [Runnable v] (x : Input v) : (seen : List IdV) → (s : State v) → (xs : List (Input v)) →
    seenAfter seen s (xs ++ [x]) = seenAfter seen s xs ++ (step v (run v s xs).1 x).writtenIds x
  | _, _, [] => rfl
  | _, _, _ :: ys => seenAfter_snoc x _ _ ys

theorem knownRun_snoc [Runnable v] {x : Input v} : (seen : List IdV) → (s : State v) → (xs : List (Input v)) →
    knownRun seen s xs = true → (∀ i ∈ x.ids, i.Known (seenAfter seen s xs)) → knownRun seen s (xs ++ [x]) = true
  | seen, s, [], _, hx => by
    simp only [List.nil_append, knownRun, Bool.and_true, List.all_eq_true]
    intro i hi
    have := hx i hi
    cases i with
    | named _ => rfl
    | fresh a b => simpa [IdV.Known, seenAfter] using this
  | _, _, _ :: ys, h, hx => by
    simp only [List.cons_append, knownRun, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, knownRun_snoc _ _ ys h.2 hx⟩

theorem run_results_snoc [Runnable v] (x : Input v) : (s : State v) → (xs : List (Input v)) →
    (run v s (xs ++ [x])).2 = (run v s xs).2 ++ [step v (run v s xs).1 x]
  | _, [] => rfl
  | s, y :: ys => by simp [run, run_results_snoc x _ ys]

/-- A step that shows a class takes place: a step that does not shows no event, sends nothing and gets no response. -/
theorem classes_taken [Runnable v] {s : State v} {x : Input v} {c : BehaviorTarget} (h : c ∈ classes v x (step v s x)) :
    (step v s x).outcome.taken = true := by
  cases ht : (step v s x).outcome.taken
  · obtain ⟨-, hev, hout⟩ := step_untaken ht
    have ha : responseClasses v x (step v s x).outcome = [] := by
      revert ht
      cases (step v s x).outcome with
      | accepted => nofun
      | halted hh => cases hh <;> intro ht <;> first | (cases x <;> rfl) | cases ht
    simp [classes, hev, hout, ha] at h
  · rfl

end Runs

section Ids

theorem mem_seqs {α : Type} {xs : List α} : (n : Nat) → {ys : List α} → ys ∈ seqs xs n → ∀ z ∈ ys, z ∈ xs
  | 0, _, h, z, hz => by simp [seqs] at h; subst h; cases hz
  | n + 1, ys, h, z, hz => by
    simp only [seqs, List.mem_cons, List.mem_flatMap, List.mem_map] at h
    rcases h with rfl | ⟨a, ha, zs, hzs, rfl⟩
    · cases hz
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact ha
      · exact mem_seqs n hzs z hz

theorem mem_picks {α : Type} (strict : Bool) : (xs : List α) → (n : Nat) → {ys : List α} → ys ∈ picks strict xs n →
    ∀ z ∈ ys, z ∈ xs
  | _, 0, _, h, z, hz => by simp [picks] at h; subst h; cases hz
  | [], _ + 1, _, h, z, hz => by simp [picks] at h; subst h; cases hz
  | x :: xs, n + 1, ys, h, z, hz => by
    simp only [picks, List.mem_append, List.mem_map] at h
    rcases h with ⟨zs, hzs, rfl⟩ | h
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact List.mem_cons_self
      · cases strict
        · exact mem_picks false (x :: xs) n hzs z hz
        · exact List.mem_cons_of_mem _ (mem_picks true xs n hzs z hz)
    · exact List.mem_cons_of_mem _ (mem_picks strict xs (n + 1) h z hz)
termination_by xs n => (n, xs.length)

theorem mem_pairsOf {κ ν : Type} {vs : List ν} : (ks : List κ) → {es : List (κ × ν)} → es ∈ pairsOf vs ks →
    ∀ e ∈ es, e.1 ∈ ks ∧ e.2 ∈ vs
  | [], _, h, e, he => by simp [pairsOf] at h; subst h; cases he
  | k :: ks, es, h, e, he => by
    simp only [pairsOf, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, hx, es', hes', rfl⟩ := h
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨List.mem_cons_self, hx⟩
    · exact (mem_pairsOf ks hes' e he).imp_left (List.mem_cons_of_mem _)

mutual
theorem cands_ids (d : Domain) (p : Place) : (t : Ty) → ∀ y ∈ cands d p t, ∀ i ∈ leavesIn idLeaf t y, i ∈ d.ids
  | .int, _, _, _, hi | .span, _, _, _, hi | .str, _, _, _, hi | .bool, _, _, _, hi | .point _, _, _, _, hi
  | .fn .., _, _, _, hi | .param _, _, _, _, hi => by simp [leavesIn, idLeaf] at hi
  | .dsl .., y, hy, _, _ => by simp [cands] at hy
  | .id, y, hy, i, hi => by
    have : i = y := List.mem_singleton.1 (by simpa [leavesIn, idLeaf] using hi)
    subst this
    exact hy
  | .list t, y, hy, i, hi => by
    simp only [leavesIn] at hi
    obtain ⟨z, hz, hi⟩ := List.mem_flatMap.1 hi
    exact cands_ids d p t z (mem_seqs _ hy z hz) i hi
  | .bag t, y, hy, i, hi => by
    simp only [leavesIn] at hi
    obtain ⟨z, hz, hi⟩ := List.mem_flatMap.1 hi
    exact cands_ids d p t z (mem_picks false _ _ hy z hz) i hi
  | .table k u, y, hy, i, hi => by
    simp only [cands, List.mem_flatMap, List.mem_filterMap] at hy
    obtain ⟨ks, hks, es, hes, he⟩ := hy
    split at he
    · cases he
      simp only [leavesIn, List.mem_flatMap, List.mem_append] at hi
      obtain ⟨e, hee, hi⟩ := hi
      obtain ⟨hk, hu⟩ := mem_pairsOf ks hes e hee
      rcases hi with hi | hi
      · exact cands_ids d p k e.1 (mem_picks true _ _ hks e.1 hk) i hi
      · exact cands_ids d p u e.2 hu i hi
    · cases he
  | .tuple ts, y, hy, i, hi => candss_ids d p none 0 ts y hy i hi
  | .adt j _ vs, y, hy, i, hi => candAlts_ids d p j vs y hy i hi
theorem candss_ids (d : Domain) (p : Place) (decl : Option Nat) : (k : Nat) → (ts : List Ty) →
    ∀ y ∈ candss d p decl k ts, ∀ i ∈ leavessIn idLeaf ts y, i ∈ d.ids
  | _, [], (), _, _, hi => by simp [leavessIn] at hi
  | k, t :: ts, y, hy, i, hi => by
    simp only [candss] at hy
    obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨zs, hzs, rfl⟩ := List.mem_map.1 hy
    simp only [leavessIn, List.mem_append] at hi
    rcases hi with hi | hi
    · exact cands_ids d _ t z hz i hi
    · exact candss_ids d p decl (k + 1) ts zs hzs i hi
theorem candAlts_ids (d : Domain) (p : Place) (j : Nat) : (vs : List (Alt Ty)) →
    ∀ y ∈ candAlts d p j vs, ∀ i ∈ leavesAltsIn idLeaf vs y, i ∈ d.ids
  | [], _, hy, _, _ => by simp [candAlts] at hy
  | ⟨_, fs⟩ :: vs, y, hy, i, hi => by
    simp only [candAlts] at hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact candFields_ids d p (some j) 0 fs z hz i hi
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact candAlts_ids d p j vs z hz i hi
theorem candFields_ids (d : Domain) (p : Place) (decl : Option Nat) : (k : Nat) → (ts : List (Field Ty)) →
    ∀ y ∈ candFields d p decl k ts, ∀ i ∈ leaveFieldsIn idLeaf ts y, i ∈ d.ids
  | _, [], (), _, _, hi => by simp [leaveFieldsIn] at hi
  | k, ⟨_, t⟩ :: ts, y, hy, i, hi => by
    simp only [candFields] at hy
    obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨zs, hzs, rfl⟩ := List.mem_map.1 hy
    simp only [leaveFieldsIn, List.mem_append] at hi
    rcases hi with hi | hi
    · exact cands_ids d _ t z hz i hi
    · exact candFields_ids d p decl (k + 1) ts zs hzs i hi
end

/-- An id a node offers is named, or fresh and shown. -/
theorem nodeIds_shown {n : Node v} {count : Nat} {i : IdV} (h : i ∈ n.ids sc count) :
    i ∈ n.shown ∨ IdV.isNamed i = true := by
  simp only [Node.ids, sortIds, List.mem_append, List.mem_eraseDups, List.mem_mergeSort, List.mem_filter,
    List.mem_map] at h
  rcases h with h | ⟨-, h⟩ | ⟨s, -, rfl⟩
  · exact .inl h
  · exact .inr h
  · exact .inr rfl

theorem domainIds_shown {n : Node v} {ts : List Int} {kind : DeclKind} {owner : Option String} {name : String}
    {p : Place} {t : Ty} {y : t.den0} (hy : y ∈ cands (domainOf sc n ts kind owner name) p t) :
    ∀ i ∈ Ir.idsOf t y, i ∈ n.shown ∨ IdV.isNamed i = true :=
  fun i hi => nodeIds_shown (cands_ids _ p t y hy i ((idsOf_perm t y).mem_iff.1 hi))

/-- Every id an input explore tries names is named, or fresh and shown at the node: the scope's values give only the
node's ids, and a timer line a key of the node's machines, whose ids are named or shown where the node's are. -/
theorem inputs_shown {n : Node v} (hn : StateIds (fun i => IdV.isNamed i = true ∨ i ∈ n.shown) n.state) {x : Input v}
    (hx : x ∈ inputsOf sc n) : ∀ i ∈ x.ids, i ∈ n.shown ∨ IdV.isNamed i = true := by
  intro i hi
  simp only [inputsOf, List.mem_append, List.mem_flatMap, List.mem_map] at hx
  rcases hx with ((((⟨j, -, c, hc, inp, hinp, rfl⟩ | ⟨j, -, c, hc, inp, hinp, rfl⟩) | ⟨p, -, y, hy, rfl⟩) |
    ⟨j, -, y, hy, rfl⟩) | ⟨t, -, rfl⟩) | hcl
  · simp only [Input.ids, List.mem_append] at hi
    exact hi.elim (domainIds_shown hc i) (domainIds_shown hinp i)
  · simp only [Input.ids, List.mem_append] at hi
    exact hi.elim (domainIds_shown hc i) (domainIds_shown hinp i)
  · exact domainIds_shown hy i hi
  · exact domainIds_shown hy i hi
  · cases hi
  · simp only [timerLines, List.mem_flatMap, List.mem_map, List.mem_filter] at hcl
    obtain ⟨j, -, inst, ⟨hinst, -⟩, rfl⟩ := hcl
    exact (hn.keys.get j inst hinst i ((idsOf_perm _ _).mem_iff.1 hi)).symm

end Ids

section Walks

/-- A trigger a node watches for a deadline, and the moments of the run that reached it: the run opened the trigger at
one of its steps and never met it since, and the node's clock is no more than `within` past that step. -/
structure Opened (deadline : DeadlineV Nat v.data v.event) (now : Int) (p : v.event.den0 × Int)
    (ms : List (Moment v.event)) : Prop where
  due : ¬ now > p.2 + (deadline.within : Int)
  opened : ∃ i, ∃ hi : i < ms.length, p.1 ∈ ms[i].events ∧ deadline.opens p.1 = true ∧ ms[i].time = p.2 ∧
    ∀ l (hl : l < ms.length), i ≤ l → deadline.meets p.1 ms[l] = false

/-- Every trigger a node watches was opened by the run whose moments are `ms`. -/
def Watching (n : Node v) (ms : List (Moment v.event)) : Prop :=
  n.watch.length = v.deadlines.length ∧ ∀ (j : Nat) deadline trs, v.deadlines[j]? = some deadline → n.watch[j]? = some trs →
    ∀ p ∈ trs, Opened deadline n.state.now p ms

/-- What explore's search knows of the run `ys` that reached a node `n` it keeps: `n` is the run's node, every step
takes place, every input names only ids an earlier line of the run's trace wrote, `n` offers fresh ids only of those,
every trigger `n` watches was opened by the run, and `n`'s data and machine keys hold only named ids and ids `n`
shows, so a timer line names only those. -/
structure Walk [Runnable v] (w : Written) (sc : Tries) (ys : List (Input v)) (n : Node v) : Prop where
  tried : Tried w sc (Node.init v) ys n
  taken : TakenRun (State.init v) ys
  known : knownRun [] (State.init v) ys = true
  shown : ∀ i ∈ n.shown, i ∈ seenAfter [] (State.init v) ys
  watch : Watching n ((run v (State.init v) ys).2.map Stepped.moment)
  ids : StateIds (fun i => IdV.isNamed i = true ∨ i ∈ n.shown) n.state

theorem Walk.init [Runnable v] (hf : IdFacts v) : Walk w sc [] (Node.init v) :=
  ⟨.nil _, trivial, rfl, fun _ h => (nomatch h), ⟨by simp [Node.init],
    fun j deadline trs _ htrs p hp => by simp [Node.init] at htrs; obtain ⟨-, rfl⟩ := htrs; cases hp⟩,
    stateIds_init hf fun _ => .inl rfl⟩

theorem Walk.state [Runnable v] {ys : List (Input v)} {n : Node v} (h : Walk w sc ys n) : n.state = (run v (State.init v) ys).1 :=
  h.tried.state

theorem Tried.snoc [Runnable v] {n m m' : Node v} {x : Input v} : {ys : List (Input v)} → Tried w sc n ys m → x ∈ inputsOf sc m →
    (move w m x).next = some m' → Tried w sc n (ys ++ [x]) m'
  | [], .nil _, hx, hm => .cons hx hm (.nil _)
  | _ :: _, .cons hy hn ht, hx, hm => .cons hy hn (Tried.snoc ht hx hm)

theorem Tried.foldlM [Runnable v] {n m : Node v} {ys : List (Input v)} (h : Tried w sc n ys m) :
    ys.foldlM (fun n z => (move w n z).next) n = some m := by
  induction h with
  | nil => rfl
  | cons _ hn _ ih => simp [List.foldlM_cons, hn, ih]

/-- A node explore moves to by a step that takes place: the step's state, the ids its lines show, its watch. -/
theorem move_next_taken [Runnable v] {n n' : Node v} {x : Input v} (hn : (move w n x).next = some n')
    (ht : (step v n.state x).outcome.taken = true) :
    n' = ⟨(step v n.state x).state, shownNext n x (step v n.state x), (watchNext n (step v n.state x)).2⟩ := by
  unfold move moveOf at hn
  simp only at hn
  split at hn
  · cases hn
  · rename_i ho; rw [ho] at ht; cases ht
  · split at hn
    · cases hn; rfl
    · cases hn

/-- A step to a node explore did not hold before takes place: a notEnabled step stays at its node. -/
theorem move_next_taken_or [Runnable v] {n n' : Node v} {x : Input v} (hn : (move w n x).next = some n') :
    (step v n.state x).outcome.taken = true ∨ n' = n := by
  unfold move moveOf at hn
  simp only at hn
  split at hn
  · cases hn
  · cases hn; exact .inr rfl
  · rename_i h1 h2
    left
    revert h1 h2
    generalize (step v n.state x).outcome = o
    intro h1 h2
    rcases o with _ | (_ | _ | _ | _ | _) <;> first | rfl | exact absurd rfl (h1 _) | exact absurd rfl (h2 _)

theorem Walk.known_snoc [Runnable v] {ys : List (Input v)} {n : Node v} {x : Input v} (h : Walk w sc ys n)
    (hx : x ∈ inputsOf sc n) : knownRun [] (State.init v) (ys ++ [x]) = true :=
  knownRun_snoc [] _ ys h.known fun i hi => by
    rcases inputs_shown h.ids hx i hi with hs | hn
    · have := h.shown i hs
      cases i <;> simp [IdV.Known, this]
    · cases i <;> simp_all [IdV.Known, IdV.isNamed]

theorem Walk.taken_snoc [Runnable v] {ys : List (Input v)} {n : Node v} {x : Input v} (h : Walk w sc ys n)
    (ht : (step v n.state x).outcome.taken = true) : TakenRun (State.init v) (ys ++ [x]) :=
  TakenRun.append v _ ys [x] h.taken ⟨by rw [← h.state]; exact ht, trivial⟩

theorem getElem_append_last {α : Type} (l : List α) (a : α) {i : Nat} (h : i < (l ++ [a]).length) (hi : i = l.length) :
    (l ++ [a])[i] = a := by
  subst hi; simp

theorem watch_next_get {n : Node v} {r : Stepped v} {j : Nat} {deadline : DeadlineV Nat v.data v.event}
    {trs' : List (v.event.den0 × Int)} (hr : v.deadlines[j]? = some deadline) (htrs' : (watchNext n r).2[j]? = some trs') :
    ∃ trs, n.watch[j]? = some trs ∧ trs' = (watchStep deadline r.moment trs).2 := by
  simp only [watchNext, List.getElem?_map] at htrs'
  cases hz : (v.deadlines.zip n.watch)[j]? with
  | none => simp [hz] at htrs'
  | some q =>
    obtain ⟨hq1, hq2⟩ := List.getElem?_zip_eq_some.1 hz
    rw [hr] at hq1
    simp only [hz, Option.map_some, Option.some.injEq] at htrs'
    obtain ⟨a, b⟩ := q
    cases hq1
    exact ⟨b, hq2, htrs'.symm⟩

theorem Walk.snoc [Runnable v] (hf : IdFacts v) {ys : List (Input v)} {n n' : Node v} {x : Input v} (h : Walk w sc ys n)
    (hx : x ∈ inputsOf sc n) (hn : (move w n x).next = some n') (ht : (step v n.state x).outcome.taken = true) :
    Walk w sc (ys ++ [x]) n' := by
  have hs := h.state
  have hn' := move_next_taken hn ht
  refine ⟨Tried.snoc h.tried hx hn, h.taken_snoc ht, h.known_snoc hx, fun i hi => ?_, ?_, ?_⟩
  · rw [seenAfter_snoc, ← hs, List.mem_append]
    rw [hn'] at hi
    simp only [shownNext, sortIds, List.mem_eraseDups, List.mem_mergeSort, List.mem_filter, List.mem_append] at hi
    exact hi.1.imp (h.shown i) (·.1)
  · rw [run_results_snoc, ← hs, List.map_append, List.map_singleton]
    subst hn'
    obtain ⟨hlen, hw⟩ := h.watch
    refine ⟨by simp [watchNext, hlen], fun j deadline trs' hr htrs' p hp => ?_⟩
    obtain ⟨trs, htrs, rfl⟩ := watch_next_get hr htrs'
    simp only [watchStep, List.mem_append, List.mem_filter, List.mem_map] at hp
    have hmt : (step v n.state x).moment.time = (step v n.state x).state.now := rfl
    rcases hp with ⟨hp, hlate⟩ | ⟨ev, ⟨hev, hop⟩, rfl⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hlate
      obtain ⟨-, ⟨i, hi, he, ho, ht, ha⟩⟩ := hw j deadline trs hr htrs p hp
      refine ⟨by rw [← hmt]; exact hlate.1, i, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
      rw [List.getElem_append_left hi]
      refine ⟨he, ho, ht, fun l hl hil => ?_⟩
      by_cases hl' : l < ((run v (State.init v) ys).2.map Stepped.moment).length
      · rw [List.getElem_append_left hl']; exact ha l hl' hil
      · rw [getElem_append_last _ _ hl (by simp at hl hl' ⊢; omega)]; exact hlate.2
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hop
      refine ⟨by rw [← hmt]; omega, ((run v (State.init v) ys).2.map Stepped.moment).length, by simp, ?_⟩
      rw [getElem_append_last _ _ _ rfl]
      refine ⟨hev, hop.1, rfl, fun l hl hil => ?_⟩
      rw [getElem_append_last _ _ hl (by simp at hl hil ⊢; omega)]
      exact hop.2

  · subst hn'
    refine (step_ids hf (fun _ => .inl rfl) h.ids fun i hi => (inputs_shown h.ids hx i hi).symm).mono_on
      fun i hi hin => ?_
    by_cases hnm : IdV.isNamed i = true
    · exact .inl hnm
    · right
      simp only [shownNext, sortIds, List.mem_eraseDups, List.mem_mergeSort, List.mem_filter, List.mem_append]
      refine ⟨?_, List.contains_iff_mem.2 hin⟩
      rcases hi with (h1 | h1) | h1
      · exact absurd h1 hnm
      · exact .inl h1
      · refine .inr ⟨?_, by simpa using hnm⟩
        obtain ⟨ev, hev, hl⟩ := List.mem_flatMap.1 h1
        simp only [Stepped.writtenIds, List.mem_append]
        exact .inl (.inr (List.mem_flatMap.2 ⟨ev, hev, (idsOf_perm _ _).mem_iff.2 hl⟩))

/-- A deadline a step breaks at a node explore reached: the run and the step violate it, and the step takes place, as
a step that does not keeps the clock where every trigger the node watches is still due. -/
theorem Walk.broken [Runnable v] {ys : List (Input v)} {n : Node v} {x : Input v} (h : Walk w sc ys n) {j : Nat}
    {deadline : DeadlineV Nat v.data v.event} (hr : v.deadlines[j]? = some deadline) (hj : j ∈ (move w n x).broken) :
    deadline.Violated ((run v (State.init v) (ys ++ [x])).2.map Stepped.moment) ∧
      (step v n.state x).outcome.taken = true := by
  have hs := h.state
  obtain ⟨hlen, hw⟩ := h.watch
  obtain ⟨trs, htrs⟩ : ∃ trs, n.watch[j]? = some trs := by
    have : j < v.deadlines.length := (List.getElem?_eq_some_iff.1 hr).1
    exact ⟨n.watch[j], List.getElem?_eq_getElem (by omega)⟩
  have hlate : (watchStep deadline (step v n.state x).moment trs).1 = true := by
    change j ∈ (watchNext n (step v n.state x)).1 at hj
    simp only [watchNext, List.mem_map, List.mem_filter] at hj
    obtain ⟨⟨st, j'⟩, ⟨hmem, hl⟩, rfl⟩ := hj
    have hz : (v.deadlines.zip n.watch)[j']? = some (deadline, trs) := List.getElem?_zip_eq_some.2 ⟨hr, htrs⟩
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_map, hz] at hmem
    simp only [Option.map_some, Option.some.injEq] at hmem
    rw [← hmem] at hl
    exact hl
  simp only [watchStep, List.any_eq_true, decide_eq_true_eq] at hlate
  obtain ⟨p, hp, hpl⟩ := hlate
  obtain ⟨hdue, i, hi, he, ho, ht, ha⟩ := hw j deadline trs hr htrs p hp
  have htk : (step v n.state x).outcome.taken = true := by
    cases htk : (step v n.state x).outcome.taken
    · obtain ⟨hst, -⟩ := step_untaken htk
      have : (step v n.state x).moment.time = n.state.now := by
        show (step v n.state x).state.now = _
        rw [hst]; cases x <;> rfl
      omega
    · rfl
  refine ⟨?_, htk⟩
  rw [run_results_snoc, ← hs, List.map_append, List.map_singleton]
  refine ⟨i, ((run v (State.init v) ys).2.map Stepped.moment).length, p.1, hi, by simp, ?_, ho, ?_,
    fun l hil hl => ?_⟩
  · rw [List.getElem_append_left hi]; exact he
  · rw [getElem_append_last _ _ _ rfl, List.getElem_append_left hi, ht]; exact hpl
  · rw [List.getElem_append_left hl]
    exact ha l hl hil

end Walks

section Witnessed

/-- A hit's run: its path reaches a node explore keeps, its input is one explore tries there, and `P` holds of both. -/
def HitAt [Runnable v] (w : Written) (sc : Tries) (h : Hit v) (P : Node v → Input v → Prop) : Prop :=
  ∃ n, Walk w sc h.path.reverse n ∧ h.input ∈ inputsOf sc n ∧ P n h.input

/-- A first kind a pair map records at a key, with the input taking it at the end of its path: explore tries the input
at the node the path reaches, the service accepts it, and it moves to a node of that key, not the node's own. -/
def PairIn [Runnable v] (w : Written) (sc : Tries) (key : ErlangTerm) (e : InputKind × Nat × List (Input v) × Input v) : Prop :=
  ∃ n n', Walk w sc e.2.2.1.reverse n ∧ e.2.2.2 ∈ inputsOf sc n ∧ inputKind v n.state e.2.2.2 = some e.1 ∧
    (step v n.state e.2.2.2).outcome = .accepted ∧ (move w n e.2.2.2).next = some n' ∧ n'.key = key ∧ key ≠ n.key

/-- A second kind a pair map records at a key: some node of that key explore keeps takes an input of the kind. -/
def PairOut [Runnable v] (w : Written) (sc : Tries) (key : ErlangTerm) (b : InputKind) : Prop :=
  ∃ ys m, Walk w sc ys m ∧ m.key = key ∧ ∃ y ∈ inputsOf sc m, inputKind v m.state y = some b ∧
    (step v m.state y).outcome.taken = true

/-- What explore's search state records is what its runs show: each node it keeps is its path's, and each hit's and
pair entry's run does what it was recorded for. -/
structure Witnessed [Runnable v] (w : Written) (sc : Tries) (st : BfsState v) : Prop where
  nodes : ∀ i (h : i < st.nodes.size), Walk w sc (st.nodes[i]).2.reverse (st.nodes[i]).1 ∧
    st.seen.contains (st.nodes[i]).1.key = true
  classes : ∀ p ∈ st.classes.toList, HitAt w sc p.2 fun n x => p.1 ∈ classes v x (step v n.state x)
  faults : ∀ p ∈ st.faults.toList, HitAt w sc p.2 fun n x => (step v n.state x).outcome = .halted (.fault p.1)
  deadlines : ∀ p ∈ st.deadlines.toList, HitAt w sc p.2 fun n x => p.1 ∈ (move w n x).broken
  pairIn : ∀ key e, e ∈ kindsAt st.pairIn key → PairIn w sc key e
  pairOut : ∀ key b, b ∈ kindsAt st.pairOut key → PairOut (v := v) w sc key b

theorem mem_addHit {κ : Type} [BEq κ] {hit : Hit v} {hs : Hits κ v} {c : κ} {p : κ × Hit v}
    (h : p ∈ (addHit hit hs c).toList) : p ∈ hs.toList ∨ p = (c, hit) := by
  unfold addHit at h
  split at h
  · exact .inl h
  · simpa using h

theorem mem_foldl_addHit {κ : Type} [BEq κ] {hit : Hit v} {p : κ × Hit v} : (l : List κ) → (hs : Hits κ v) →
    p ∈ (l.foldl (addHit hit) hs).toList → p ∈ hs.toList ∨ (p.1 ∈ l ∧ p.2 = hit)
  | [], _, h => .inl h
  | _ :: l, hs, h => by
    rcases mem_foldl_addHit l _ h with h | h
    · rcases mem_addHit h with h | rfl
      · exact .inl h
      · exact .inr ⟨List.mem_cons_self, rfl⟩
    · exact .inr ⟨List.mem_cons_of_mem _ h.1, h.2⟩

theorem mem_kindsAt_insert {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] {m : Std.HashMap κ (List α)} {k key : κ}
    {l : List α} {e : α} (h : e ∈ kindsAt (m.insert k l) key) : (k = key ∧ e ∈ l) ∨ e ∈ kindsAt m key := by
  unfold kindsAt at h ⊢
  rw [Std.HashMap.getD_insert] at h
  split at h
  · rename_i hk
    exact .inl ⟨by simpa using hk, h⟩
  · exact .inr h

theorem keep_cases {cap : Nat} {ps : List (Input v)} {x : Input v} {st : BfsState v} (next : Option (Node v)) :
    (keep cap ps x st (next.map fun n' => (n', n'.key))).1 = st.nodes ∨
    ∃ n', next = some n' ∧ st.seen.contains n'.key = false ∧
      (keep cap ps x st (next.map fun n' => (n', n'.key))).1 = st.nodes.push (n', x :: ps) ∧
      (keep cap ps x st (next.map fun n' => (n', n'.key))).2.1 = st.seen.insert n'.key := by
  cases next with
  | none => exact .inl rfl
  | some n' =>
    simp only [Option.map, keep]
    split
    · exact .inl rfl
    · rename_i h1
      split
      · exact .inl rfl
      · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h1
        exact .inr ⟨n', rfl, h1.2, rfl, rfl⟩

theorem visit_witnessed [Runnable v] (hf : IdFacts v) {cap k i : Nat} {ps : List (Input v)} {n : Node v} {st : BfsState v} {x : Input v}
    (hst : Witnessed w sc st) (hw : Walk w sc ps.reverse n) (hk : st.seen.contains n.key = true)
    (hx : x ∈ inputsOf sc n) :
    Witnessed w sc (visit w cap k i ps n n.key st x) ∧
      ∀ key, st.seen.contains key = true → (visit w cap k i ps n n.key st x).seen.contains key = true := by
  have hseen := (keep_spec (cap := cap) (ps := ps) (x := x) (st := st) (move w n x).next).1
  have hhit : ∀ P : Node v → Input v → Prop, P n x → HitAt w sc ⟨k + 1, ps, x⟩ P := fun _ hp => ⟨n, hw, hx, hp⟩
  have hcases := keep_cases (cap := cap) (ps := ps) (x := x) (st := st) (move w n x).next
  unfold visit
  dsimp only
  refine ⟨⟨fun j hj => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun key e he => ?_, fun key b hb => ?_⟩,
    hseen⟩
  · rcases hcases with he | ⟨n', hn', hnew, he, hs⟩
    · simp only [he] at hj ⊢
      exact (hst.nodes j hj).imp_right (hseen _)
    · simp only [he, hs] at hj ⊢
      by_cases hlt : j < st.nodes.size
      · rw [Array.getElem_push_lt hlt]
        exact (hst.nodes j hlt).imp_right fun h => by simp [Std.HashSet.contains_insert, h]
      · have : j = st.nodes.size := by simp at hj; omega
        subst this
        rw [Array.getElem_push_eq]
        refine ⟨?_, by simp [Std.HashSet.contains_insert]⟩
        rcases move_next_taken_or hn' with ht | rfl
        · simpa using hw.snoc hf hx hn' ht
        · rw [hk] at hnew; cases hnew
  · rcases mem_foldl_addHit _ _ hp with hp | ⟨hp, he⟩
    · exact hst.classes p hp
    · rw [he]; exact hhit _ hp
  · split at hp
    · rename_i f hf
      rcases mem_addHit hp with hp | rfl
      · exact hst.faults p hp
      · exact hhit _ hf
    · exact hst.faults p hp
  · rcases mem_foldl_addHit _ _ hp with hp | ⟨hp, he⟩
    · exact hst.deadlines p hp
    · rw [he]; exact hhit _ hp
  · dsimp only at he
    split at he
    · rename_i a o nxt n'' key' hkind ho hnxt
      split at he
      · exact hst.pairIn key e he
      · rename_i hnew
        rcases mem_kindsAt_insert he with ⟨rfl, he'⟩ | he
        · rcases List.mem_append.1 he' with he | he
          · exact hst.pairIn _ e he
          · rw [List.mem_singleton.1 he]
            cases hm : (move w n x).next with
            | none => rw [hm] at hnxt; cases hnxt
            | some n' =>
              rw [hm] at hnxt
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hnxt
              refine ⟨n, n', hw, hx, hkind, ho, hm, hnxt.2, fun e => hnew ?_⟩
              simp [e]
        · exact hst.pairIn key e he
    · exact hst.pairIn key e he
  · dsimp only at hb
    split at hb
    · rename_i b' hkind
      split at hb
      · exact hst.pairOut key b hb
      · rename_i hc
        rcases mem_kindsAt_insert hb with ⟨rfl, hb'⟩ | hb
        · rcases List.mem_append.1 hb' with hb | hb
          · exact hst.pairOut _ b hb
          · rw [List.mem_singleton.1 hb]
            simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hc
            exact ⟨ps.reverse, n, hw, rfl, x, hx, hkind, by simpa [move, moveOf] using hc.1⟩
        · exact hst.pairOut key b hb
    · exact hst.pairOut key b hb

theorem level_witnessed [Runnable v] (hf : IdFacts v) {cap k : Nat} (lo hi : Nat) {st : BfsState v} (h : Witnessed w sc st) :
    Witnessed w sc (level w sc cap k st lo hi) := by
  unfold level
  refine foldl_inv (Witnessed w sc) (fun _ => True) _ (fun st i hst _ => ?_) _ st (fun _ _ => trivial) h
  split
  · rename_i n ps hget
    obtain ⟨hj, he⟩ := Array.getElem?_eq_some_iff.1 hget
    obtain ⟨hw, hk⟩ := hst.nodes i hj
    rw [he] at hw hk
    exact (foldl_inv (fun s => Witnessed w sc s ∧ s.seen.contains n.key = true) (· ∈ inputsOf sc n) _
      (fun s x hs hx => (visit_witnessed hf hs.1 hw hs.2 hx).imp_right fun h => h _ hs.2) _ st (fun _ h => h)
      ⟨hst, hk⟩).1
  · exact hst

theorem levels_witnessed [Runnable v] (hf : IdFacts v) {depth cap : Nat} : (fuel k : Nat) → depth - k ≤ fuel → (st : BfsState v) →
    (lo hi : Nat) → (sizes : Array Nat) → Witnessed w sc st → Witnessed w sc (levels w sc depth cap k st lo hi sizes).st
  | 0, k, hk0, st, lo, hi, sizes, h => by
    unfold levels
    have hk : ¬ k < depth := by omega
    simp only [hk, ↓reduceIte]
    exact h
  | fuel + 1, k, hk0, st, lo, hi, sizes, h => by
    unfold levels
    split
    · split
      · exact h
      · have h' := level_witnessed (w := w) (sc := sc) (cap := cap) (k := k) hf lo hi h
        simp only
        split
        · exact h'
        · exact levels_witnessed hf fuel (k + 1) (by omega) _ _ _ _ h'
    · exact h

theorem init_witnessed [Runnable v] (hf : IdFacts v) : Witnessed w sc (BfsState.init v) := by
  refine ⟨fun j hj => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun key e he => ?_, fun key b hb => ?_⟩
  · have : j = 0 := by simp [BfsState.init] at hj; omega
    subst this
    exact ⟨Walk.init hf, by simp [BfsState.init]⟩
  all_goals simp_all [BfsState.init, kindsAt]

theorem bfs_witnessed [Runnable v] (hf : IdFacts v) (depth cap : Nat) :
    Witnessed w sc (levels w sc depth cap 0 (BfsState.init v) 0 (BfsState.init v).nodes.size
      #[(BfsState.init v).nodes.size]).st :=
  levels_witnessed hf _ 0 (Nat.le_refl _) _ _ _ _ (init_witnessed hf)

/-- Every class explore met is shown by its hit's run: a run explore tries, at whose last step the class shows. -/
theorem bfs_classes [Runnable v] (hf : IdFacts v) (depth cap : Nat) :
    ∀ p ∈ (bfs v w sc depth cap).classes, HitAt w sc p.2 fun n x => p.1 ∈ classes v x (step v n.state x) :=
  (bfs_witnessed hf depth cap).classes

/-- Every fault explore met ends its hit's run: a run explore tries, whose last step faults by it. -/
theorem bfs_faults [Runnable v] (hf : IdFacts v) (depth cap : Nat) :
    ∀ p ∈ (bfs v w sc depth cap).faults, HitAt w sc p.2 fun n x => (step v n.state x).outcome = .halted (.fault p.1) :=
  (bfs_witnessed hf depth cap).faults

/-- Every deadline explore found broken is broken by its hit's last step. -/
theorem bfs_deadlines [Runnable v] (hf : IdFacts v) (depth cap : Nat) :
    ∀ p ∈ (bfs v w sc depth cap).deadlines, HitAt w sc p.2 fun n x => p.1 ∈ (move w n x).broken :=
  fun p hp => (bfs_witnessed hf depth cap).deadlines p (List.mem_mergeSort.1 hp)

theorem kindPairs_get (st : BfsState v) {ab : InputKind × InputKind} {val : Nat × List (Input v) × Input v}
    (h : (kindPairs st).get? ab = some val) :
    ∃ key, (ab.1, val.1, val.2) ∈ kindsAt st.pairIn key ∧ ab.2 ∈ kindsAt st.pairOut key := by
  let Q (acc : Std.HashMap (InputKind × InputKind) (Nat × List (Input v) × Input v)) : Prop :=
    ∀ ab val, acc.get? ab = some val → ∃ key, (ab.1, val.1, val.2) ∈ kindsAt st.pairIn key ∧
      ab.2 ∈ kindsAt st.pairOut key
  have hins : ∀ acc key a i x b, Q acc → (a, i, x) ∈ kindsAt st.pairIn key → b ∈ kindsAt st.pairOut key →
      Q (acc.insert (a, b) (i, x)) := by
    intro acc key a i x b hq ha hb ab val hv
    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hv
    split at hv
    · rename_i he
      cases hv
      obtain rfl := beq_iff_eq.1 he
      exact ⟨key, ha, hb⟩
    · exact hq ab val (by rw [Std.HashMap.get?_eq_getElem?]; exact hv)
  have hq : Q (kindPairs st) := by
    unfold kindPairs
    refine foldl_inv Q (fun _ => True) _ (fun acc j hacc _ => ?_) _ _ (fun _ _ => trivial)
      (fun ab val hv => by simp at hv)
    split
    · rename_i n _ _
      refine foldl_inv Q (· ∈ kindsAt st.pairIn n.key) _ (fun acc e hacc he => ?_) _ acc (fun _ h => h) hacc
      obtain ⟨a, i, x⟩ := e
      refine foldl_inv Q (· ∈ kindsAt st.pairOut n.key) _ (fun acc b hacc hb => ?_) _ acc (fun _ h => h) hacc
      split
      · split
        · exact hacc
        · exact hins acc _ a i x b hacc he hb
      · exact hins acc _ a i x b hacc he hb
    · exact hacc
  exact hq ab val h

/-- A pair explore found: the run on `path` reaches a node it keeps where it tries `x`, of kind `a`, which the service
accepts and which moves to a node of another key, and at that node an input of kind `b` takes place. -/
def PairFound [Runnable v] (w : Written) (sc : Tries) (a b : InputKind) (path : List (Input v)) (x : Input v) : Prop :=
  ∃ n n', Walk w sc path.reverse n ∧ x ∈ inputsOf sc n ∧ inputKind v n.state x = some a ∧
    (step v n.state x).outcome = .accepted ∧ (move w n x).next = some n' ∧ n'.key ≠ n.key ∧
    ∃ y ∈ inputsOf sc n', inputKind v n'.state y = some b ∧ (step v n'.state y).outcome.taken = true

/-- Every pair explore found is one: the pair map records the second kind at the first's key, and the node that key
belongs to is a renaming of the one the first input moves to, which takes a renamed input of the second kind. -/
theorem bfs_pairs [Runnable v] {P : List AnySite} (chk : Ir.Checked P v) (hv : v.Equivariant) (h0 : w.state (State.init v) = true)
    {depth cap : Nat} {a b : InputKind} {i : Nat} {path : List (Input v)} {x : Input v}
    (h : (bfs v w sc depth cap).pairs.get? (a, b) = some (i, path, x)) : PairFound w sc a b path x := by
  have hwit := bfs_witnessed (w := w) (sc := sc) (v := v) (IdFacts.of chk hv) depth cap
  obtain ⟨key, hin, hout⟩ := kindPairs_get _ h
  obtain ⟨n, n', hw, hx, hka, hacc, hn, hkey, hne⟩ := hwit.pairIn _ _ hin
  obtain ⟨ys, m, hm, hmkey, y, hy, hkb, hty⟩ := hwit.pairOut _ _ hout
  have hrn' := (Tried.snoc hw.tried hx hn).reach (.init h0)
  have hrm := hm.tried.reach (.init h0)
  have hl := key_link chk hv (Reach.inv chk.sites chk.reach hrm) (Reach.inv chk.sites chk.reach hrn')
    (hmkey.trans hkey.symm)
  obtain ⟨y', hy', -, -, -, -, -, hk', ht'⟩ :=
    link_move chk ⟨hv, fun m hm => (chk.keys m hm).2⟩ w sc hl (Reach.inv chk.sites chk.reach hrm) hy
  exact ⟨n, n', hw, hx, hka, hacc, hn, hkey ▸ hne, y', hy', hk' ▸ hkb, ht' ▸ hty⟩

end Witnessed

section PairRuns

/-- `x` moves explore from the node the run `ys` reaches to one no chain of renamings of ids, wire ids and time relates
to it: the step changes the state, the ids the trace has shown, or the triggers a deadline watches. -/
def ChangesNode [Runnable v] (P : List AnySite) (w : Written) (ys : List (Input v)) (x : Input v) : Prop :=
  ∃ n n', ys.foldlM (fun n z => (move w n z).next) (Node.init v) = some n ∧ (move w n x).next = some n' ∧ ¬ Sim P n n'

/-- A run whose last two steps take an input of kind `a`, which the service accepts and which changes explore's node,
and then one of kind `b`: every step takes place and names only ids an earlier line of its trace wrote. -/
structure PairRun (v : ServiceV) [Runnable v] (P : List AnySite) (w : Written) (a b : InputKind) where
  ys : List (Input v)
  x : Input v
  y : Input v
  taken : TakenRun (State.init v) (ys ++ [x, y])
  known : knownRun [] (State.init v) (ys ++ [x, y]) = true
  first : inputKind v (run v (State.init v) ys).1 x = some a
  accepted : (step v (run v (State.init v) ys).1 x).outcome = .accepted
  changes : ChangesNode P w ys x
  second : inputKind v (step v (run v (State.init v) ys).1 x).state y = some b

theorem PairFound.node [Runnable v] {P : List AnySite} (hf : IdFacts v) {a b : InputKind} {path : List (Input v)} {x : Input v} (h : PairFound w sc a b path x)
    {m : Node v} (hm : (path.reverse ++ [x]).foldlM (fun n z => (move w n z).next) (Node.init v) = some m) :
    ∃ n, Walk w sc path.reverse n ∧ (step v n.state x).outcome = .accepted ∧ inputKind v n.state x = some a ∧
      Walk w sc (path.reverse ++ [x]) m ∧ m.state = (step v n.state x).state ∧ ChangesNode P w path.reverse x ∧
      ∃ y ∈ inputsOf sc m, inputKind v m.state y = some b ∧ (step v m.state y).outcome.taken = true := by
  obtain ⟨n, n', hw, hx, hka, hacc, hn, hne, hy⟩ := h
  rw [(Tried.snoc hw.tried hx hn).foldlM] at hm
  cases hm
  exact ⟨n, hw, hacc, hka, hw.snoc hf hx hn (by rw [hacc]; rfl), move_next_state hn,
    ⟨n, _, hw.tried.foldlM, hn, fun hs => hne hs.key.symm⟩, hy⟩

theorem PairFound.run [Runnable v] {P : List AnySite} (hf : IdFacts v) {a b : InputKind} {path : List (Input v)} {x : Input v} (h : PairFound w sc a b path x)
    {m : Node v} (hm : (path.reverse ++ [x]).foldlM (fun n z => (move w n z).next) (Node.init v) = some m)
    {y : Input v} (hy : y ∈ inputsOf sc m) (hkb : inputKind v m.state y = some b)
    (hty : (step v m.state y).outcome.taken = true) :
    TakenRun (State.init v) (path.reverse ++ [x, y]) ∧ knownRun [] (State.init v) (path.reverse ++ [x, y]) = true ∧
      inputKind v (run v (State.init v) path.reverse).1 x = some a ∧
      (step v (run v (State.init v) path.reverse).1 x).outcome = .accepted ∧ ChangesNode P w path.reverse x ∧
      inputKind v (step v (run v (State.init v) path.reverse).1 x).state y = some b := by
  obtain ⟨n, hw, hacc, hka, hwm, hms, hch, -⟩ := h.node (P := P) hf hm
  have e : path.reverse ++ [x, y] = path.reverse ++ [x] ++ [y] := by simp
  rw [e, ← hw.state, ← hms]
  exact ⟨hwm.taken_snoc hty, hwm.known_snoc hy, hka, hacc, hch, hkb⟩

theorem or_head_mem {α : Type} {p : α → Bool} {l : List α} {y : α} (h : (l.find? p).or l.head? = some y) : y ∈ l := by
  cases hf : l.find? p with
  | some z => rw [hf] at h; cases h; exact List.mem_of_find?_eq_some hf
  | none => rw [hf] at h; exact List.mem_of_mem_head? h

/-- The pair's run: the path, the first input, and at the node it moves to an input of the second kind, one that
changes the node where some does. -/
def Found.pairRun [Runnable v] (P : List AnySite) (hf : IdFacts v) (w : Written) (sc : Tries) (a b : InputKind)
    (path : List (Input v)) (x : Input v) (h : PairFound w sc a b path x) : PairRun v P w a b :=
  match hm : (path.reverse ++ [x]).foldlM (fun n z => (move w n z).next) (Node.init v) with
  | none => False.elim (by obtain ⟨n, n', hw, hx, -, -, hn, -, -⟩ := h; rw [(Tried.snoc hw.tried hx hn).foldlM] at hm; cases hm)
  | some m =>
    let moves := (inputsOf sc m).filter fun y => inputKind v m.state y == some b && (step v m.state y).outcome.taken
    let changes (y : Input v) : Bool := match (move w m y).next with
      | some n' => n'.key != m.key
      | none => true
    match hy : (moves.find? changes).or moves.head? with
    | none => False.elim (by
        obtain ⟨-, -, -, -, -, -, -, y, hy', hkb, hty⟩ := h.node (P := P) hf hm
        have hmem : y ∈ moves := List.mem_filter.2 ⟨hy', by simp [hkb, hty]⟩
        cases hmv : moves with
        | nil => rw [hmv] at hmem; cases hmem
        | cons z zs =>
          rw [hmv] at hy
          cases hf : (z :: zs).find? changes <;> simp [hf] at hy)
    | some y =>
      have hmem := List.mem_filter.1 (or_head_mem hy)
      have hc : inputKind v m.state y = some b ∧ (step v m.state y).outcome.taken = true := by simpa using hmem.2
      have hr := h.run (P := P) hf hm hmem.1 hc.1 hc.2
      ⟨path.reverse, x, y, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩

end PairRuns

end Tazuna.Explore
