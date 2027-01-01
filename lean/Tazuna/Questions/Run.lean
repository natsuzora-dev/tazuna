import Tazuna.Questions.Goal

/-! What the words of a fact and of a goal run to. -/

namespace Tazuna.Core

/-! ## A value equals itself -/

private theorem hasRow_of_mem {eqK eqV : Val → Val → Bool} {e : Val × Val} (hk : eqK e.1 e.1 = true)
    (hv : eqV e.2 e.2 = true) : ∀ {ys : List (Val × Val)}, e ∈ ys → hasRow eqK eqV e.1 e.2 ys = true
  | y :: ys, h => by
      rw [hasRow, Bool.or_eq_true]
      rcases List.mem_cons.1 h with rfl | h
      · exact .inl (by rw [hk, hv]; rfl)
      · exact .inr (hasRow_of_mem hk hv h)

private theorem rowsIncluded_of {eqK eqV : Val → Val → Bool} : ∀ {xs ys : List (Val × Val)},
    (∀ e, e ∈ xs → hasRow eqK eqV e.1 e.2 ys = true) → rowsIncluded eqK eqV xs ys = true
  | [], _, _ => rfl
  | e :: xs, ys, h => by
      rw [rowsIncluded, h e (by simp), rowsIncluded_of fun x hx => h x (by simp [hx])]; rfl

private theorem listAll2_refl {eq : Val → Val → Bool} : ∀ {xs : List Val}, (∀ x, x ∈ xs → eq x x = true) →
    listAll2 eq xs xs = true
  | [], _ => rfl
  | x :: xs, h => by rw [listAll2, h x (by simp), listAll2_refl fun y hy => h y (by simp [hy])]; rfl

mutual

theorem eqvAt_refl : ∀ {t : Ty} {v : Val}, Val.Has t v → Val.eqvAt t v v = true
  | .atom a, v, h => by cases a <;> cases v <;> simp_all [Val.Has, Val.eqvAt]
  | .data _ cs, v, h => by
      obtain ⟨k, xs, rfl, hx⟩ := has_data h
      simp only [Val.eqvAt, beq_self_eq_true, Bool.true_and]; exact eqvCtors_refl hx
  | .list a, .lst xs, h => by
      rw [Val.eqvAt]; exact listAll2_refl fun x hx => eqvAt_refl (has_list h x hx)
  | .table k v, .tbl xs, h => by
      have hr := rows_iff.1 h
      rw [Val.eqvAt, beq_self_eq_true, Bool.true_and]
      exact rowsIncluded_of fun e he => hasRow_of_mem ((eqvAt_iff hr.simple (hr.key e he) (hr.key e he)).2 rfl)
        (eqvAt_refl (hr.value e he)) he
  | .bag a, .bag xs, _ => by simp [Val.eqvAt, sameCounts]
  | .list _, .b _, h | .list _, .n _, h | .list _, .s _, h | .list _, .id _, h | .list _, .con .., h
  | .list _, .tbl _, h | .list _, .bag _, h
  | .table .., .b _, h | .table .., .n _, h | .table .., .s _, h | .table .., .id _, h | .table .., .con .., h
  | .table .., .lst _, h | .table .., .bag _, h
  | .bag _, .b _, h | .bag _, .n _, h | .bag _, .s _, h | .bag _, .id _, h | .bag _, .con .., h
  | .bag _, .tbl _, h | .bag _, .lst _, h => by simp [Val.Has] at h

theorem eqvCtors_refl : ∀ {cs : Ctors} {k : Nat} {xs : List Val}, Val.HasCtors cs k xs →
    Val.eqvCtors cs k xs xs = true
  | .nil, _, _, h => by simp [Val.HasCtors] at h
  | .cons _ _ _, 0, _, h => by rw [Val.HasCtors] at h; rw [Val.eqvCtors]; exact eqvFields_refl h
  | .cons _ _ _, _ + 1, _, h => by rw [Val.HasCtors] at h; rw [Val.eqvCtors]; exact eqvCtors_refl h

theorem eqvFields_refl : ∀ {fs : Fields} {xs : List Val}, Val.HasFields fs xs → Val.eqvFields fs xs xs = true
  | .nil, [], _ => by simp [Val.eqvFields]
  | .nil, _ :: _, h | .cons .., [], h => by simp [Val.HasFields] at h
  | .cons _ _ _, _ :: _, h => by
      rw [Val.HasFields] at h; rw [Val.eqvFields, eqvAt_refl h.1, eqvFields_refl h.2]; rfl

end

/-! ## Truth -/

section

variable {ctx : List Ty} {e : Env Run ctx}

/-- The term runs to true. -/
def Term.Is (p : Term ctx .bool) (e : Env Run ctx) : Prop := (run p e).toBool = true

theorem is_iff {p : Term ctx .bool} (he : EnvHas e) : p.Is e ↔ run p e = .b true := by
  have h : Val.Has .bool (run p e) := run_has p he
  unfold Term.Is
  cases hv : run p e <;> rw [hv] at h <;> simp [Val.Has] at h
  simp [Val.toBool]

theorem is_true : (Term.bool true : Term ctx .bool).Is e := rfl
theorem is_and {a b : Term ctx .bool} : (Term.and a b).Is e ↔ a.Is e ∧ b.Is e := by
  unfold Term.Is; rw [run_and, Bool.and_eq_true]
theorem is_not {a : Term ctx .bool} : (Term.not a).Is e ↔ ¬ a.Is e := by
  unfold Term.Is; rw [run_not]; simp
theorem run_ite {t : Ty} {c : Term ctx .bool} {a b : Term ctx t} :
    run (.ite c a b) e = if (run c e).toBool then run a e else run b e := rfl
theorem is_or {a b : Term ctx .bool} : (Term.or a b).Is e ↔ a.Is e ∨ b.Is e := by
  change (if (run a e).toBool then Val.b true else run b e).toBool = true ↔ _
  unfold Term.Is
  split <;> simp_all [Val.toBool]
theorem is_imp {a b : Term ctx .bool} : (Term.imp a b).Is e ↔ (a.Is e → b.Is e) := by
  change (if (run a e).toBool then run b e else Val.b true).toBool = true ↔ _
  unfold Term.Is
  split <;> simp_all [Val.toBool]
theorem is_all : ∀ {ps : List (Term ctx .bool)}, (Term.all ps).Is e ↔ ∀ p, p ∈ ps → p.Is e
  | [] => by simp [Term.all, is_true]
  | [p] => by simp [Term.all]
  | p :: q :: r => by rw [Term.all, is_and, is_all (ps := q :: r)]; simp; nofun
theorem is_same {t : Ty} {a b : Term ctx t} : (Term.same a b).Is e ↔ Val.eqvAt t (run a e) (run b e) = true := Iff.rfl
theorem is_same_int {a b : Term ctx .int} {m n : Int} (ha : run a e = .n m) (hb : run b e = .n n) :
    (Term.same a b).Is e ↔ m = n := by unfold Term.Is; rw [run_same_int ha hb, beq_iff_eq]
theorem is_same_instant {a b : Term ctx .instant} {m n : Int} (ha : run a e = .n m) (hb : run b e = .n n) :
    (Term.same a b).Is e ↔ m = n := by rw [is_same, ha, hb]; simp [Val.eqvAt]
theorem is_lt {a b : Term ctx .int} {m n : Int} (ha : run a e = .n m) (hb : run b e = .n n) :
    (Term.lt a b).Is e ↔ m < n := by
  change decide ((run a e).toInt < (run b e).toInt) = true ↔ _
  rw [ha, hb, decide_eq_true_eq]; rfl
theorem is_le {a b : Term ctx .int} {m n : Int} (ha : run a e = .n m) (hb : run b e = .n n) :
    (Term.le a b).Is e ↔ m ≤ n := by
  change decide ((run a e).toInt ≤ (run b e).toInt) = true ↔ _
  rw [ha, hb, decide_eq_true_eq]; rfl
theorem is_allOf {a : Ty} {b : Term ctx (.bag a)} {f : Term (a :: ctx) .bool} :
    (Term.allOf b f).Is e ↔ ∀ x, x ∈ (run b e).items → f.Is (ctx := a :: ctx) (x, e) := by
  change ((run b e).items.all fun x => (run f (x, e)).toBool) = true ↔ _
  rw [List.all_eq_true]; rfl
theorem is_anyOf {a : Ty} {b : Term ctx (.bag a)} {f : Term (a :: ctx) .bool} :
    (Term.anyOf b f).Is e ↔ ∃ x, x ∈ (run b e).items ∧ f.Is (ctx := a :: ctx) (x, e) := by
  change ((run b e).items.any fun x => (run f (x, e)).toBool) = true ↔ _
  rw [List.any_eq_true]; rfl

theorem run_let {a t : Ty} {x : Term ctx a} {b : Term (a :: ctx) t} {v : Val} (h : run x e = v) :
    run (.let_ x b) e = run (ctx := a :: ctx) b (v, e) := h ▸ rfl

theorem is_app {takes : List Ty} {f : Term takes .bool} {xs : Terms ctx takes} :
    (f.app xs).Is e ↔ f.Is (evalArgs xs () e) := by unfold Term.Is; rw [run_app]
theorem is_ren {ctx' : List Ty} {r : Ren ctx ctx'} {e' : Env Run ctx'} (h : Follows r e e')
    {p : Term ctx .bool} : (p.ren r).Is e' ↔ p.Is e := by unfold Term.Is; rw [run_ren h]

end

end Tazuna.Core

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning

variable {ts : Topics} {ctx : List Ty} {e : Env Run ctx}

section

variable {a b : Term ctx .instant} {m n : Int}

theorem run_later {k : Nat} (ha : run a e = .n m) : run (later a k) e = .n (m + k) := by
  change Val.n ((run a e).toInt + _) = _
  rw [ha]; rfl
theorem is_before (ha : run a e = .n m) (hb : run b e = .n n) : (isBefore a b).Is e ↔ m < n := by
  change decide ((run a e).toInt < (run b e).toInt) = true ↔ _
  rw [ha, hb, decide_eq_true_eq]; rfl
theorem is_notAfter (ha : run a e = .n m) (hb : run b e = .n n) : (notAfter a b).Is e ↔ m ≤ n := by
  change (!decide ((run b e).toInt < (run a e).toInt)) = true ↔ _
  rw [ha, hb, Bool.not_eq_true', decide_eq_false_iff_not, Int.not_lt]; rfl
theorem run_latest (ha : run a e = .n m) (hb : run b e = .n n) : run (latest a b) e = .n (max m n) := by
  rw [latest, run_ite]
  have := is_notAfter ha hb
  unfold Term.Is at this
  split
  · rename_i h; rw [hb, Int.max_eq_right (this.1 h)]
  · rename_i h; rw [ha, Int.max_eq_left (Int.le_of_not_le fun h' => h (this.2 h'))]

end

/-- An `Option(Instant)` that is there, as the meaning reads it. -/
theorem is_ifSome {x : Term ctx (.opt .instant)} {there : Term (.instant :: ctx) .bool} {none_ : Term ctx .bool}
    (he : EnvHas e) : (ifSome x there none_).Is e ↔ match instantOf (run x e) with
      | some n => there.Is (ctx := .instant :: ctx) (.n n, e)
      | none => none_.Is e := by
  obtain ⟨k, xs, hv, hx⟩ : ∃ k xs, run x e = .con k xs ∧ _ := has_data (run_has x he)
  unfold ifSome Term.Is
  change (Domain.case (V := Run) (run x e) _).toBool = true ↔ _
  match k, xs, hx with
  | 0, [y], hx =>
    rw [hv, run_case (fs := .cons none .instant .nil) rfl]
    simp only [Val.HasCtors, Val.HasFields, and_true] at hx
    cases y <;> simp only [Val.Has] at hx
    rfl
  | 0, [], hx => simp [Val.HasCtors, Val.HasFields] at hx
  | 0, _ :: _ :: _, hx => simp [Val.HasCtors, Val.HasFields] at hx
  | 1, xs, _ => rw [hv, run_case (fs := .nil) rfl]; rfl
  | n + 2, _, hx => simp [Val.HasCtors] at hx

/-! ## An entry -/

section

variable {m : Ty} {x : Term ctx (EntryTy m)} {a : Entry ts} {heard : Std.HashSet (Key ts)}

theorem run_message (h : run x e = a.val heard) : run (message x) e = a.message := run_field (k := 0) h rfl
theorem run_sentAt (h : run x e = a.val heard) : run (sentAt x) e = .n a.time := run_field (k := 1) h rfl
theorem run_stepOf (h : run x e = a.val heard) : run (stepOf x) e = .n a.step := run_field (k := 2) h rfl
theorem run_nthOf (h : run x e = a.val heard) : run (nthOf x) e = .n a.nth := run_field (k := 3) h rfl
theorem is_heard (h : run x e = a.val heard) : (isHeard x).Is e ↔ heard.contains a.key = true := by
  have : run (isHeard x) e = .b (heard.contains a.key) := run_field (k := 4) h rfl
  unfold Term.Is; rw [this]; rfl

end

/-- The entries of a topic. -/
theorem run_on {sent : Term ctx (EntriesTy ts)} {heard : Std.HashSet (Key ts)} {l : List (Entry ts)}
    (h : run sent e = entriesVal heard l) (t : ts.One) :
    run (on sent t) e = .bag ((l.filter (·.topic == t)).map (·.val heard)) := run_field h (by simp)

theorem is_eachOn {sent : Term ctx (EntriesTy ts)} {heard : Std.HashSet (Key ts)} {l : List (Entry ts)}
    (h : run sent e = entriesVal heard l) {t : ts.One} {f : Term (EntryTy (ts.message t) :: ctx) .bool} :
    (Term.allOf (on sent t) f).Is e ↔ ∀ a, a ∈ l → a.topic = t → f.Is (ctx := _ :: ctx) (a.val heard, e) := by
  rw [is_allOf, run_on h]
  simp only [Val.items, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨fun h a ha ht => h _ ⟨a, ⟨ha, ht⟩, rfl⟩, fun h x ⟨a, ⟨ha, ht⟩, hx⟩ => hx ▸ h a ha ht⟩

theorem is_someOn {sent : Term ctx (EntriesTy ts)} {heard : Std.HashSet (Key ts)} {l : List (Entry ts)}
    (h : run sent e = entriesVal heard l) {t : ts.One} {f : Term (EntryTy (ts.message t) :: ctx) .bool} :
    (Term.anyOf (on sent t) f).Is e ↔ ∃ a, a ∈ l ∧ a.topic = t ∧ f.Is (ctx := _ :: ctx) (a.val heard, e) := by
  rw [is_anyOf, run_on h]
  simp only [Val.items, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨fun ⟨x, ⟨a, ⟨ha, ht⟩, hx⟩, hf⟩ => ⟨a, ha, ht, hx ▸ hf⟩, fun ⟨a, ha, ht, hf⟩ => ⟨_, ⟨a, ⟨ha, ht⟩, rfl⟩, hf⟩⟩

end Tazuna.Questions
