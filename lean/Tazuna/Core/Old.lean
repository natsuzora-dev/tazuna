import Tazuna.Core.Typed

/-! Where the ids of a value come from. A term makes an id only from a `Fresh`, and no term writes
one, so running a term gives no id that its context does not bring or its step does not make. -/

namespace Tazuna.Core

mutual

/-- Each id in the value was made in a step before this one, or outside. -/
def Val.old (step : Int) : Ty → Val → Bool
  | .atom .id, .id (.made m _) => m < step
  | .atom .fresh, .n m => m < step
  | .data _ cs, .con k xs => Val.oldCtor step cs k xs
  | .list a, .lst xs | .bag a, .bag xs => xs.all (Val.old step a)
  | .table k v, .tbl rows => rows.all fun e => Val.old step k e.1 && Val.old step v e.2
  | _, _ => true
  termination_by t _ => sizeOf t

def Val.oldCtor (step : Int) : Ctors → Nat → List Val → Bool
  | .nil, _, _ => true
  | .cons _ fs _, 0, xs => Val.oldFields step fs xs
  | .cons _ _ r, k + 1, xs => Val.oldCtor step r k xs
  termination_by cs _ _ => sizeOf cs

def Val.oldFields (step : Int) : Fields → List Val → Bool
  | .cons _ t r, x :: xs => Val.old step t x && Val.oldFields step r xs
  | _, _ => true
  termination_by fs _ => sizeOf fs

end

variable {n : Int}

mutual

/-- What was old before a step is old after it. -/
theorem old_mono {m : Int} (h : n ≤ m) : ∀ {t : Ty} {v : Val}, v.old n t = true → v.old m t = true
  | .atom a, v, hv => by
      cases a <;> cases v <;> try simp [Val.old]
      · rename_i i
        cases i <;> simp only [Val.old, decide_eq_true_eq] at hv ⊢; omega
      · simp only [Val.old, decide_eq_true_eq] at hv; omega
  | .data _ cs, v, hv => by
      cases v <;> simp only [Val.old] at hv ⊢; exact oldCtor_mono h hv
  | .list a, v, hv => by
      cases v <;> simp only [Val.old, List.all_eq_true] at hv ⊢; exact fun x hx => old_mono h (hv x hx)
  | .bag a, v, hv => by
      cases v <;> simp only [Val.old, List.all_eq_true] at hv ⊢; exact fun x hx => old_mono h (hv x hx)
  | .table k w, v, hv => by
      cases v <;> simp only [Val.old, List.all_eq_true, Bool.and_eq_true] at hv ⊢
      exact fun e he => ⟨old_mono h (hv e he).1, old_mono h (hv e he).2⟩

theorem oldCtor_mono {m : Int} (h : n ≤ m) : ∀ {cs : Ctors} {k : Nat} {xs : List Val},
    Val.oldCtor n cs k xs = true → Val.oldCtor m cs k xs = true
  | .nil, _, _, _ => by rw [Val.oldCtor]
  | .cons _ _ _, 0, _, hv => by rw [Val.oldCtor] at hv ⊢; exact oldFields_mono h hv
  | .cons _ _ _, _ + 1, _, hv => by rw [Val.oldCtor] at hv ⊢; exact oldCtor_mono h hv

theorem oldFields_mono {m : Int} (h : n ≤ m) : ∀ {fs : Fields} {xs : List Val},
    Val.oldFields n fs xs = true → Val.oldFields m fs xs = true
  | .nil, _, _ => by simp [Val.oldFields]
  | .cons _ _ _, [], _ => by simp [Val.oldFields]
  | .cons _ _ _, _ :: _, hv => by
      rw [Val.oldFields, Bool.and_eq_true] at hv ⊢; exact ⟨old_mono h hv.1, oldFields_mono h hv.2⟩

end

/-- Each value of a context is old. -/
def EnvOld (n : Int) : {ts : List Ty} → Env Run ts → Prop
  | [], _ => True
  | t :: _, e => Val.old n t e.1 = true ∧ EnvOld n e.2

/-- Each function gives what is old for what is old. -/
def FunsOld (n : Int) : {as : List Arg} → Funs Unit Run as → Prop
  | [], _ => True
  | a :: _, f =>
    (∀ xs : Env Run a.under, EnvHas xs → EnvOld n xs → Val.old n a.ty (f.1 () xs) = true) ∧ FunsOld n f.2

theorem EnvOld.lookup : ∀ {ctx : List Ty} {t : Ty} (x : Var ctx t) {e : Env Run ctx}, EnvOld n e →
    Val.old n t (Env.lookup x e) = true
  | _, _, .here, _, h => h.1
  | _, _, .there x, _, h => EnvOld.lookup x h.2

theorem EnvOld.append : ∀ {bs ctx : List Ty} {x : Env Run bs} {e : Env Run ctx}, EnvOld n x →
    EnvOld n e → EnvOld n (Env.append x e)
  | [], _, _, _, _, h => h
  | _ :: _, _, _, _, h, g => ⟨h.1, EnvOld.append h.2 g⟩

theorem old_list_of : ∀ {fs : Fields} {e : Env Run fs.tys}, EnvOld n e →
    Val.oldFields n fs (Run.list fs e) = true
  | .nil, _, _ => by simp [Val.oldFields]
  | .cons _ _ _, _, h => by
      rw [Run.list, Val.oldFields, Bool.and_eq_true]; exact ⟨h.1, old_list_of h.2⟩

theorem old_fill : ∀ {fs : Fields} {xs : List Val}, Val.HasFields fs xs →
    Val.oldFields n fs xs = true → EnvOld n (Run.fill fs xs)
  | .nil, _, _, _ => trivial
  | .cons _ _ _, [], h, _ => by simp [Val.HasFields] at h
  | .cons _ _ _, _ :: _, h, g => by
      rw [Val.HasFields] at h; rw [Val.oldFields, Bool.and_eq_true] at g
      exact ⟨g.1, old_fill h.2 g.2⟩

theorem oldCtor_at : ∀ {cs : Ctors} {k : Nat} {fs : Fields} {xs : List Val}, cs.at? k = some fs →
    Val.oldCtor n cs k xs = Val.oldFields n fs xs
  | .cons _ _ _, 0, _, _, h => by cases h; rw [Val.oldCtor]
  | .cons _ _ _, _ + 1, _, _, h => by rw [Val.oldCtor]; exact oldCtor_at h

/-! ## The built-ins -/

variable {k v a b : Ty}

theorem elems_old {x : Val} (h : x.old n (.list a) = true) :
    ∀ y, y ∈ x.elems → y.old n a = true := by
  cases x <;> simp_all [Val.old, Val.elems]

theorem items_old {x : Val} (h : x.old n (.bag a) = true) :
    ∀ y, y ∈ x.items → y.old n a = true := by
  cases x <;> simp_all [Val.old, Val.items]

/-- Each row is old. -/
def RowsOld (n : Int) (k v : Ty) (rows : List (Val × Val)) : Prop :=
  ∀ e, e ∈ rows → e.1.old n k = true ∧ e.2.old n v = true

theorem rows_old {x : Val} (h : x.old n (.table k v) = true) : RowsOld n k v x.rows := by
  intro e he
  cases x <;> simp only [Val.rows, List.not_mem_nil] at he
  simp only [Val.old, List.all_eq_true, Bool.and_eq_true] at h
  exact h e he

private theorem old_tbl {rows : List (Val × Val)} (h : RowsOld n k v rows) :
    (Val.tbl rows).old n (.table k v) = true := by
  simp only [Val.old, List.all_eq_true, Bool.and_eq_true]; exact h

private theorem old_lst {xs : List Val} (h : ∀ x, x ∈ xs → x.old n a = true) :
    (Val.lst xs).old n (.list a) = true := by simpa [Val.old] using h

private theorem old_bagOf {xs : List Val} (h : ∀ x, x ∈ xs → x.old n a = true) :
    (Val.bag xs).old n (.bag a) = true := by simpa [Val.old] using h

private theorem old_ok {x : Val} (h : x.old n a = true) : (Val.con 0 [x]).old n (.res a b) = true := by
  simpa [Val.old, Val.oldCtor, Val.oldFields] using h

private theorem old_err {x : Val} (h : x.old n b = true) : (Val.con 1 [x]).old n (.res a b) = true := by
  simpa [Val.old, Val.oldCtor, Val.oldFields] using h

private theorem insert_old {rows : List (Val × Val)} {key value : Val} (h : RowsOld n k v rows)
    (hk : key.old n k = true) (hv : value.old n v = true) :
    RowsOld n k v (Table.insert (Val.eqvAt k) key value rows) := fun e he => by
  rcases List.mem_cons.1 ((insert_perm ..).mem_iff.1 he) with rfl | he
  · exact ⟨hk, hv⟩
  · exact h e (List.mem_filter.1 he).1

private theorem insertAll_old : ∀ (es : List (Val × Val)) {rows : List (Val × Val)}, RowsOld n k v es →
    RowsOld n k v rows →
    RowsOld n k v (es.foldl (fun es e => Table.insert (Val.eqvAt k) e.1 e.2 es) rows)
  | [], _, _, h => h
  | e :: es, _, he, h => insertAll_old es (fun x hx => he x (by simp [hx]))
      (insert_old h (he e (by simp)).1 (he e (by simp)).2)

private theorem old_pick {wins : Int → Int → Bool} {key : Val → Int} {xs : List Val}
    (h : ∀ x, x ∈ xs → x.old n a = true) :
    (Run.ofPick (pickBy wins key xs)).old n (.res a .pickError) = true := by
  cases xs with
  | nil => exact old_err (by simp [Run.emptyV, Val.old, Val.oldCtor, Val.oldFields])
  | cons x xs =>
    simp only [pickBy]
    split
    · rename_i u hu
      refine old_ok (h u ?_)
      have : u ∈ [u] := by simp
      rw [← hu] at this
      exact (List.mem_filter.1 this).1
    · exact old_err (by simp [Run.tieV, Val.old, Val.oldCtor, Val.oldFields])

theorem bi_old : ∀ {ins : List Ty} {fns : List Arg} {out : Ty} (b : Bi ins fns out)
    {e : Env Run ins} {f : Funs Unit Run fns}, EnvHas e → EnvOld n e → FunsOld n f →
    Val.old n out (Run.bi b e f) = true := by
  intro ins fns out b e f ht he hf
  cases b
  case newId l =>
    obtain ⟨x, _⟩ := e
    have h := he.1
    have ht := ht.1
    cases x <;> simp_all [Run.bi, Val.Has, Val.old, Val.toInt]
  case listCons =>
    exact old_lst fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx; exact he.1; exact elems_old he.2.1 x hx
  case listMap =>
    exact old_lst fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hf.1 _ ⟨elems_has ht.1 y hy, trivial⟩ ⟨elems_old he.1 y hy, trivial⟩
  case tableFromList k v hk =>
    have hp := elems_has ht.1
    simp only [Run.bi]
    rw [fromList_eq hp]
    refine old_tbl (insertAll_old _ (fun e hm => ?_) nofun)
    obtain ⟨p, hin, rfl⟩ := List.mem_map.1 hm
    have hn := elems_old he.1 p hin
    obtain ⟨x, y, rfl, _⟩ := has_pair (hp p hin)
    simpa [Val.old, Val.oldCtor, Val.oldFields, rowOf] using hn
  case tableInsert => exact old_tbl (insert_old (rows_old he.1) he.2.1 he.2.2.1)
  case tableDelete => exact old_tbl fun e hm => rows_old he.1 e (List.mem_filter.1 hm).1
  case tableGet =>
    simp only [Run.bi]
    split
    · rename_i u hu
      obtain ⟨e, hm, _, rfl⟩ := table_get_mem hu
      exact old_ok (rows_old he.1 e hm).2
    · exact old_err (by simp [Run.nilV, Val.old, Val.oldCtor, Val.oldFields])
  case tableMerge => exact old_tbl (insertAll_old _ (rows_old he.2.1) (rows_old he.1))
  case tableKeys =>
    exact old_bagOf fun x hx => by
      obtain ⟨e, hm, rfl⟩ := List.mem_map.1 hx; exact (rows_old he.1 e hm).1
  case tableValues =>
    exact old_bagOf fun x hx => by
      obtain ⟨e, hm, rfl⟩ := List.mem_map.1 hx; exact (rows_old he.1 e hm).2
  case tableFilter => exact old_tbl fun e hm => rows_old he.1 e (List.mem_filter.1 hm).1
  case tableMapValues =>
    refine old_tbl fun e hm => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
    have h := rows_old he.1 u hu
    have g := rows_has ht.1
    exact ⟨h.1, hf.1 _ ⟨g.key u hu, g.value u hu, trivial⟩ ⟨h.1, h.2, trivial⟩⟩
  case bagFromList => exact old_bagOf (elems_old he.1)
  case bagInsert =>
    exact old_bagOf fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx; exact he.2.1; exact items_old he.1 x hx
  case bagAppend =>
    exact old_bagOf fun x hx => by
      rcases List.mem_append.1 hx with hx | hx; exact items_old he.1 x hx; exact items_old he.2.1 x hx
  case bagFilter => exact old_bagOf fun x hx => items_old he.1 x (List.mem_filter.1 hx).1
  case bagMap =>
    exact old_bagOf fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hf.1 _ ⟨items_has ht.1 y hy, trivial⟩ ⟨items_old he.1 y hy, trivial⟩
  case bagMinBy => exact old_pick (items_old he.1)
  case bagMaxBy => exact old_pick (items_old he.1)
  all_goals simp [Run.bi, Val.old]

/-! ## Terms -/

mutual

/-- **A term makes no id of its own**: what it gives is as old as its context, the step's `Fresh`
included. -/
theorem run_old : ∀ {ctx : List Ty} {t : Ty} (x : Term ctx t) {e : Env Run ctx}, EnvHas e →
    EnvOld n e → Val.old n t (eval x () e) = true
  | _, _, .var x, _, _, h => h.lookup x
  | _, _, .int _, _, _, _ | _, _, .bool _, _, _, _ | _, _, .str _, _, _, _ => by
      simp [eval, Domain.int, Domain.bool, Domain.str, Val.old]
  | _, _, .bi b args fs, _, g, h => by
      rw [eval]; exact bi_old b (args_has args g) (args_old args g h) (lams_old fs g h)
  | _, _, .con k hk args, _, g, h => by
      rw [eval]
      simp only [Domain.con, Val.old]
      rw [oldCtor_at hk]; exact old_list_of (args_old args g h)
  | _, _, .case scr bs, e, g, h => by
      have ho := run_old scr g h
      rw [eval]
      obtain ⟨k, xs, hx, hv⟩ := has_data (run_has scr g)
      obtain ⟨fs, hk⟩ := at?_of_lt (hasCtors_lt hv)
      rw [hx] at ho ⊢
      rw [run_case hk]
      have hv := (hasCtors_at hk).1 hv
      rw [Val.old, oldCtor_at hk] at ho
      exact arm_old bs g h hk (has_fill hv) (old_fill hv ho)
  | _, _, .ite c a b, _, g, h => by
      rw [eval]
      simp only [Domain.ite]
      split
      · exact run_old a g h
      · exact run_old b g h
  | _, _, .let_ x b, _, g, h => by rw [eval]; exact run_old b ⟨run_has x g, g⟩ ⟨run_old x g h, h⟩

theorem args_old : ∀ {ctx ts : List Ty} (xs : Terms ctx ts) {e : Env Run ctx}, EnvHas e →
    EnvOld n e → EnvOld n (evalArgs xs () e)
  | _, _, .nil, _, _, _ => trivial
  | _, _, .cons x xs, _, g, h => by rw [evalArgs]; exact ⟨run_old x g h, args_old xs g h⟩

theorem arm_old : ∀ {ctx : List Ty} {cs : Ctors} {t : Ty} (bs : Branches ctx cs t)
    {e : Env Run ctx}, EnvHas e → EnvOld n e → ∀ {k : Nat} {fs : Fields} (hk : cs.at? k = some fs)
    {xs : Env Run fs.tys}, EnvHas xs → EnvOld n xs → Val.old n t (evalArm bs () e k hk xs) = true
  | _, _, _, .cons b _, _, g, h, 0, _, rfl, _, gx, hx => by
      rw [evalArm, Env.appendFields_eq]; exact run_old b (gx.append g) (hx.append h)
  | _, _, _, .cons _ bs, _, g, h, _ + 1, _, hk, _, gx, hx => by
      rw [evalArm]; exact arm_old bs g h hk gx hx

theorem lams_old : ∀ {ctx : List Ty} {as : List Arg} (fs : Lams ctx as) {e : Env Run ctx},
    EnvHas e → EnvOld n e → FunsOld n (evalLams fs e)
  | _, _, .nil, _, _, _ => trivial
  | _, _, .cons f fs, _, g, h => by
      rw [evalLams]; exact ⟨fun _ gx hx => run_old f (gx.append g) (hx.append h), lams_old fs g h⟩

end

end Tazuna.Core
