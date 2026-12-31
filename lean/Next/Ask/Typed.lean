import Next.Ask.Laid

/-! Running a typed term on values of its context gives a value of its type. Two keys of a table are
then never equal, which is what makes a key's row one row. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

/-! ## Keys -/

/-- Two keys are equal where they are one value to the solver. -/
theorem eqvAt_key {k : Ty} {a b : Val} (hk : k.simple = true) (ha : Val.Has k a)
    (hb : Val.Has k b) : Val.eqvAt k a b = true ↔ toSVal k a = toSVal k b := by
  rw [eqv_toSVal hk ha hb, SVal.eqv_iff]

theorem eqvAt_key_false {k : Ty} {a b : Val} (hk : k.simple = true) (ha : Val.Has k a)
    (hb : Val.Has k b) : Val.eqvAt k a b = false ↔ toSVal k a ≠ toSVal k b := by
  rw [← Bool.not_eq_true, eqvAt_key hk ha hb]

/-- What each row's key is to the solver. -/
def keysOf (k : Ty) (rows : List (Val × Val)) : List SVal := rows.map fun e => toSVal k e.1

/-- A table's rows, with its keys told apart by what they are to the solver. -/
structure Rows (k v : Ty) (rows : List (Val × Val)) : Prop where
  key : ∀ e, e ∈ rows → Val.Has k e.1
  value : ∀ e, e ∈ rows → Val.Has v e.2
  nodup : (keysOf k rows).Nodup

theorem rows_iff {k v : Ty} {rows : List (Val × Val)} (hk : k.simple = true) :
    Val.Has (.table k v) (.tbl rows) ↔ Rows k v rows := by
  have pair : (∀ e, e ∈ rows → Val.Has k e.1) →
      ((keysOf k rows).Nodup ↔ rows.Pairwise fun a b => Val.eqvAt k a.1 b.1 = false) := fun h => by
    unfold keysOf List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.iff_of_mem fun ha hb => (eqvAt_key_false hk (h _ ha) (h _ hb)).symm
  rw [Val.Has]
  exact ⟨fun ⟨_, h, hp⟩ => ⟨fun e he => (h e he).1, fun e he => (h e he).2,
      (pair fun e he => (h e he).1).2 hp⟩,
    fun h => ⟨hk, fun e he => ⟨h.key e he, h.value e he⟩, (pair h.key).1 h.nodup⟩⟩

theorem has_rows {k v : Ty} {rows : List (Val × Val)} (h : Val.Has (.table k v) (.tbl rows)) :
    k.simple = true ∧ Rows k v rows :=
  have hk := (has_table h).1
  ⟨hk, (rows_iff hk).1 h⟩

theorem Rows.perm {k v : Ty} {rows rows' : List (Val × Val)} (h : Rows k v rows)
    (hp : rows.Perm rows') : Rows k v rows' :=
  ⟨fun e he => h.key e (hp.mem_iff.2 he), fun e he => h.value e (hp.mem_iff.2 he),
    (hp.map _).nodup_iff.1 h.nodup⟩

theorem Rows.sublist {k v : Ty} {rows rows' : List (Val × Val)} (h : Rows k v rows)
    (hs : rows'.Sublist rows) : Rows k v rows' :=
  ⟨fun e he => h.key e (hs.subset he), fun e he => h.value e (hs.subset he),
    h.nodup.sublist (hs.map _)⟩

theorem place_perm (row : Val × Val) : ∀ rows, (Table.place row rows).Perm (row :: rows)
  | [] => .refl _
  | e :: es => by
      rw [Table.place]
      split
      · exact .refl _
      · exact ((place_perm row es).cons e).trans (.swap ..)

theorem insert_perm (eqK : Val → Val → Bool) (key value : Val) (rows : List (Val × Val)) :
    (Table.insert eqK key value rows).Perm ((key, value) :: Table.delete eqK key rows) :=
  place_perm _ _

theorem Rows.delete {k v : Ty} {rows : List (Val × Val)} (h : Rows k v rows) (key : Val) :
    Rows k v (Table.delete (Val.eqvAt k) key rows) := h.sublist List.filter_sublist

theorem mem_delete {k v : Ty} {rows : List (Val × Val)} {key : Val} (hk : k.simple = true)
    (h : Rows k v rows) (hx : Val.Has k key) {e : Val × Val} :
    e ∈ Table.delete (Val.eqvAt k) key rows ↔ e ∈ rows ∧ toSVal k e.1 ≠ toSVal k key := by
  unfold Table.delete
  rw [List.mem_filter]
  refine and_congr_right fun he => ?_
  rw [Bool.not_eq_true', eqvAt_key_false hk hx (h.key e he), ne_comm]

theorem mem_insert {k v : Ty} {rows : List (Val × Val)} {key value : Val} (hk : k.simple = true)
    (h : Rows k v rows) (hx : Val.Has k key) {e : Val × Val} :
    e ∈ Table.insert (Val.eqvAt k) key value rows ↔
      e = (key, value) ∨ (e ∈ rows ∧ toSVal k e.1 ≠ toSVal k key) := by
  rw [(insert_perm ..).mem_iff, List.mem_cons, mem_delete hk h hx]

theorem Rows.insert {k v : Ty} {rows : List (Val × Val)} {key value : Val} (hk : k.simple = true)
    (h : Rows k v rows) (hx : Val.Has k key) (hv : Val.Has v value) :
    Rows k v (Table.insert (Val.eqvAt k) key value rows) := by
  have hd := h.delete key
  refine Rows.perm ⟨?_, ?_, ?_⟩ (insert_perm ..).symm
  · exact fun e he => by rcases List.mem_cons.1 he with rfl | he; exact hx; exact hd.key e he
  · exact fun e he => by rcases List.mem_cons.1 he with rfl | he; exact hv; exact hd.value e he
  · refine List.nodup_cons.2 ⟨fun hm => ?_, hd.nodup⟩
    obtain ⟨e, he, hs⟩ := List.mem_map.1 hm
    exact ((mem_delete hk h hx).1 he).2 hs

/-- Rows put in one after the other. -/
theorem Rows.insertAll {k v : Ty} (hk : k.simple = true) : ∀ (es : List (Val × Val))
    {rows : List (Val × Val)}, (∀ e, e ∈ es → Val.Has k e.1 ∧ Val.Has v e.2) → Rows k v rows →
    Rows k v (es.foldl (fun es e => Table.insert (Val.eqvAt k) e.1 e.2 es) rows)
  | [], _, _, h => h
  | e :: es, _, he, h => Rows.insertAll hk es (fun x hx => he x (by simp [hx]))
      (h.insert hk (he e (by simp)).1 (he e (by simp)).2)

/-! ## Pairs -/

theorem has_pair {a b : Ty} {v : Val} (h : Val.Has (.pair a b) v) :
    ∃ x y, v = .con 0 [x, y] ∧ Val.Has a x ∧ Val.Has b y := by
  obtain ⟨k, xs, rfl, hc⟩ := has_data h
  match k, xs, hc with
  | 0, [x, y], h => exact ⟨x, y, rfl, by simpa [Val.HasCtors, Val.HasFields] using h⟩
  | 0, [], h | 0, [_], h | 0, _ :: _ :: _ :: _, h | _ + 1, _, h =>
    simp [Val.HasCtors, Val.HasFields] at h

/-- The row a pair of a list makes. -/
def rowOf : Val → Val × Val
  | .con _ [x, y] => (x, y)
  | v => (v, v)

/-- `table.from_list` puts in the rows its pairs make. -/
theorem fromList_eq {k v : Ty} : ∀ {ps : List Val} {rows : List (Val × Val)},
    (∀ p, p ∈ ps → Val.Has (.pair k v) p) →
    ps.foldl (Table.insertPair (Val.eqvAt k)) rows =
    (ps.map rowOf).foldl (fun es e => Table.insert (Val.eqvAt k) e.1 e.2 es) rows
  | [], _, _ => rfl
  | p :: ps, _, h => by
      obtain ⟨x, y, rfl, _⟩ := has_pair (h p (by simp))
      exact fromList_eq (ps := ps) fun p hp => h p (by simp [hp])

theorem has_rowOf {k v : Ty} {ps : List Val} (h : ∀ p, p ∈ ps → Val.Has (.pair k v) p) :
    ∀ e, e ∈ ps.map rowOf → Val.Has k e.1 ∧ Val.Has v e.2 := fun e he => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  obtain ⟨x, y, rfl, hxy⟩ := has_pair (h p hp)
  exact hxy

/-! ## Values of a context -/

/-- Each value is one of its type. -/
def EnvHas : {ts : List Ty} → Env Run ts → Prop
  | [], _ => True
  | t :: _, e => Val.Has t e.1 ∧ EnvHas e.2

/-- Each function gives a value of its type at values of its arguments' types. -/
def FunsHas : {as : List Arg} → Funs Unit Run as → Prop
  | [], _ => True
  | a :: _, f => (∀ xs : Env Run a.under, EnvHas xs → Val.Has a.ty (f.1 () xs)) ∧ FunsHas f.2

theorem EnvHas.lookup : ∀ {ctx : List Ty} {t : Ty} (x : Var ctx t) {e : Env Run ctx}, EnvHas e →
    Val.Has t (Env.lookup x e)
  | _, _, .here, _, h => h.1
  | _, _, .there x, _, h => EnvHas.lookup x h.2

theorem EnvHas.append : ∀ {bs ctx : List Ty} {x : Env Run bs} {e : Env Run ctx}, EnvHas x →
    EnvHas e → EnvHas (Env.append x e)
  | [], _, _, _, _, h => h
  | _ :: _, _, _, _, h, g => ⟨h.1, EnvHas.append h.2 g⟩

theorem has_list_of : ∀ {fs : Fields} {e : Env Run fs.tys}, EnvHas e →
    Val.HasFields fs (Run.list fs e)
  | .nil, _, _ => by simp [Run.list, Val.HasFields]
  | .cons _ _ _, _, h => by rw [Run.list, Val.HasFields]; exact ⟨h.1, has_list_of h.2⟩

theorem has_fill : ∀ {fs : Fields} {xs : List Val}, Val.HasFields fs xs →
    EnvHas (Run.fill fs xs)
  | .nil, _, _ => trivial
  | .cons _ _ _, [], h => by simp [Val.HasFields] at h
  | .cons _ _ _, _ :: _, h => by rw [Val.HasFields] at h; exact ⟨h.1, has_fill h.2⟩

theorem hasCtors_at : ∀ {cs : Ctors} {k : Nat} {fs : Fields} {xs : List Val}, cs.at? k = some fs →
    (Val.HasCtors cs k xs ↔ Val.HasFields fs xs)
  | .cons _ _ _, 0, _, _, h => by cases h; rw [Val.HasCtors]
  | .cons _ _ _, _ + 1, _, _, h => by rw [Val.HasCtors]; exact hasCtors_at h

theorem at?_of_lt : ∀ {cs : Ctors} {k : Nat}, k < cs.count → ∃ fs, cs.at? k = some fs
  | .cons _ fs _, 0, _ => ⟨fs, rfl⟩
  | .cons _ _ r, k + 1, h => at?_of_lt (cs := r) (k := k) (by simpa [Ctors.count] using h)

/-! ## The built-ins -/

variable {k v a b : Ty}

private theorem elems_has {x : Val} (h : Val.Has (.list a) x) : ∀ y, y ∈ x.elems → Val.Has a y := by
  cases x <;> first | exact has_list h | simp [Val.Has] at h

private theorem items_has {x : Val} (h : Val.Has (.bag a) x) : ∀ y, y ∈ x.items → Val.Has a y := by
  cases x <;> first | exact has_bag h | simp [Val.Has] at h

private theorem rows_has (hk : k.simple = true) {x : Val} (h : Val.Has (.table k v) x) :
    Rows k v x.rows := by
  cases x <;> first | exact (rows_iff hk).1 h | simp [Val.Has] at h

private theorem has_lst {xs : List Val} (h : ∀ x, x ∈ xs → Val.Has a x) :
    Val.Has (.list a) (.lst xs) := by simpa [Val.Has] using h

private theorem has_bagOf {xs : List Val} (h : ∀ x, x ∈ xs → Val.Has a x) :
    Val.Has (.bag a) (.bag xs) := by simpa [Val.Has] using h

private theorem has_ok {x : Val} (h : Val.Has a x) : Val.Has (.res a b) (.con 0 [x]) := by
  simpa [Val.Has, Val.HasCtors, Val.HasFields] using h

private theorem has_err {x : Val} (h : Val.Has b x) : Val.Has (.res a b) (.con 1 [x]) := by
  simpa [Val.Has, Val.HasCtors, Val.HasFields] using h

theorem table_get_mem {eqK : Val → Val → Bool} {key u : Val} : ∀ {rows : List (Val × Val)},
    Table.get eqK key rows = some u → ∃ e, e ∈ rows ∧ eqK key e.1 = true ∧ e.2 = u
  | [], h => by simp [Table.get] at h
  | e :: es, h => by
      rw [Table.get] at h
      split at h
      · rename_i hk; exact ⟨e, by simp, hk, by simpa using h⟩
      · obtain ⟨e', he, h⟩ := table_get_mem h; exact ⟨e', by simp [he], h⟩

theorem has_pick {wins : Int → Int → Bool} {key : Val → Int} {xs : List Val}
    (h : ∀ x, x ∈ xs → Val.Has a x) :
    Val.Has (.res a .pickError) (Run.ofPick (pickBy wins key xs)) := by
  cases xs with
  | nil => exact has_err (by simp [Run.emptyV, Val.Has, Val.HasCtors, Val.HasFields])
  | cons x xs =>
    simp only [pickBy]
    split
    · rename_i u hu
      refine has_ok (h u ?_)
      have : u ∈ [u] := by simp
      rw [← hu] at this
      exact (List.mem_filter.1 this).1
    · exact has_err (by simp [Run.tieV, Val.Has, Val.HasCtors, Val.HasFields])

theorem bi_has : ∀ {ins : List Ty} {fns : List Arg} {out : Ty} (b : Bi ins fns out)
    {e : Env Run ins} {f : Funs Unit Run fns}, EnvHas e → FunsHas f →
    Val.Has out (Run.bi b e f) := by
  intro ins fns out b e f he hf
  cases b
  case listNil => exact has_lst nofun
  case listCons =>
   exact has_lst fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx; exact he.1; exact elems_has he.2.1 x hx
  case listMap =>
   exact has_lst fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hf.1 _ ⟨elems_has he.1 y hy, trivial⟩
  case tableNew k v hk => exact (rows_iff hk).2 ⟨nofun, nofun, List.nodup_nil⟩
  case tableFromList k v hk =>
    simp only [Run.bi]
    have := fromList_eq (k := k) (v := v) (rows := []) (elems_has he.1)
    exact this ▸ (rows_iff hk).2 (.insertAll hk _ (has_rowOf (elems_has he.1))
      ⟨nofun, nofun, List.nodup_nil⟩)
  case tableInsert k v hk =>
    exact (rows_iff hk).2 ((rows_has hk he.1).insert hk he.2.1 he.2.2.1)
  case tableDelete k v hk => exact (rows_iff hk).2 ((rows_has hk he.1).delete _)
  case tableGet k v hk =>
    simp only [Run.bi]
    split
    · rename_i u hu
      obtain ⟨e, hm, _, rfl⟩ := table_get_mem hu
      exact has_ok ((rows_has hk he.1).value e hm)
    · exact has_err (by simp [Run.nilV, Val.Has, Val.HasCtors, Val.HasFields])
  case tableMerge k v hk =>
    have h := rows_has hk he.2.1
    exact (rows_iff hk).2 (.insertAll hk _ (fun e hm => ⟨h.key e hm, h.value e hm⟩)
      (rows_has hk he.1))
  case tableKeys k v hk =>
   exact has_bagOf fun x hx => by
    obtain ⟨e, hm, rfl⟩ := List.mem_map.1 hx; exact (rows_has hk he.1).key e hm
  case tableValues k v hk =>
   exact has_bagOf fun x hx => by
    obtain ⟨e, hm, rfl⟩ := List.mem_map.1 hx; exact (rows_has hk he.1).value e hm
  case tableFilter k v hk =>
    exact (rows_iff hk).2 ((rows_has hk he.1).sublist List.filter_sublist)
  case tableMapValues k v u hk =>
    have h := rows_has hk he.1
    refine (rows_iff hk).2 ⟨fun e hm => ?_, fun e hm => ?_, ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm; exact h.key u hu
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
      exact hf.1 _ ⟨h.key u hu, h.value u hu, trivial⟩
    · have := h.nodup
      simpa only [keysOf, List.map_map, Function.comp_def] using this
  case bagFromList => exact has_bagOf (elems_has he.1)
  case bagInsert =>
   exact has_bagOf fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx; exact he.2.1; exact items_has he.1 x hx
  case bagFilter => exact has_bagOf fun x hx => items_has he.1 x (List.mem_filter.1 hx).1
  case bagMap =>
   exact has_bagOf fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hf.1 _ ⟨items_has he.1 y hy, trivial⟩
  case bagMinBy => exact has_pick (items_has he.1)
  case bagMaxBy => exact has_pick (items_has he.1)
  all_goals simp [Run.bi, Val.Has]

/-! ## Terms -/

theorem run_case {dn : String} {cs : Ctors} {t : Ty} {k : Nat} {xs : List Val} {fs : Fields}
    (h : cs.at? k = some fs) (arms : Arms Run cs t) :
    Domain.case (name := dn) (V := Run) (.con k xs) arms = arms k h (Run.fill fs xs) := by
  simp only [Domain.case]
  split
  · rename_i fs' h'
    cases h.symm.trans h'; rfl
  · rename_i h'; cases h.symm.trans h'

mutual

/-- **A typed term gives a value of its type.** -/
theorem run_has : ∀ {ctx : List Ty} {t : Ty} (x : Term ctx t) {e : Env Run ctx}, EnvHas e →
    Val.Has t (eval x () e)
  | _, _, .var x, _, h => h.lookup x
  | _, _, .int _, _, _ | _, _, .bool _, _, _ | _, _, .str _, _, _ => by
      simp [eval, Domain.int, Domain.bool, Domain.str, Val.Has]
  | _, _, .bi b args fs, _, h => by
      rw [eval]; exact bi_has b (args_has args h) (lams_has fs h)
  | _, _, .con k hk args, _, h => by
      rw [eval]
      simp only [Domain.con, Val.Has]
      exact (hasCtors_at hk).2 (has_list_of (args_has args h))
  | _, _, .case scr bs, e, h => by
      have hs := run_has scr h
      rw [eval]
      obtain ⟨k, xs, hx, hv⟩ := has_data hs
      obtain ⟨fs, hk⟩ := at?_of_lt (hasCtors_lt hv)
      rw [hx, run_case hk]
      exact arm_has bs h hk (has_fill ((hasCtors_at hk).1 hv))
  | _, _, .ite c a b, _, h => by
      rw [eval]
      simp only [Domain.ite]
      split
      · exact run_has a h
      · exact run_has b h
  | _, _, .let_ x b, _, h => by rw [eval]; exact run_has b ⟨run_has x h, h⟩

theorem args_has : ∀ {ctx ts : List Ty} (xs : Terms ctx ts) {e : Env Run ctx}, EnvHas e →
    EnvHas (evalArgs xs () e)
  | _, _, .nil, _, _ => trivial
  | _, _, .cons x xs, _, h => by rw [evalArgs]; exact ⟨run_has x h, args_has xs h⟩

theorem arm_has : ∀ {ctx : List Ty} {cs : Ctors} {t : Ty} (bs : Branches ctx cs t)
    {e : Env Run ctx}, EnvHas e → ∀ {k : Nat} {fs : Fields} (hk : cs.at? k = some fs)
    {xs : Env Run fs.tys}, EnvHas xs → Val.Has t (evalArm bs () e k hk xs)
  | _, _, _, .cons b _, _, h, 0, _, rfl, _, hx => by
      rw [evalArm, Env.appendFields_eq]; exact run_has b (hx.append h)
  | _, _, _, .cons _ bs, _, h, _ + 1, _, hk, _, hx => by
      rw [evalArm]; exact arm_has bs h hk hx

theorem lams_has : ∀ {ctx : List Ty} {as : List Arg} (fs : Lams ctx as) {e : Env Run ctx},
    EnvHas e → FunsHas (evalLams fs e)
  | _, _, .nil, _, _ => trivial
  | _, _, .cons f fs, _, h => by
      rw [evalLams]; exact ⟨fun _ hx => run_has f (hx.append h), lams_has fs h⟩

end

end Tazuna.Ask
