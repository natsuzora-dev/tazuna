import Next.Ask.Pick

/-! What a table answers for each key, asked and run. Each built-in that makes a table is followed
through `rowAt`, the row a key names: that is what a shape of a table is a formula of. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

variable {I : Interp} {w : World} {k v : Ty} {R : Reads v} {rows : List (Val × Val)}

/-- `RelTable` said of the row a key names. -/
def RelRow (I : Interp) (R : Reads v) (w : World) (row : Option (Val × Val)) (has : Exp)
    (at_ : Shape v) : Prop :=
  match row with
  | some e => Den I w has (.tf true) ∧ R w e.2 at_
  | none => Den I w has (.tf false)

theorem relTable_iff {has : Nat → Exp → Exp} {at_ : Nat → Exp → Shape v} (h : Rows k v rows) :
    RelTable I R k w rows has at_ ↔ ∀ w' x sv, w ≤ w' → Den I w' x sv →
      RelRow I R w' (rowAt k rows sv) (has w'.d x) (at_ w'.d x) := by
  refine forall_congr' fun w' => forall_congr' fun x => forall_congr' fun sv => forall_congr'
    fun _ => forall_congr' fun _ => ?_
  constructor
  · rintro (⟨e, he, rfl, hh, hr⟩ | ⟨hn, hh⟩)
    · rw [rowAt_some h he]; exact ⟨hh, hr⟩
    · rw [rowAt_none hn]; exact hh
  · intro hr
    cases hf : rowAt k rows sv with
    | some e =>
      rw [hf] at hr
      obtain ⟨he, hk⟩ := mem_of_rowAt hf
      exact .inl ⟨e, he, hk, hr⟩
    | none =>
      rw [hf] at hr
      exact .inr ⟨fun e he hk => by simpa [hk] using List.find?_eq_none.1 hf e he, hr⟩

/-! ## Making tables -/

theorem relTable_empty : RelTable I R k w [] (fun _ _ => .bool false) (fun _ _ => junkOf v) :=
  fun _ _ _ _ _ => .inr ⟨nofun, den_bool _⟩

theorem rowAt_insert {key value : Val} (hk : k.simple = true) (h : Rows k v rows)
    (hx : Val.Has k key) (hv : Val.Has v value) (sv : SVal) :
    rowAt k (Table.insert (Val.eqvAt k) key value rows) sv =
      if sv = toSVal k key then some (key, value) else rowAt k rows sv := by
  have hi := h.insert hk hx hv
  split
  · rename_i he
    rw [he]
    exact rowAt_some hi (e := (key, value)) ((mem_insert hk h hx).2 (.inl rfl))
  · rename_i he
    cases hf : rowAt k rows sv with
    | some e =>
      obtain ⟨hm, rfl⟩ := mem_of_rowAt hf
      exact rowAt_some hi ((mem_insert hk h hx).2 (.inr ⟨hm, he⟩))
    | none =>
      refine rowAt_none fun e hm hs => ?_
      rcases (mem_insert hk h hx).1 hm with rfl | ⟨hm, _⟩
      · exact he hs.symm
      · rw [← hs, rowAt_some h hm] at hf; simp at hf

theorem rowAt_delete {key : Val} (hk : k.simple = true) (h : Rows k v rows) (hx : Val.Has k key)
    (sv : SVal) : rowAt k (Table.delete (Val.eqvAt k) key rows) sv =
      if sv = toSVal k key then none else rowAt k rows sv := by
  split
  · rename_i he
    exact rowAt_none fun e hm hs => ((mem_delete hk h hx).1 hm).2 (hs.trans he)
  · rename_i he
    cases hf : rowAt k rows sv with
    | some e =>
      obtain ⟨hm, rfl⟩ := mem_of_rowAt hf
      exact rowAt_some (h.delete key) ((mem_delete hk h hx).2 ⟨hm, he⟩)
    | none =>
      refine rowAt_none fun e hm hs => ?_
      rw [← hs, rowAt_some h ((mem_delete hk h hx).1 hm).1] at hf; simp at hf

/-- Of rows put in one after the other the last one of a key stays. -/
theorem rowAt_insertAll (hk : k.simple = true) (sv : SVal) : ∀ (es : List (Val × Val))
    {rows : List (Val × Val)}, (∀ e, e ∈ es → Val.Has k e.1 ∧ Val.Has v e.2) → Rows k v rows →
    rowAt k (es.foldl (fun es e => Table.insert (Val.eqvAt k) e.1 e.2 es) rows) sv =
      (rowAt k es.reverse sv).or (rowAt k rows sv)
  | [], _, _, _ => rfl
  | e :: es, rows, he, h => by
      have hx := he e (by simp)
      rw [List.foldl_cons, rowAt_insertAll hk sv es (fun x hx => he x (by simp [hx]))
        (h.insert hk hx.1 hx.2), rowAt_insert hk h hx.1 hx.2]
      unfold rowAt
      rw [List.reverse_cons, List.find?_append, Option.or_assoc]
      congr 1
      by_cases hs : sv = toSVal k e.1
      · simp [hs]
      · have hs' : ¬ toSVal k e.1 = sv := fun h => hs h.symm
        simp [hs, hs']

theorem rel_insertS {w : World} {key : Exp} {kv value : Val} {val : Shape v}
    {has : Nat → Exp → Exp} {at_ : Nat → Exp → Shape v} (hk : k.simple = true) (h : Rows k v rows)
    (hx : Val.Has k kv) (hv : Val.Has v value) (hkey : Den I w key (toSVal k kv))
    (hval : Rel I v w value val) (hr : RelTable I (Rel I v) k w rows has at_) :
    RelTable I (Rel I v) k w (Table.insert (Val.eqvAt k) kv value rows)
      (fun n x => Exp.orS (Exp.eq x key) (has n x))
      (fun n x => Shape.merge (Exp.eq x key) val (at_ n x)) := by
  refine (relTable_iff (h.insert hk hx hv)).2 fun w' x sv hw hd => ?_
  have hr := (relTable_iff h).1 hr w' x sv hw hd
  have he := den_eq (r := decide (sv = toSVal k kv)) hd (hkey.mono hw) decide_eq_true_iff
  rw [rowAt_insert hk h hx hv]
  split
  · rename_i hs
    rw [decide_eq_true hs] at he
    exact ⟨den_orS (y := false) he nofun, Rel.merge hv he (fun _ => hval.mono hw) nofun⟩
  · rename_i hs
    rw [decide_eq_false hs] at he
    cases hf : rowAt k rows sv with
    | some e =>
      rw [hf] at hr
      exact ⟨den_orS he fun _ => hr.1,
        Rel.merge (h.value e (mem_of_rowAt hf).1) he nofun fun _ => hr.2⟩
    | none => rw [hf] at hr; exact den_orS he fun _ => hr

theorem rel_deleteS {key : Exp} {kv : Val} {has : Nat → Exp → Exp} {at_ : Nat → Exp → Shape v}
    (hk : k.simple = true) (h : Rows k v rows) (hx : Val.Has k kv)
    (hkey : Den I w key (toSVal k kv)) (hr : RelTable I R k w rows has at_) :
    RelTable I R k w (Table.delete (Val.eqvAt k) kv rows)
      (fun n x => Exp.andS (Exp.negS (Exp.eq x key)) (has n x)) at_ := by
  refine (relTable_iff (h.delete kv)).2 fun w' x sv hw hd => ?_
  have hr := (relTable_iff h).1 hr w' x sv hw hd
  have he := den_negS (den_eq (r := decide (sv = toSVal k kv)) hd (hkey.mono hw)
    decide_eq_true_iff)
  rw [rowAt_delete hk h hx]
  split
  · rename_i hs
    rw [decide_eq_true hs] at he
    exact den_andS (y := false) he nofun
  · rename_i hs
    rw [decide_eq_false hs] at he
    cases hf : rowAt k rows sv with
    | some e => rw [hf] at hr; exact ⟨den_andS he fun _ => hr.1, hr.2⟩
    | none => rw [hf] at hr; exact den_andS he fun _ => hr

theorem rowAt_reverse (h : Rows k v rows) (sv : SVal) :
    rowAt k rows.reverse sv = rowAt k rows sv := by
  cases hf : rowAt k rows sv with
  | some e =>
    obtain ⟨hm, rfl⟩ := mem_of_rowAt hf
    exact rowAt_some (h.perm (List.reverse_perm rows).symm) (List.mem_reverse.2 hm)
  | none =>
    refine rowAt_none fun e hm hs => ?_
    rw [← hs, rowAt_some h (List.mem_reverse.1 hm)] at hf; simp at hf

theorem rel_mergeS {rows' : List (Val × Val)} {h₁ h₂ : Nat → Exp → Exp}
    {a₁ a₂ : Nat → Exp → Shape v} (hk : k.simple = true) (h : Rows k v rows) (h' : Rows k v rows')
    (r₁ : RelTable I (Rel I v) k w rows h₁ a₁) (r₂ : RelTable I (Rel I v) k w rows' h₂ a₂) :
    RelTable I (Rel I v) k w
      (rows'.foldl (fun es e => Table.insert (Val.eqvAt k) e.1 e.2 es) rows)
      (fun n x => Exp.orS (h₁ n x) (h₂ n x))
      (fun n x => Shape.merge (h₂ n x) (a₂ n x) (a₁ n x)) := by
  have hall : ∀ e, e ∈ rows' → Val.Has k e.1 ∧ Val.Has v e.2 :=
    fun e he => ⟨h'.key e he, h'.value e he⟩
  refine (relTable_iff (.insertAll hk _ hall h)).2 fun w' x sv hw hd => ?_
  have r₁ := (relTable_iff h).1 r₁ w' x sv hw hd
  have r₂ := (relTable_iff h').1 r₂ w' x sv hw hd
  rw [rowAt_insertAll hk sv _ hall h, rowAt_reverse h']
  cases hf : rowAt k rows sv with
  | some e =>
    rw [hf] at r₁
    cases hf' : rowAt k rows' sv with
    | some g =>
      rw [hf'] at r₂
      exact ⟨den_orS (y := true) r₁.1 nofun,
        Rel.merge (h'.value g (mem_of_rowAt hf').1) r₂.1 (fun _ => r₂.2) nofun⟩
    | none =>
      rw [hf'] at r₂
      exact ⟨den_orS (y := true) r₁.1 nofun,
        Rel.merge (h.value e (mem_of_rowAt hf).1) r₂ nofun fun _ => r₁.2⟩
  | none =>
    rw [hf] at r₁
    cases hf' : rowAt k rows' sv with
    | some g =>
      rw [hf'] at r₂
      exact ⟨den_orS r₁ fun _ => r₂.1,
        Rel.merge (h'.value g (mem_of_rowAt hf').1) r₂.1 (fun _ => r₂.2) nofun⟩
    | none => rw [hf'] at r₂; exact den_orS r₁ fun _ => r₂

theorem rel_filterS {q : Val × Val → Bool} {has f : Nat → Exp → Exp} {at_ : Nat → Exp → Shape v}
    (h : Rows k v rows) (hr : RelTable I R k w rows has at_)
    (hf : ∀ w' x e, w ≤ w' → e ∈ rows → Den I w' x (toSVal k e.1) → R w' e.2 (at_ w'.d x) →
      Den I w' (f w'.d x) (.tf (q e))) :
    RelTable I R k w (rows.filter q) (fun n x => Exp.andS (has n x) (f n x)) at_ := by
  intro w' x sv hw hd
  rcases hr w' x sv hw hd with ⟨e, he, rfl, hh, hr⟩ | ⟨hn, hh⟩
  · have := den_andS hh fun _ => hf w' x e hw he hd hr
    rw [Bool.true_and] at this
    cases hq : q e
    · rw [hq] at this
      refine .inr ⟨fun g hg hs => ?_, this⟩
      obtain ⟨hg, hqg⟩ := List.mem_filter.1 hg
      cases rowAt_some.row_unique h.nodup hg he hs
      simp [hq] at hqg
    · exact .inl ⟨e, List.mem_filter.2 ⟨he, hq⟩, rfl, hq ▸ this, hr⟩
  · exact .inr ⟨fun e he => hn e (List.mem_filter.1 he).1, den_andS (y := false) hh nofun⟩

theorem rel_mapValuesS {u : Ty} {R' : Reads u} {g : Val × Val → Val} {has : Nat → Exp → Exp}
    {at_ : Nat → Exp → Shape v} {f : Nat → Exp → Shape u} (hr : RelTable I R k w rows has at_)
    (hf : ∀ w' x e, w ≤ w' → e ∈ rows → Den I w' x (toSVal k e.1) → R w' e.2 (at_ w'.d x) →
      R' w' (g e) (f w'.d x)) :
    RelTable I R' k w (rows.map fun e => (e.1, g e)) has f := by
  intro w' x sv hw hd
  rcases hr w' x sv hw hd with ⟨e, he, rfl, hh, hr⟩ | ⟨hn, hh⟩
  · exact .inl ⟨_, List.mem_map_of_mem he, rfl, hh, hf w' x e hw he hd hr⟩
  · refine .inr ⟨fun g hg => ?_, hh⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
    exact hn e he

/-! ## Reading tables -/

theorem table_get (hk : k.simple = true) {key : Val} (hx : Val.Has k key) :
    ∀ {rows : List (Val × Val)}, Rows k v rows → Table.get (Val.eqvAt k) key rows =
      (rowAt k rows (toSVal k key)).map (·.2)
  | [], _ => rfl
  | e :: es, h => by
      have hs := h.sublist (rows' := es) (List.sublist_cons_self e es)
      rw [Table.get, table_get hk hx hs]
      unfold rowAt
      rw [List.find?_cons]
      by_cases hs : toSVal k key = toSVal k e.1
      · rw [ite_eq_left ((eqvAt_key hk hx (h.key e (by simp))).2 hs)]; simp [hs]
      · rw [ite_eq_right (mt (eqvAt_key hk hx (h.key e (by simp))).1 hs)]
        have hs' : ¬ toSVal k e.1 = toSVal k key := fun h => hs h.symm
        simp [hs']

/-- A table as one part of a bag: for each key that is there, one item. -/
theorem relParts_table {b : Ty} {R' : Reads b} (hd : Declared I.sig) (hk : k.simple = true)
    (h : Rows k v rows) {has : Nat → Exp → Exp} {at_ : Nat → Exp → Shape v} {g : Val × Val → Val}
    {item : Nat → Exp → Shape b} {pool : String} (hr : RelTable I R k w rows has at_)
    (hg : ∀ w' x e, w ≤ w' → e ∈ rows → Den I w' x (toSVal k e.1) → R w' e.2 (at_ w'.d x) →
      R' w' (g e) (item w'.d x)) :
    RelParts I R' w (rows.map g) (.cons (.over (srtOf k) pool has item) .nil) := by
  have hf : (rows.map fun e => (toSVal k e.1, g e)).map (·.1) = keysOf k rows := by
    rw [List.map_map]; rfl
  refine ⟨rows.map g, [], by simp, ⟨rows.map fun e => (toSVal k e.1, g e), ?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [List.map_map]; rfl
  · rw [hf]; exact h.nodup
  · intro u hu
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hu
    exact toSVal_has hd hk (h.key e he)
  · intro w' x sv hw _ hx
    rcases hr w' x sv hw hx with ⟨e, he, rfl, hh, hr⟩ | ⟨hn, hh⟩
    · exact .inl ⟨_, List.mem_map_of_mem he, rfl, hh, hg w' x e hw he hx hr⟩
    · refine .inr ⟨fun u hu => ?_, hh⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hu
      exact hn e he

/-- What is said of the row a key names, and false where there is none. -/
def saysAt (k : Ty) (rows : List (Val × Val)) (q : Val × Val → Bool) (sv : SVal) : Bool :=
  match rowAt k rows sv with
  | some e => q e
  | none => false

theorem saysAt_mem (h : Rows k v rows) {q : Val × Val → Bool} {e : Val × Val} (he : e ∈ rows) :
    saysAt k rows q (toSVal k e.1) = q e := by unfold saysAt; rw [rowAt_some h he]

theorem saysAt_iff {q : Val × Val → Bool} {sv : SVal} (h : Rows k v rows) :
    saysAt k rows q sv = true ↔ ∃ e, e ∈ rows ∧ toSVal k e.1 = sv ∧ q e = true := by
  constructor
  · intro hs
    unfold saysAt at hs
    split at hs
    · rename_i e hf; exact ⟨e, (mem_of_rowAt hf).1, (mem_of_rowAt hf).2, hs⟩
    · simp at hs
  · rintro ⟨e, he, rfl, hq⟩; rw [saysAt_mem h he, hq]

variable {has : Nat → Exp → Exp} {at_ : Nat → Exp → Shape v} {f : Exp} {q : Val × Val → Bool}

/-- A condition on a key and its value, read under the binder of the key. -/
def SaysRow (I : Interp) (w : World) (R : Reads v) (k : Ty) (rows : List (Val × Val))
    (at_ : Nat → Exp → Shape v) (f : Exp) (q : Val × Val → Bool) : Prop :=
  ∀ e, e ∈ rows → R (w.bind (toSVal k e.1)) e.2 (at_ (w.d + 1) (.bnd w.d (srtOf k))) →
    Den I (w.bind (toSVal k e.1)) f (.tf (q e))

theorem den_rowAnd (h : Rows k v rows) (hr : RelTable I R k w rows has at_)
    (hf : SaysRow I w R k rows at_ f q) (sv : SVal) :
    Den I (w.bind sv) (Exp.andS (has (w.d + 1) (.bnd w.d (srtOf k))) f)
      (.tf (saysAt k rows q sv)) := by
  rcases hr _ _ sv (w.le_bind sv) (den_bnd sv _) with ⟨e, he, rfl, hh, hr⟩ | ⟨hn, hh⟩
  · rw [saysAt_mem h he]
    exact den_andS hh fun _ => hf e he hr
  · unfold saysAt; rw [rowAt_none hn]
    exact den_andS (y := false) hh nofun

theorem den_tableAny (hd : Declared I.sig) (hk : k.simple = true) (h : Rows k v rows)
    (hr : RelTable I R k w rows has at_) (hf : SaysRow I w R k rows at_ f q) {pool : String} :
    Den I w (.ex w.d (srtOf k) pool (Exp.andS (has (w.d + 1) (.bnd w.d (srtOf k))) f))
      (.tf (rows.any q)) := by
  refine den_ex (fun sv _ => den_rowAnd h hr hf sv) ?_
  rw [List.any_eq_true]
  exact ⟨fun ⟨e, he, hq⟩ => ⟨_, toSVal_has hd hk (h.key e he), (saysAt_iff h).2 ⟨e, he, rfl, hq⟩⟩,
    fun ⟨_, _, hs⟩ => ((saysAt_iff h).1 hs).imp fun _ h => ⟨h.1, h.2.2⟩⟩

theorem den_tableAll (hd : Declared I.sig) (hk : k.simple = true) (h : Rows k v rows)
    (hr : RelTable I R k w rows has at_) (hf : SaysRow I w R k rows at_ f q) {pool : String} :
    Den I w (.all w.d (srtOf k) pool (Exp.impS (has (w.d + 1) (.bnd w.d (srtOf k))) f))
      (.tf (rows.all q)) := by
  refine den_all (q := fun sv => !saysAt k rows (fun e => !q e) sv) (fun sv _ => ?_) ?_
  · rcases hr _ _ sv (w.le_bind sv) (den_bnd sv _) with ⟨e, he, rfl, hh, hr⟩ | ⟨hn, hh⟩
    · rw [saysAt_mem h he, Bool.not_not]
      exact den_impS hh fun _ => hf e he hr
    · unfold saysAt; rw [rowAt_none hn]
      exact den_impS (y := false) hh nofun
  · rw [List.all_eq_true]
    constructor
    · intro ha sv _
      rw [Bool.not_eq_true', ← Bool.not_eq_true, saysAt_iff h]
      rintro ⟨e, he, _, hq⟩
      simp [ha e he] at hq
    · intro ha e he
      have := ha _ (toSVal_has hd hk (h.key e he))
      rw [saysAt_mem h he, Bool.not_not] at this
      exact this

theorem den_tableCount (hd : Declared I.sig) (hk : k.simple = true) (h : Rows k v rows)
    (hr : RelTable I R k w rows has at_) (hf : SaysRow I w R k rows at_ f q) {pool : String} :
    Den I w (.agg w.d (srtOf k) pool (Exp.andS (has (w.d + 1) (.bnd w.d (srtOf k))) f) (.int 1))
      (.num (rows.filter q).length) := by
  have hs := h.sublist (List.filter_sublist (p := q))
  have hl : Lists I (srtOf k) (saysAt k rows q) (keysOf k (rows.filter q)) := by
    refine ⟨hs.nodup, fun sv => ?_⟩
    rw [saysAt_iff h, keysOf, List.mem_map]
    constructor
    · rintro ⟨_, e, he, hs, hq⟩; exact ⟨e, List.mem_filter.2 ⟨he, hq⟩, hs⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨he, hq⟩ := List.mem_filter.1 he
      exact ⟨toSVal_has hd hk (h.key e he), e, he, rfl, hq⟩
  have := den_agg (pool := pool) (f := fun _ => 1) hl (fun sv _ => den_rowAnd h hr hf sv)
    fun _ _ => den_int 1
  have hsum : ((keysOf k (rows.filter q)).map fun _ => (1 : Int)).sum = (rows.filter q).length := by
    rw [keysOf, List.map_map]
    generalize rows.filter q = l
    induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Function.comp]; omega
  rwa [hsum] at this

theorem den_tableSize (hd : Declared I.sig) (hk : k.simple = true) (h : Rows k v rows)
    (hr : RelTable I R k w rows has at_) {pool : String} :
    Den I w (.agg w.d (srtOf k) pool (has (w.d + 1) (.bnd w.d (srtOf k))) (.int 1))
      (.num rows.length) := by
  have := den_size (relParts_table (R' := fun _ _ _ => True) (g := fun e => e.2) (item := at_)
    (pool := pool) hd hk h hr fun _ _ _ _ _ _ _ => trivial)
  rw [List.length_map] at this
  intro ρ hρ
  have := this ρ hρ
  simpa [Parts.size, Parts.countBy, Parts.sumBy, Exp.add, evalE_app2, sop, Exp.iteV, Exp.isLit,
    evalE, SVal.toInt] using this

/-! ## `table.from_list` of a list read by index -/

/-- Whether a condition holds for some item, and if so at which index last. -/
theorem last_index (q : Val → Bool) : ∀ ps : List Val,
    (ps.reverse.find? q = none ∧ ∀ (i : Nat) p, ps[i]? = some p → q p = false) ∨
    ∃ (i : Nat) (p : Val), ps[i]? = some p ∧ q p = true ∧ ps.reverse.find? q = some p ∧
      ∀ (j : Nat) p', ps[j]? = some p' → q p' = true → j ≤ i
  | [] => .inl ⟨rfl, by simp⟩
  | x :: ps => by
      rw [List.reverse_cons, List.find?_append]
      rcases last_index q ps with ⟨hn, h⟩ | ⟨i, p, hi, hq, hf, h⟩
      · cases hx : q x
        · refine .inl ⟨by simp [hn, hx], fun i p hi => ?_⟩
          cases i with
          | zero => simp at hi; exact hi ▸ hx
          | succ i => exact h i p (by simpa using hi)
        · refine .inr ⟨0, x, rfl, hx, by simp [hn, hx], fun j p' hj hq => ?_⟩
          cases j with
          | zero => omega
          | succ j => simp [h j p' (by simpa using hj)] at hq
      · refine .inr ⟨i + 1, p, by simpa using hi, hq, by simp [hf], fun j p' hj hq' => ?_⟩
        cases j with
        | zero => omega
        | succ j => have := h j p' (by simpa using hj) hq'; omega

/-- The values of a condition on the indexes of a list, as a list. -/
theorem lists_indexes (n : Nat) (q : Nat → Bool) : Lists I .int
    (fun sv => decide (0 ≤ sv.toInt) && decide (sv.toInt < n) && q sv.toInt.toNat)
    (((List.range n).filter q).map fun i : Nat => .num (i : Int)) := by
  constructor
  · refine List.pairwise_map.2 ((List.nodup_range.sublist List.filter_sublist).imp ?_)
    intro i j hij he
    simp only [SVal.num.injEq] at he; omega
  · intro sv
    constructor
    · rintro ⟨hv, h⟩
      obtain ⟨j, rfl⟩ := has_int hv
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
      have h₁ : 0 ≤ j := h.1.1
      have h₂ : j < n := h.1.2
      refine List.mem_map.2 ⟨j.toNat, List.mem_filter.2 ⟨List.mem_range.2 (by omega), h.2⟩, ?_⟩
      rw [SVal.num.injEq]; omega
    · intro h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
      obtain ⟨hi, hq⟩ := List.mem_filter.1 hi
      have := List.mem_range.1 hi
      refine ⟨trivial, ?_⟩
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
      exact ⟨⟨Int.natCast_nonneg i, Int.ofNat_lt.2 this⟩, hq⟩

end Tazuna.Ask
