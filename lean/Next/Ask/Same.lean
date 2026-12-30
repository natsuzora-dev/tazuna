import Next.Ask.Reading
import Next.Ask.Declared

/-! `==` asked is `==` run, at every type. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

variable {I : Interp} {w : World}

/-! ## Lists -/

/-- What is read off a list, in each of the ways one can be written. -/
theorem RelList.on {a : Ty} {R : Reads a} {β : Type} {P : β → Prop} {join : Exp → β → β → β}
    {f : Items a → β} {g : Exp → (Nat → Exp → Shape a) → β} {xs : List Val}
    (hj : ∀ {c x y} {b : Bool}, Den I w c (.tf b) → (b = true → P x) → (b = false → P y) →
      P (join c x y))
    (hf : ∀ ys, RelItems R w xs ys → P (f ys))
    (hg : ∀ len at_, RelSeq I R w xs len at_ → P (g len at_)) :
    ∀ {s : Shape (.list a)}, RelList I R w xs s → P (onList join f g s)
  | .list ys, h => by rw [relList_list] at h; rw [onList]; exact hf ys h
  | .seq len at_, h => by rw [relList_seq] at h; rw [onList]; exact hg len at_ h
  | .either _ _ _, h => by
      rw [relList_either] at h
      rw [onList]
      rcases h with ⟨hc, h⟩ | ⟨hc, h⟩
      · exact hj hc (fun _ => RelList.on hj hf hg h) nofun
      · exact hj hc nofun (fun _ => RelList.on hj hf hg h)
  | .opaque h _, _ => absurd h (simple_list a)

theorem listAll2_iff (eq : Val → Val → Bool) : ∀ {xs ys : List Val}, listAll2 eq xs ys = true ↔
    xs.length = ys.length ∧ ∀ (i : Nat) u v, xs[i]? = some u → ys[i]? = some v → eq u v = true
  | [], [] => by simp [listAll2]
  | [], _ :: _ | _ :: _, [] => by simp [listAll2]
  | x :: xs, y :: ys => by
      rw [listAll2, Bool.and_eq_true, listAll2_iff eq (xs := xs) (ys := ys)]
      constructor
      · rintro ⟨h, hl, hr⟩
        refine ⟨by simp [hl], fun i u v hu hv => ?_⟩
        cases i with
        | zero => simp at hu hv; subst hu hv; exact h
        | succ i => exact hr i u v (by simpa using hu) (by simpa using hv)
      · rintro ⟨hl, hr⟩
        exact ⟨hr 0 x y rfl rfl, by simpa using hl, fun i u v hu hv =>
          hr (i + 1) u v (by simpa using hu) (by simpa using hv)⟩

/-- A condition on each item and its index, counted from `j`. -/
def allFrom (q : Nat → Val → Bool) : Nat → List Val → Bool
  | _, [] => true
  | j, x :: xs => q j x && allFrom q (j + 1) xs

theorem allFrom_iff {q : Nat → Val → Bool} : ∀ {xs : List Val} {j : Nat},
    allFrom q j xs = true ↔ ∀ i u, xs[i]? = some u → q (j + i) u = true
  | [], _ => by simp [allFrom]
  | x :: xs, j => by
      rw [allFrom, Bool.and_eq_true, allFrom_iff (xs := xs)]
      constructor
      · rintro ⟨h, hr⟩ i u hu
        cases i with
        | zero => simp at hu; subst hu; exact h
        | succ i =>
          have := hr i u (by simpa using hu)
          rwa [show j + 1 + i = j + (i + 1) by omega] at this
      · intro h
        refine ⟨h 0 x rfl, fun i u hu => ?_⟩
        have := h (i + 1) u (by simpa using hu)
        rwa [show j + (i + 1) = j + 1 + i by omega] at this

theorem den_allAt {a : Ty} {R : Reads a} {p : Shape a → Exp → Exp} {q : Nat → Val → Bool} :
    ∀ {xs : List Val} {ys : Items a} {j : Nat}, RelItems R w xs ys →
    (∀ i u y, xs[i]? = some u → R w u y → Den I w (p y (.int (j + i : Nat))) (.tf (q (j + i) u))) →
    Den I w (ys.allAt p j) (.tf (allFrom q j xs))
  | [], .nil, _, _, _ => den_bool _
  | x :: xs, .cons y ys, j, h, hp => by
      refine den_andS (hp 0 x y rfl h.1) fun _ => den_allAt h.2 fun i u y hu hr => ?_
      have := hp (i + 1) u y (by simpa using hu) hr
      rwa [show j + (i + 1) = j + 1 + i by omega] at this
  | [], .cons .., _, h, _ | _ :: _, .nil, _, h, _ => h.elim

theorem den_sameItems {a : Ty} {R : Reads a} {same : Shape a → Shape a → Exp}
    {eq : Val → Val → Bool} : ∀ {xs ys : List Val} {is js : Items a}, RelItems R w xs is →
    RelItems R w ys js → (∀ u v s t, u ∈ xs → v ∈ ys → R w u s → R w v t →
      Den I w (same s t) (.tf (eq u v))) → Den I w (sameItems same is js) (.tf (listAll2 eq xs ys))
  | [], [], .nil, .nil, _, _, _ => den_bool _
  | _ :: _, _ :: _, .cons _ _, .cons _ _, h, g, hs =>
      den_andS (hs _ _ _ _ (by simp) (by simp) h.1 g.1) fun _ => den_sameItems h.2 g.2
        fun u v s t hu hv => hs u v s t (by simp [hu]) (by simp [hv])
  | [], _ :: _, .nil, .cons _ _, _, _, _ | _ :: _, [], .cons _ _, .nil, _, _, _ => den_bool _
  | [], _, .cons .., _, h, _, _ | _ :: _, _, .nil, _, h, _, _ => h.elim
  | _, [], _, .cons .., _, h, _ | _, _ :: _, _, .nil, _, h, _ => h.elim

/-- What `eq` says of an item and the one at the same index of the other list, if there is one. -/
private def atIndex (eq : Val → Val → Bool) (ys : List Val) (i : Nat) (u : Val) : Bool :=
  match ys[i]? with
  | some v => eq u v
  | none => true

private theorem all2_index (eq : Val → Val → Bool) (xs ys : List Val) :
    listAll2 eq xs ys = (decide (xs.length = ys.length) && allFrom (atIndex eq ys) 0 xs) := by
  rw [Bool.eq_iff_iff, listAll2_iff, Bool.and_eq_true, decide_eq_true_iff, allFrom_iff]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun u => ?_
  rw [Nat.zero_add]
  unfold atIndex
  cases ys[i]? <;> simp

theorem listAll2_flip (eq : Val → Val → Bool) : ∀ xs ys : List Val,
    listAll2 eq xs ys = listAll2 (fun u v => eq v u) ys xs
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | _ :: xs, _ :: ys => by rw [listAll2, listAll2, listAll2_flip eq xs ys]

/-- A quantifier over the whole numbers. -/
theorem den_all_int {pool : String} {body : Exp} {q : Int → Bool} {b : Bool}
    (h : ∀ j, Den I (w.bind (.num j)) body (.tf (q j))) (hb : b = true ↔ ∀ j, q j = true) :
    Den I w (.all w.d .int pool body) (.tf b) := by
  refine den_all (q := fun sv => q sv.toInt) (fun sv hv => ?_) (hb.trans ⟨fun h _ _ => h _, fun h j => h (.num j) trivial⟩)
  obtain ⟨j, rfl⟩ := has_int hv
  exact h j

theorem den_sameLists {a : Ty} {R : Reads a} {same : Nat → Shape a → Shape a → Exp}
    {eq : Val → Val → Bool} {xs ys : List Val} {s t : Shape (.list a)} (hs : RelList I R w xs s)
    (ht : RelList I R w ys t) (h : ∀ w' u v s t, w ≤ w' → u ∈ xs → v ∈ ys → R w' u s → R w' v t →
      Den I w' (same w'.d s t) (.tf (eq u v))) :
    Den I w (sameLists same w.d s t) (.tf (listAll2 eq xs ys)) := by
  have num : ∀ {m n : Nat}, (decide (m = n) = true) ↔ SVal.num (m : Int) = .num n := by
    intro m n; simp; omega
  unfold sameLists
  refine RelList.on (P := fun e => Den I w e _) (join := Exp.iteS) den_iteS (fun is hi => ?_) (fun m₁ a₁ h₁ => ?_) hs
  · refine RelList.on (P := fun e => Den I w e _) (join := Exp.iteS) den_iteS (fun js hj => ?_) (fun m₂ a₂ h₂ => ?_) ht
    · split
      · exact den_sameItems hi hj fun u v s t => h w u v s t w.le_refl
      · rename_i hl
        rw [hi.len, hj.len] at hl
        rw [all2_index, decide_eq_false (by simpa using hl)]
        exact den_bool _
    · rw [all2_index, hi.len]
      refine den_andS (den_eq (den_int _) h₂.1 num) fun hl => den_allAt hi fun i u y hu hr => ?_
      rw [decide_eq_true_iff] at hl
      have hi' := (List.getElem?_eq_some_iff.1 hu).1
      have hv := List.getElem?_eq_getElem (l := ys) (i := i) (by omega)
      rw [Nat.zero_add]
      unfold atIndex
      rw [hv]
      exact h w _ _ _ _ w.le_refl (List.mem_of_getElem? hu) (List.mem_of_getElem? hv) hr
        (h₂.2 w _ i _ w.le_refl hv (den_int _))
  · refine RelList.on (P := fun e => Den I w e _) (join := Exp.iteS) den_iteS (fun js hj => ?_) (fun m₂ a₂ h₂ => ?_) ht
    · rw [listAll2_flip, all2_index, hj.len]
      refine den_andS (den_eq h₁.1 (den_int _) (num.trans eq_comm)) fun hl =>
        den_allAt hj fun i u y hu hr => ?_
      rw [decide_eq_true_iff] at hl
      have hi' := (List.getElem?_eq_some_iff.1 hu).1
      have hv := List.getElem?_eq_getElem (l := xs) (i := i) (by omega)
      rw [Nat.zero_add]
      unfold atIndex
      rw [hv]
      exact h w _ _ _ _ w.le_refl (List.mem_of_getElem? hv) (List.mem_of_getElem? hu)
        (h₁.2 w _ i _ w.le_refl hv (den_int _)) hr
    · rw [all2_index]
      refine den_andS (den_eq h₁.1 h₂.1 num) fun hl => ?_
      rw [decide_eq_true_iff] at hl
      refine den_all_int (q := fun j => !(decide (0 ≤ j) && decide (j < xs.length)) ||
        (match xs[j.toNat]? with
          | some u => atIndex eq ys j.toNat u
          | none => true)) (fun j => ?_) ?_
      · have hb := den_bnd (I := I) (w := w) (.num j) .int
        have hw := w.le_bind (.num j)
        refine den_impS (den_inRange (h₁.1.mono hw) hb) fun hj => ?_
        rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hj
        obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj.1
        have hu := List.getElem?_eq_getElem (l := xs) (i := i) (by omega)
        have hv := List.getElem?_eq_getElem (l := ys) (i := i) (by omega)
        simp only [Int.toNat_natCast, hu, atIndex, hv]
        exact h _ _ _ _ _ hw (List.mem_of_getElem? hu) (List.mem_of_getElem? hv)
          (h₁.2 _ _ i _ hw hu hb) (h₂.2 _ _ i _ hw hv hb)
      · rw [allFrom_iff]
        constructor
        · intro h j
          by_cases hj : 0 ≤ j ∧ j < xs.length
          · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj.1
            have hu := List.getElem?_eq_getElem (l := xs) (i := i) (by omega)
            have := h i _ hu
            rw [Nat.zero_add] at this
            simp [hu, this]
          · have : (decide (0 ≤ j) && decide (j < xs.length)) = false := by
              rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
            rw [this]; rfl
        · intro h i u hu
          have := h i
          have hi := (List.getElem?_eq_some_iff.1 hu).1
          rw [Nat.zero_add]
          simp only [Int.toNat_natCast, hu] at this
          simpa [hi] using this

/-! ## Tables -/

theorem subset_of_length {xs ys : List SVal} (hx : xs.Nodup)
    (hs : ∀ x, x ∈ xs → x ∈ ys) (hl : ys.length ≤ xs.length) : ∀ y, y ∈ ys → y ∈ xs := by
  intro y hm
  refine Classical.byContradiction fun hn => ?_
  have := (List.nodup_cons.2 ⟨hn, hx⟩).length_le_of_subset (l₂ := ys) fun z hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hm
    · exact hs z hz
  simp at this; omega

theorem hasRow_iff {eqK eqV : Val → Val → Bool} {key value : Val} : ∀ {ys : List (Val × Val)},
    hasRow eqK eqV key value ys = true ↔
      ∃ e, e ∈ ys ∧ eqK key e.1 = true ∧ eqV value e.2 = true
  | [] => by simp [hasRow]
  | y :: ys => by simp [hasRow, hasRow_iff (ys := ys)]

theorem rowsIncluded_iff {eqK eqV : Val → Val → Bool} {ys : List (Val × Val)} :
    ∀ {xs : List (Val × Val)}, rowsIncluded eqK eqV xs ys = true ↔
      ∀ e, e ∈ xs → hasRow eqK eqV e.1 e.2 ys = true
  | [] => by simp [rowsIncluded]
  | x :: xs => by simp [rowsIncluded, rowsIncluded_iff (xs := xs)]

/-- The row whose key is this value to the solver. -/
def rowAt (k : Ty) (rows : List (Val × Val)) (sv : SVal) : Option (Val × Val) :=
  rows.find? fun e => toSVal k e.1 = sv

theorem rowAt_some {k v : Ty} {rows : List (Val × Val)} (h : Rows k v rows) {e : Val × Val}
    (he : e ∈ rows) : rowAt k rows (toSVal k e.1) = some e := by
  unfold rowAt
  cases hf : rows.find? (fun x => toSVal k x.1 = toSVal k e.1) with
  | none => exact absurd (List.find?_eq_none.1 hf e he) (by simp)
  | some x =>
    exact congrArg some (row_unique h.nodup (List.mem_of_find?_eq_some hf) he
      (by simpa using List.find?_some hf))
where
  row_unique {k : Ty} : ∀ {rows : List (Val × Val)}, (keysOf k rows).Nodup → ∀ {u v}, u ∈ rows →
      v ∈ rows → toSVal k u.1 = toSVal k v.1 → u = v
    | [], _, _, _, h, _, _ => by simp at h
    | x :: us, hn, u, v, hu, hv, he => by
        rw [keysOf, List.map_cons, List.nodup_cons] at hn
        rcases List.mem_cons.1 hu with rfl | hu' <;> rcases List.mem_cons.1 hv with rfl | hv'
        · rfl
        · exact absurd (List.mem_map.2 ⟨v, hv', he.symm⟩) hn.1
        · exact absurd (List.mem_map.2 ⟨u, hu', he⟩) hn.1
        · exact row_unique hn.2 hu' hv' he

theorem rowAt_none {k : Ty} {rows : List (Val × Val)} {sv : SVal}
    (h : ∀ e, e ∈ rows → toSVal k e.1 ≠ sv) : rowAt k rows sv = none :=
  List.find?_eq_none.2 fun e he => by simpa using h e he

theorem mem_of_rowAt {k : Ty} {rows : List (Val × Val)} {sv : SVal} {e : Val × Val}
    (h : rowAt k rows sv = some e) : e ∈ rows ∧ toSVal k e.1 = sv :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- Whether two tables say the same of a key. -/
private def sameAt (k : Ty) (eq : Val → Val → Bool) (xs ys : List (Val × Val)) (sv : SVal) : Bool :=
  match rowAt k xs sv, rowAt k ys sv with
  | some e, some g => eq e.2 g.2
  | none, none => true
  | some _, none | none, some _ => false

theorem table_same_iff (hd : Declared I.sig) {k v : Ty} (hk : k.simple = true)
    {eq : Val → Val → Bool} {xs ys : List (Val × Val)} (hx : Rows k v xs) (hy : Rows k v ys) :
    (xs.length == ys.length && rowsIncluded (Val.eqvAt k) eq xs ys) = true ↔
      ∀ sv, SVal.Has I.sig sv (srtOf k) → sameAt k eq xs ys sv = true := by
  have hlen : ∀ rows : List (Val × Val), rows.length = (keysOf k rows).length := fun _ => by
    simp [keysOf]
  have hmem : ∀ {rows : List (Val × Val)} {e}, e ∈ rows → toSVal k e.1 ∈ keysOf k rows :=
    fun he => List.mem_map_of_mem he
  rw [Bool.and_eq_true, beq_iff_eq, rowsIncluded_iff]
  constructor
  · rintro ⟨hl, h⟩ sv _
    have row : ∀ e, e ∈ xs → ∃ g, g ∈ ys ∧ toSVal k e.1 = toSVal k g.1 ∧ eq e.2 g.2 = true :=
      fun e he => (hasRow_iff.1 (h e he)).imp fun g hg =>
        ⟨hg.1, (eqvAt_key hk (hx.key e he) (hy.key g hg.1)).1 hg.2.1, hg.2.2⟩
    unfold sameAt
    cases h₁ : rowAt k xs sv with
    | some e =>
      obtain ⟨he, rfl⟩ := mem_of_rowAt h₁
      obtain ⟨g, hg, hkg, hv⟩ := row e he
      rw [hkg, rowAt_some hy hg]; exact hv
    | none =>
      cases h₂ : rowAt k ys sv with
      | none => rfl
      | some g =>
        obtain ⟨hg, rfl⟩ := mem_of_rowAt h₂
        have hin : ∀ z, z ∈ keysOf k xs → z ∈ keysOf k ys := fun z hz => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
          obtain ⟨g, hg, hkg, _⟩ := row e he
          exact hkg ▸ hmem hg
        have := subset_of_length hx.nodup hin (by rw [← hlen, ← hlen]; omega) _ (hmem hg)
        obtain ⟨e, he, hke⟩ := List.mem_map.1 this
        have hke : toSVal k e.1 = toSVal k g.1 := hke
        rw [← hke, rowAt_some hx he] at h₁
        simp at h₁
  · intro h
    have row : ∀ e, e ∈ xs → ∃ g, g ∈ ys ∧ toSVal k e.1 = toSVal k g.1 ∧ eq e.2 g.2 = true := by
      intro e he
      have := h _ (toSVal_has hd hk (hx.key e he))
      unfold sameAt at this
      rw [rowAt_some hx he] at this
      cases h₂ : rowAt k ys (toSVal k e.1) with
      | none => simp [h₂] at this
      | some g =>
        obtain ⟨hg, hkg⟩ := mem_of_rowAt h₂
        exact ⟨g, hg, hkg.symm, by simpa [h₂] using this⟩
    have back : ∀ g, g ∈ ys → toSVal k g.1 ∈ keysOf k xs := by
      intro g hg
      have := h _ (toSVal_has hd hk (hy.key g hg))
      unfold sameAt at this
      rw [rowAt_some hy hg] at this
      cases h₁ : rowAt k xs (toSVal k g.1) with
      | none => simp [h₁] at this
      | some e =>
        obtain ⟨he, hke⟩ := mem_of_rowAt h₁
        exact hke ▸ hmem he
    refine ⟨?_, fun e he => hasRow_iff.2 ((row e he).imp fun g hg =>
      ⟨hg.1, (eqvAt_key hk (hx.key e he) (hy.key g hg.1)).2 hg.2.1, hg.2.2⟩)⟩
    rw [hlen, hlen]
    refine Nat.le_antisymm (hx.nodup.length_le_of_subset fun z hz => ?_)
      (hy.nodup.length_le_of_subset fun z hz => ?_)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
      obtain ⟨g, hg, hkg, _⟩ := row e he
      exact hkg ▸ hmem hg
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hz
      exact back g hg

theorem den_sameTable (hd : Declared I.sig) {k v : Ty} (hk : k.simple = true) {R : Reads v}
    {eq : Val → Val → Bool} {xs ys : List (Val × Val)} {h₁ h₂ : Nat → Exp → Exp}
    {a₁ a₂ : Nat → Exp → Shape v} {same : Shape v → Shape v → Exp} {pool : String}
    (hx : Rows k v xs) (hy : Rows k v ys)
    (r₁ : RelTable I R k w xs h₁ a₁) (r₂ : RelTable I R k w ys h₂ a₂)
    (h : ∀ w' u v s t, w'.d = w.d + 1 → u ∈ xs → v ∈ ys → R w' u.2 s → R w' v.2 t →
      Den I w' (same s t) (.tf (eq u.2 v.2))) :
    Den I w (.all w.d (srtOf k) pool
      (Exp.andS (Exp.eq (h₁ (w.d + 1) (.bnd w.d (srtOf k))) (h₂ (w.d + 1) (.bnd w.d (srtOf k))))
        (Exp.impS (h₁ (w.d + 1) (.bnd w.d (srtOf k)))
          (same (a₁ (w.d + 1) (.bnd w.d (srtOf k))) (a₂ (w.d + 1) (.bnd w.d (srtOf k)))))))
      (.tf (xs.length == ys.length && rowsIncluded (Val.eqvAt k) eq xs ys)) := by
  refine den_all (fun sv hv => ?_) (table_same_iff hd hk hx hy)
  have hw := w.le_bind sv
  have hb := den_bnd (I := I) (w := w) sv (srtOf k)
  unfold sameAt
  have at₁ : ∀ e, e ∈ xs → toSVal k e.1 = sv → rowAt k xs sv = some e :=
    fun e he hk => hk ▸ rowAt_some hx he
  have at₂ : ∀ e, e ∈ ys → toSVal k e.1 = sv → rowAt k ys sv = some e :=
    fun e he hk => hk ▸ rowAt_some hy he
  rcases r₁ _ _ sv hw hb with ⟨e, he, hk₁, hh, hr⟩ | ⟨hn, hh⟩ <;>
    rcases r₂ _ _ sv hw hb with ⟨g, hg, hk₂, hh', hr'⟩ | ⟨hn', hh'⟩
  · rw [at₁ e he hk₁, at₂ g hg hk₂]
    exact den_andS (den_eq (r := true) hh hh' (by simp)) fun _ =>
      den_impS hh fun _ => h _ e g _ _ rfl he hg hr hr'
  · rw [at₁ e he hk₁, rowAt_none hn']
    exact den_andS (y := false) (den_eq (r := false) hh hh' (by simp)) nofun
  · rw [at₂ g hg hk₂, rowAt_none hn]
    exact den_andS (y := false) (den_eq (r := false) hh hh' (by simp)) nofun
  · rw [rowAt_none hn, rowAt_none hn']
    exact den_andS (den_eq (r := true) hh hh' (by simp)) fun _ =>
      den_impS (y := false) hh nofun

/-! ## Every type -/

private theorem succ_beq (k j : Nat) : (k + 1 == j + 1) = (k == j) := by simp

/-- The first of two entries of one constructor: both hold and their fields agree. -/
private theorem den_sameHead {a b f : Exp} {p q r : Bool} (ha : Den I w a (.tf p))
    (hb : Den I w b (.tf q)) (hf : p = true → q = true → Den I w f (.tf r)) :
    Den I w (Exp.andS a (Exp.andS b f)) (.tf (p && (q && r))) :=
  den_andS ha fun hp => den_andS hb fun hq => hf hp hq

/-- Where one side has no entry that holds, nothing is equal. The other side's conditions are ones,
which is what `RelEntries` or `NoEntry` say of them. -/
private def Settled (I : Interp) (w : World) : {cs : Ctors} → Entries cs → Prop
  | _, .nil => True
  | _, .absent es => Settled I w es
  | _, .present c _ es => (∃ b, Den I w c (.tf b)) ∧ Settled I w es

private theorem NoEntry.settled : ∀ {cs : Ctors} {es : Entries cs}, NoEntry I w es →
    Settled I w es
  | _, .nil, _ => trivial
  | _, .absent es, h => NoEntry.settled (es := es) h
  | _, .present _ _ es, h => ⟨⟨_, h.1⟩, NoEntry.settled (es := es) h.2⟩

private theorem RelEntries.settled : ∀ {cs : Ctors} {k : Nat} {xs : List Val} {es : Entries cs},
    RelEntries I cs w k xs es → Settled I w es
  | .cons .., 0, _, .present _ _ es, h => ⟨⟨_, h.1⟩, NoEntry.settled (es := es) h.2.2⟩
  | .cons .., _ + 1, _, .present _ _ es, h => ⟨⟨_, h.1⟩, RelEntries.settled (es := es) h.2⟩
  | .cons .., _ + 1, _, .absent es, h => RelEntries.settled (es := es) h
  | .cons .., 0, _, .absent _, h => h.elim
  | .nil, _, _, _, h => h.elim

private theorem den_sameEntries_none : ∀ {cs : Ctors} {es gs : Entries cs},
    (NoEntry I w es ∧ Settled I w gs) ∨ (Settled I w es ∧ NoEntry I w gs) →
    Den I w (sameEntries w.d es gs) (.tf false)
  | .nil, _, _, _ => den_bool _
  | .cons .., .absent es, .absent gs, h => by
      rw [sameEntries]; exact den_sameEntries_none (es := es) (gs := gs) h
  | .cons .., .absent es, .present _ _ gs, h => by
      rw [sameEntries]
      exact den_sameEntries_none (es := es) (gs := gs)
        (h.imp (fun h => ⟨h.1, h.2.2⟩) (fun h => ⟨h.1, h.2.2⟩))
  | .cons .., .present _ _ es, .absent gs, h => by
      rw [sameEntries]
      exact den_sameEntries_none (es := es) (gs := gs)
        (h.imp (fun h => ⟨h.1.2, h.2⟩) (fun h => ⟨h.1.2, h.2⟩))
  | .cons .., .present _ _ es, .present _ _ gs, h => by
      rw [sameEntries]
      have rest := den_sameEntries_none (es := es) (gs := gs)
        (h.imp (fun h => ⟨h.1.2, h.2.2⟩) (fun h => ⟨h.1.2, h.2.2⟩))
      rcases h with ⟨⟨ha, _⟩, ⟨b, hb⟩, _⟩ | ⟨⟨⟨b, ha⟩, _⟩, hb, _⟩
      · exact den_orS (den_andS (y := false) ha nofun) fun _ => rest
      · refine den_orS (x := false) ?_ fun _ => rest
        cases b <;> exact den_sameHead (r := false) ha hb nofun

mutual

/-- **`==` asked is `==` run.** -/
theorem Rel.same (hd : Declared I.sig) : ∀ {t : Ty} {w : World} {u v : Val} {x y : Shape t},
    Val.Has t u → Val.Has t v → Rel I t w u x → Rel I t w v y →
    Den I w (sameExp w.d x y) (.tf (Val.eqvAt t u v))
  | .atom a, _, _, _, _, _, hu, hv, h, g => by
      rw [sameExp]
      exact den_eq (h.toExp (simple_atom a) hu) (g.toExp (simple_atom a) hv)
        (eqvAt_key (simple_atom a) hu hv)
  | .data dn cs, w, u, v, x, y, hu, hv, h, g => by
      have whole : (Ty.data dn cs).simple = true →
          Den I w (Exp.eq x.toExp y.toExp) (.tf (Val.eqvAt (.data dn cs) u v)) := fun hs =>
        den_eq (h.toExp hs hu) (g.toExp hs hv) (eqvAt_key hs hu hv)
      rw [sameExp]
      cases x with
      | «opaque» hs _ => exact whole hs
      | data es =>
        cases y with
        | «opaque» hs _ => exact whole hs
        | data gs =>
          obtain ⟨k, xs, rfl, hx⟩ := has_data hu
          obtain ⟨j, ys, rfl, hy⟩ := has_data hv
          rw [Val.eqvAt]
          exact RelEntries.same hd hx hy (h.entriesOf hx) (g.entriesOf hy)
  | .list a, w, _, _, x, y, hu, hv, h, g => by
      obtain ⟨xs, rfl, h⟩ := h
      obtain ⟨ys, rfl, g⟩ := g
      rw [sameExp, Val.eqvAt]
      exact den_sameLists h g fun w' u v s t _ hm hn =>
        Rel.same hd (has_list hu u hm) (has_list hv v hn)
  | .table k v, w, _, _, x, y, hu, hv, h, g => by
      obtain ⟨xs, rfl, h⟩ := h
      obtain ⟨ys, rfl, g⟩ := g
      cases x with | «opaque» hs _ => exact absurd hs (simple_table k v) | table h₁ a₁ =>
      cases y with | «opaque» hs _ => exact absurd hs (simple_table k v) | table h₂ a₂ =>
      rw [sameExp, Val.eqvAt]
      obtain ⟨hk, hx⟩ := has_rows hu
      exact den_sameTable (same := sameExp (w.d + 1)) hd hk hx (has_rows hv).2 h g
        fun w' u v s t hw hm hn hs ht => hw ▸
          Rel.same hd (hx.value u hm) ((has_rows hv).2.value v hn) hs ht
  | .bag a, w, _, _, x, y, hu, hv, h, g => by
      obtain ⟨xs, rfl, h⟩ := h
      obtain ⟨ys, rfl, g⟩ := g
      cases x with | «opaque» hs _ => exact absurd hs (simple_bag a) | bag p₁ =>
      cases y with | «opaque» hs _ => exact absurd hs (simple_bag a) | bag p₂ =>
      rw [sameExp, Val.eqvAt]
      refine den_andS (den_eq (den_size h) (den_size g) ?_) fun _ =>
        den_bagAgree Rel.mono' h g h fun w' u v s t _ hm hn =>
          Rel.same hd (has_bag hu u hm) (hn.elim (has_bag hu v) (has_bag hv v))
      rw [beq_iff_eq, SVal.num.injEq]; omega

theorem RelEntries.same (hd : Declared I.sig) : ∀ {cs : Ctors} {w : World} {k j : Nat}
    {xs ys : List Val} {es gs : Entries cs}, Val.HasCtors cs k xs → Val.HasCtors cs j ys →
    RelEntries I cs w k xs es → RelEntries I cs w j ys gs →
    Den I w (sameEntries w.d es gs) (.tf (k == j && Val.eqvCtors cs k xs ys))
  | .nil, _, _, _, _, _, _, _, _, _, h, _ => h.elim
  | .cons .., _, 0, 0, _, _, .present _ _ es, .present _ _ gs, hx, hy, h, g => by
      rw [Val.HasCtors] at hx hy
      rw [sameEntries, Val.eqvCtors]
      have := den_orS (y := false) (den_sameHead h.1 g.1 fun _ _ =>
        RelFields.same hd hx hy h.2.1 g.2.1) fun _ =>
        den_sameEntries_none (es := es) (gs := gs) (.inl ⟨h.2.2, NoEntry.settled g.2.2⟩)
      simpa using this
  | .cons .., _, 0, j + 1, _, _, .present _ _ es, .present _ _ gs, _, _, h, g => by
      rw [sameEntries]
      exact den_orS (y := false) (den_sameHead (r := false) h.1 g.1 nofun) fun _ =>
        den_sameEntries_none (es := es) (gs := gs) (.inl ⟨h.2.2, RelEntries.settled g.2⟩)
  | .cons .., _, 0, j + 1, _, _, .present _ _ es, .absent gs, _, _, h, g => by
      rw [sameEntries]
      exact den_sameEntries_none (es := es) (gs := gs) (.inl ⟨h.2.2, RelEntries.settled g⟩)
  | .cons .., _, k + 1, 0, _, _, .present _ _ es, .present _ _ gs, _, _, h, g => by
      rw [sameEntries]
      exact den_orS (y := false) (den_sameHead (r := false) h.1 g.1 nofun) fun _ =>
        den_sameEntries_none (es := es) (gs := gs) (.inr ⟨RelEntries.settled h.2, g.2.2⟩)
  | .cons .., _, k + 1, 0, _, _, .absent es, .present _ _ gs, _, _, h, g => by
      rw [sameEntries]
      exact den_sameEntries_none (es := es) (gs := gs) (.inr ⟨RelEntries.settled h, g.2.2⟩)
  | .cons .., _, k + 1, j + 1, _, _, .present _ _ es, .present _ _ gs, hx, hy, h, g => by
      rw [Val.HasCtors] at hx hy
      rw [sameEntries, Val.eqvCtors, succ_beq]
      exact den_orS (den_sameHead (r := false) h.1 g.1 nofun) fun _ =>
        RelEntries.same hd hx hy h.2 g.2
  | .cons .., _, k + 1, j + 1, _, _, .present _ _ es, .absent gs, hx, hy, h, g => by
      rw [Val.HasCtors] at hx hy
      rw [sameEntries, Val.eqvCtors, succ_beq]
      exact RelEntries.same hd hx hy h.2 g
  | .cons .., _, k + 1, j + 1, _, _, .absent es, .present _ _ gs, hx, hy, h, g => by
      rw [Val.HasCtors] at hx hy
      rw [sameEntries, Val.eqvCtors, succ_beq]
      exact RelEntries.same hd hx hy h g.2
  | .cons .., _, k + 1, j + 1, _, _, .absent es, .absent gs, hx, hy, h, g => by
      rw [Val.HasCtors] at hx hy
      rw [sameEntries, Val.eqvCtors, succ_beq]
      exact RelEntries.same (es := es) (gs := gs) hd hx hy h g
  | .cons .., _, 0, _, _, _, .absent _, _, _, _, h, _ => h.elim
  | .cons .., _, _, 0, _, _, _, .absent _, _, _, _, g => g.elim

theorem RelFields.same (hd : Declared I.sig) : ∀ {fs : Fields} {w : World} {xs ys : List Val}
    {ss ts : FieldShapes fs}, Val.HasFields fs xs → Val.HasFields fs ys →
    RelFields I fs w xs ss → RelFields I fs w ys ts →
    Den I w (sameFields w.d ss ts) (.tf (Val.eqvFields fs xs ys))
  | .nil, _, _, _, _, _, _, _, h, g => by
      cases (h : _ = []); cases (g : _ = []); rw [Val.eqvFields]; exact den_bool _
  | .cons _ _ _, _, _ :: _, _ :: _, .cons _ _, .cons _ _, hx, hy, h, g => by
      rw [Val.HasFields] at hx hy
      rw [sameFields, Val.eqvFields]
      exact den_andS (Rel.same hd hx.1 hy.1 h.1 g.1) fun _ => RelFields.same hd hx.2 hy.2 h.2 g.2
  | .cons _ _ _, _, [], _, _, _, _, _, h, _ => h.elim
  | .cons _ _ _, _, _, [], _, _, _, _, _, g => g.elim

end

end Tazuna.Ask
