import Next.Ask
import Next.Ask.Typed

/-! What a question reads off the parts of a bag is what running reads off its items: the sum, how
many, any, all, the kept, the mapped, and the one a key picks. A list is read through the same
lemmas, as the parts it makes. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

variable {I : Interp} {w : World} {a b : Ty} {R : Reads a}

/-- An expression written of an item is worth this much at each of these items, wherever it is
read. -/
def Says (I : Interp) (w : World) (R : Reads a) (xs : List Val) (p : Nat → Shape a → Exp)
    (g : Val → SVal) : Prop :=
  ∀ w' u s, w ≤ w' → u ∈ xs → R w' u s → Den I w' (p w'.d s) (g u)

theorem Says.mono {w' : World} {xs ys : List Val} {p : Nat → Shape a → Exp} {g : Val → SVal}
    (h : Says I w R xs p g) (hw : w ≤ w') (hs : ∀ u, u ∈ ys → u ∈ xs) : Says I w' R ys p g :=
  fun w'' u s hw' hu => h w'' u s (World.le_trans hw hw') (hs u hu)

/-! ## One part over a source -/

/-- A part over a source, read under a binder: the values its condition holds for, and what stands
at each. -/
theorem over_bind {s : Srt} {c : Nat → Exp → Exp} {x : Nat → Exp → Shape a}
    {us : List (SVal × Val)} (hn : (us.map (·.1)).Nodup) (hs : ∀ u, u ∈ us → SVal.Has I.sig u.1 s)
    (h : ∀ w' y sv, w ≤ w' → SVal.Has I.sig sv s → Den I w' y sv →
      (∃ u, u ∈ us ∧ u.1 = sv ∧ Den I w' (c w'.d y) (.tf true) ∧ R w' u.2 (x w'.d y)) ∨
      ((∀ u, u ∈ us → u.1 ≠ sv) ∧ Den I w' (c w'.d y) (.tf false))) :
    Lists I s (fun sv => decide (sv ∈ us.map (·.1))) (us.map (·.1)) ∧
    (∀ sv, SVal.Has I.sig sv s →
      Den I (w.bind sv) (c (w.d + 1) (.bnd w.d s)) (.tf (decide (sv ∈ us.map (·.1))))) ∧
    ∀ u, u ∈ us → R (w.bind u.1) u.2 (x (w.d + 1) (.bnd w.d s)) := by
  refine ⟨⟨hn, fun v => ⟨fun h => by simpa using h.2, fun hv => ⟨?_, by simpa using hv⟩⟩⟩, ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv; exact hs u hu
  · intro sv hv
    rcases h _ _ sv (w.le_bind sv) hv (den_bnd sv s) with ⟨u, hu, rfl, hc, _⟩ | ⟨hu, hc⟩
    · rwa [decide_eq_true (List.mem_map_of_mem hu)]
    · rwa [decide_eq_false]
      intro hm
      obtain ⟨u, hm, he⟩ := List.mem_map.1 hm
      exact hu u hm he
  · intro u hu
    rcases h _ _ u.1 (w.le_bind u.1) (hs u hu) (den_bnd u.1 s) with ⟨u', hu', he, _, hr⟩ | ⟨hu', _⟩
    · cases eq_of_fst hn hu' hu he; exact hr
    · exact absurd rfl (hu' u hu)
where
  eq_of_fst : ∀ {us : List (SVal × Val)}, (us.map (·.1)).Nodup → ∀ {u v}, u ∈ us → v ∈ us →
      u.1 = v.1 → u = v
    | [], _, _, _, h, _, _ => by simp at h
    | x :: us, hn, u, v, hu, hv, he => by
        rw [List.map_cons, List.nodup_cons] at hn
        rcases List.mem_cons.1 hu with rfl | hu' <;> rcases List.mem_cons.1 hv with rfl | hv'
        · rfl
        · exact absurd (he ▸ List.mem_map_of_mem hv') hn.1
        · exact absurd (he ▸ List.mem_map_of_mem hu') hn.1
        · exact eq_of_fst hn.2 hu' hv' he

/-- What is read at each item, as a function of the value of the source it is at. -/
theorem ofSource {β : Type} [Inhabited β] {us : List (SVal × Val)} (hn : (us.map (·.1)).Nodup)
    (g : Val → β) : ∃ f : SVal → β, ∀ u, u ∈ us → f u.1 = g u.2 := by
  refine ⟨fun sv => match us.find? (fun u => u.1 = sv) with | some u => g u.2 | none => default,
    fun u hu => ?_⟩
  dsimp only
  split
  · rename_i v hv
    have h := List.find?_some hv
    rw [over_bind.eq_of_fst hn (List.mem_of_find?_eq_some hv) hu (by simpa using h)]
  · rename_i hv
    exact absurd (List.find?_eq_none.1 hv u hu) (by simp)

/-! ## Sums and counts -/

theorem den_sumBy {p : Nat → Shape a → Exp} {g : Val → Int} : ∀ {ps : Parts a} {xs : List Val},
    RelParts I R w xs ps → Says I w R xs p (fun u => .num (g u)) →
    Den I w (ps.sumBy w.d p) (.num (xs.map g).sum)
  | .nil, _, h, _ => by cases (h : _ = []); exact den_int 0
  | .cons q ps, xs, h, hp => by
      obtain ⟨ys, zs, hq, h, hs⟩ := h
      rw [perm_sum (hq.map g), List.map_append, List.sum_append]
      have hy := hp.mono (ys := ys) w.le_refl fun u hu => hq.mem_iff.2 (by simp [hu])
      have rest := den_sumBy hs (hp.mono w.le_refl fun u hu => hq.mem_iff.2 (by simp [hu]))
      cases q with
      | one c x =>
        refine den_add ?_ rest
        rcases h with ⟨u, rfl, hc, hu⟩ | ⟨rfl, hc⟩
        · exact den_iteV hc (fun _ => by simpa using hy w u x w.le_refl (by simp) hu) nofun
        · exact den_iteV hc nofun fun _ => den_int 0
      | over s pool c x =>
        obtain ⟨us, rfl, hn, hh, h⟩ := h
        obtain ⟨hl, hc, hr⟩ := over_bind hn hh h
        obtain ⟨f, hf⟩ := ofSource hn g
        refine den_add ?_ rest
        have : (us.map (·.2)).map g = (us.map (·.1)).map f := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun u hu => (hf u hu).symm
        rw [this]
        refine den_agg hl hc fun sv hv => ?_
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
        rw [hf u hu]
        exact hy _ _ _ (w.le_bind _) (List.mem_map_of_mem hu) (hr u hu)

theorem sum_indicator (q : Val → Bool) : ∀ xs : List Val,
    (xs.map fun u => if q u then (1 : Int) else 0).sum = (xs.filter q).length
  | [] => rfl
  | x :: xs => by
      rw [List.map_cons, List.sum_cons, sum_indicator q xs, List.filter_cons]
      split <;> simp; omega

theorem den_countBy {p : Nat → Shape a → Exp} {q : Val → Bool} {ps : Parts a} {xs : List Val}
    (h : RelParts I R w xs ps) (hp : Says I w R xs p (fun u => .tf (q u))) :
    Den I w (ps.countBy w.d p) (.num (xs.filter q).length) := by
  rw [← sum_indicator]
  refine den_sumBy h fun w' u s hw hu hr => den_iteV (hp w' u s hw hu hr) (fun e => ?_) (fun e => ?_)
  · simpa [e] using den_int (I := I) (w := w') 1
  · simpa [e] using den_int (I := I) (w := w') 0

theorem den_size {ps : Parts a} {xs : List Val} (h : RelParts I R w xs ps) :
    Den I w (ps.size w.d) (.num xs.length) := by
  have := den_countBy (p := fun _ _ => .bool true) (q := fun _ => true) h
    (fun w' _ _ _ _ _ => den_bool true)
  rwa [List.filter_eq_self.2 fun _ _ => rfl] at this

/-! ## Any and all -/

theorem den_anyBy {p : Nat → Shape a → Exp} {q : Val → Bool} : ∀ {ps : Parts a} {xs : List Val},
    RelParts I R w xs ps → Says I w R xs p (fun u => .tf (q u)) →
    Den I w (ps.anyBy w.d p) (.tf (xs.any q))
  | .nil, _, h, _ => by cases (h : _ = []); exact den_bool _
  | .cons r ps, xs, h, hp => by
      obtain ⟨ys, zs, hq, h, hs⟩ := h
      rw [hq.any_eq, List.any_append]
      have hy := hp.mono (ys := ys) w.le_refl fun u hu => hq.mem_iff.2 (by simp [hu])
      have rest := den_anyBy hs (hp.mono w.le_refl fun u hu => hq.mem_iff.2 (by simp [hu]))
      cases r with
      | one c x =>
        refine den_orS ?_ fun _ => rest
        rcases h with ⟨u, rfl, hc, hu⟩ | ⟨rfl, hc⟩
        · simpa using den_andS hc fun _ => hy w u x w.le_refl (by simp) hu
        · simpa using den_andS (y := false) hc nofun
      | over s pool c x =>
        obtain ⟨us, rfl, hn, hh, h⟩ := h
        obtain ⟨hl, hc, hr⟩ := over_bind hn hh h
        obtain ⟨f, hf⟩ := ofSource hn q
        refine den_orS (den_ex (fun sv hv => den_andS (y := f sv) (hc sv hv) fun hm => ?_) ?_)
          fun _ => rest
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (of_decide_eq_true hm)
          rw [hf u hu]
          exact hy _ _ _ (w.le_bind _) (List.mem_map_of_mem hu) (hr u hu)
        · rw [List.any_map, List.any_eq_true]
          constructor
          · rintro ⟨u, hu, hq⟩
            exact ⟨u.1, hh u hu, by simpa [List.mem_map_of_mem (f := (·.1)) hu, hf u hu] using hq⟩
          · rintro ⟨sv, _, hq⟩
            rw [Bool.and_eq_true] at hq
            obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (of_decide_eq_true hq.1)
            exact ⟨u, hu, (hf u hu).symm.trans hq.2⟩

theorem den_allBy {p : Nat → Shape a → Exp} {q : Val → Bool} : ∀ {ps : Parts a} {xs : List Val},
    RelParts I R w xs ps → Says I w R xs p (fun u => .tf (q u)) →
    Den I w (ps.allBy w.d p) (.tf (xs.all q))
  | .nil, _, h, _ => by cases (h : _ = []); exact den_bool _
  | .cons r ps, xs, h, hp => by
      obtain ⟨ys, zs, hq, h, hs⟩ := h
      rw [hq.all_eq, List.all_append]
      have hy := hp.mono (ys := ys) w.le_refl fun u hu => hq.mem_iff.2 (by simp [hu])
      have rest := den_allBy hs (hp.mono w.le_refl fun u hu => hq.mem_iff.2 (by simp [hu]))
      cases r with
      | one c x =>
        refine den_andS ?_ fun _ => rest
        rcases h with ⟨u, rfl, hc, hu⟩ | ⟨rfl, hc⟩
        · simpa using den_impS hc fun _ => hy w u x w.le_refl (by simp) hu
        · simpa using den_impS (y := false) hc nofun
      | over s pool c x =>
        obtain ⟨us, rfl, hn, hh, h⟩ := h
        obtain ⟨hl, hc, hr⟩ := over_bind hn hh h
        obtain ⟨f, hf⟩ := ofSource hn q
        refine den_andS (den_all (fun sv hv => den_impS (y := f sv) (hc sv hv) fun hm => ?_) ?_)
          fun _ => rest
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (of_decide_eq_true hm)
          rw [hf u hu]
          exact hy _ _ _ (w.le_bind _) (List.mem_map_of_mem hu) (hr u hu)
        · rw [List.all_map, List.all_eq_true]
          constructor
          · intro h sv _
            by_cases hm : sv ∈ us.map (·.1)
            · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
              rw [hf u hu, Bool.or_eq_true]; exact .inr (h u hu)
            · simp [decide_eq_false hm]
          · intro h u hu
            have := h u.1 (hh u hu)
            rw [hf u hu, decide_eq_true (List.mem_map_of_mem hu)] at this
            simpa using this

/-! ## Kept and mapped -/

theorem relParts_filterBy {p : Nat → Shape a → Exp} {q : Val → Bool} : ∀ {ps : Parts a}
    {xs : List Val}, RelParts I R w xs ps → Says I w R xs p (fun u => .tf (q u)) →
    RelParts I R w (xs.filter q) (ps.filterBy w.d p)
  | .nil, _, h, _ => by cases (h : _ = []); rfl
  | .cons r ps, xs, h, hp => by
      obtain ⟨ys, zs, hq, h, hs⟩ := h
      have hy := hp.mono (ys := ys) w.le_refl fun u hu => hq.mem_iff.2 (by simp [hu])
      have rest := relParts_filterBy hs (hp.mono w.le_refl fun u hu => hq.mem_iff.2 (by simp [hu]))
      cases r with
      | one c x =>
        refine ⟨_, _, by simpa using hq.filter q, ?_, rest⟩
        rcases h with ⟨u, rfl, hc, hu⟩ | ⟨rfl, hc⟩
        · have := den_andS hc fun _ => hy w u x w.le_refl (by simp) hu
          cases hqu : q u
          · exact .inr ⟨by simp [hqu], by simpa [hqu] using this⟩
          · exact .inl ⟨u, by simp [hqu], by simpa [hqu] using this, hu⟩
        · exact .inr ⟨rfl, by simpa using den_andS (y := false) hc nofun⟩
      | over s pool c x =>
        obtain ⟨us, rfl, hn, hh, h⟩ := h
        refine ⟨_, _, by simpa using hq.filter q, ⟨us.filter (fun u => q u.2), ?_, ?_, ?_, ?_⟩, rest⟩
        · rw [List.filter_map]; rfl
        · exact hn.sublist (List.filter_sublist.map _)
        · exact fun u hu => hh u (List.mem_filter.1 hu).1
        · intro w' y sv hw hv hd
          rcases h w' y sv hw hv hd with ⟨u, hu, rfl, hc, hr⟩ | ⟨hu, hc⟩
          · have := den_andS hc fun _ => hy _ _ _ hw (List.mem_map_of_mem hu) hr
            cases hqu : q u.2
            · refine .inr ⟨fun v hv he => ?_, by simpa [hqu] using this⟩
              obtain ⟨hv, hqv⟩ := List.mem_filter.1 hv
              cases over_bind.eq_of_fst hn hv hu he
              simp [hqu] at hqv
            · exact .inl ⟨u, List.mem_filter.2 ⟨hu, hqu⟩, rfl, by simpa [hqu] using this, hr⟩
          · exact .inr ⟨fun v hv => hu v (List.mem_filter.1 hv).1,
              by simpa using den_andS (y := false) hc nofun⟩

/-- A function of an item gives what stands for this value at each of these items. -/
def Gives (w : World) (R : Reads a) (R' : Reads b) (xs : List Val) (f : Nat → Shape a → Shape b)
    (g : Val → Val) : Prop :=
  ∀ w' u s, w ≤ w' → u ∈ xs → R w' u s → R' w' (g u) (f w'.d s)

theorem Gives.sub {R' : Reads b} {xs ys : List Val} {f : Nat → Shape a → Shape b} {g : Val → Val}
    (h : Gives w R R' xs f g) (hs : ∀ u, u ∈ ys → u ∈ xs) : Gives w R R' ys f g :=
  fun w' u s hw hu => h w' u s hw (hs u hu)

theorem relParts_mapBy {R' : Reads b} {f : Nat → Shape a → Shape b} {g : Val → Val} :
    ∀ {ps : Parts a} {xs : List Val}, RelParts I R w xs ps → Gives w R R' xs f g →
    RelParts I R' w (xs.map g) (ps.mapBy w.d f)
  | .nil, _, h, _ => by cases (h : _ = []); rfl
  | .cons r ps, xs, h, hp => by
      obtain ⟨ys, zs, hq, h, hs⟩ := h
      have hy := hp.sub (ys := ys) fun u hu => hq.mem_iff.2 (by simp [hu])
      have rest := relParts_mapBy hs (hp.sub fun u hu => hq.mem_iff.2 (by simp [hu]))
      cases r with
      | one c x =>
        refine ⟨_, _, by simpa using hq.map g, ?_, rest⟩
        rcases h with ⟨u, rfl, hc, hu⟩ | ⟨rfl, hc⟩
        · exact .inl ⟨g u, rfl, hc, hy w u x w.le_refl (by simp) hu⟩
        · exact .inr ⟨rfl, hc⟩
      | over s pool c x =>
        obtain ⟨us, rfl, hn, hh, h⟩ := h
        have hf : (us.map fun u => (u.1, g u.2)).map (·.1) = us.map (·.1) := by
          rw [List.map_map]; rfl
        refine ⟨_, _, by simpa using hq.map g, ⟨us.map fun u => (u.1, g u.2), ?_, ?_, ?_, ?_⟩, rest⟩
        · simp only [List.map_map, Function.comp_def]
        · rwa [hf]
        · intro u hu
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
          exact hh v hv
        · intro w' y sv hw hv hd
          rcases h w' y sv hw hv hd with ⟨u, hu, rfl, hc, hr⟩ | ⟨hu, hc⟩
          · exact .inl ⟨_, List.mem_map_of_mem hu, rfl, hc,
              hy _ _ _ hw (List.mem_map_of_mem hu) hr⟩
          · refine .inr ⟨fun v hv => ?_, hc⟩
            obtain ⟨u, hm, rfl⟩ := List.mem_map.1 hv
            exact hu u hm

/-! ## Equality of bags -/

theorem countOf_eq (eq : Val → Val → Bool) (x : Val) : ∀ ys : List Val,
    countOf eq x ys = (ys.filter (eq x)).length
  | [] => rfl
  | y :: ys => by
      rw [countOf, countOf_eq eq x ys, List.filter_cons]
      split <;> simp; omega

theorem den_bagAgree {same : Nat → Shape a → Shape a → Exp} {eq : Val → Val → Bool}
    (hR : Mono R) {p₁ p₂ : Parts a} {xs₁ xs₂ : List Val} : ∀ {w : World} {ps : Parts a}
    {xs : List Val}, RelParts I R w xs₁ p₁ → RelParts I R w xs₂ p₂ → RelParts I R w xs ps →
    (∀ w' u v s t, w ≤ w' → u ∈ xs → v ∈ xs₁ ∨ v ∈ xs₂ → R w' u s → R w' v t →
      Den I w' (same w'.d s t) (.tf (eq u v))) →
    Den I w (bagAgree w.d same p₁ p₂ ps)
      (.tf (xs.all fun u => countOf eq u xs₁ == countOf eq u xs₂))
  | _, .nil, _, _, _, h, _ => by cases (h : _ = []); exact den_bool _
  | w, .cons r ps, xs, h₁, h₂, h, hp => by
      obtain ⟨ys, zs, hq, h, hs⟩ := h
      rw [hq.all_eq, List.all_append]
      have rest := den_bagAgree hR h₁ h₂ hs fun w' u v s t hw hu =>
        hp w' u v s t hw (hq.mem_iff.2 (by simp [hu]))
      have one : ∀ {w' u s}, w ≤ w' → u ∈ ys → R w' u s →
          Den I w' (Exp.eq (p₁.countBy w'.d (fun n z => same n s z))
            (p₂.countBy w'.d (fun n z => same n s z)))
            (.tf (countOf eq u xs₁ == countOf eq u xs₂)) := by
        intro w' u s hw hu hr
        have hu := hq.mem_iff.2 (List.mem_append_left zs hu)
        refine den_eq
          (den_countBy (h₁.mono hR hw) (q := eq u) fun w'' v t hw' hv ht =>
            hp w'' u v s t (World.le_trans hw hw') hu (.inl hv) (hR _ _ _ _ hw' hr) ht)
          (den_countBy (h₂.mono hR hw) (q := eq u) fun w'' v t hw' hv ht =>
            hp w'' u v s t (World.le_trans hw hw') hu (.inr hv) (hR _ _ _ _ hw' hr) ht) ?_
        rw [countOf_eq, countOf_eq]; simp; omega
      cases r with
      | one c x =>
        refine den_andS ?_ fun _ => rest
        rcases h with ⟨u, rfl, hc, hu⟩ | ⟨rfl, hc⟩
        · simpa using den_impS hc fun _ => one w.le_refl (by simp) hu
        · simpa using den_impS (y := false) hc nofun
      | over s pool c x =>
        obtain ⟨us, rfl, hn, hh, h⟩ := h
        obtain ⟨hl, hc, hr⟩ := over_bind hn hh h
        obtain ⟨f, hf⟩ := ofSource hn fun u => countOf eq u xs₁ == countOf eq u xs₂
        refine den_andS (den_all (fun sv hv => den_impS (y := f sv) (hc sv hv) fun hm => ?_) ?_)
          fun _ => rest
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (of_decide_eq_true hm)
          rw [hf u hu]
          exact one (w.le_bind _) (List.mem_map_of_mem hu) (hr u hu)
        · rw [List.all_map, List.all_eq_true]
          constructor
          · intro h sv _
            by_cases hm : sv ∈ us.map (·.1)
            · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
              rw [hf u hu, Bool.or_eq_true]; exact .inr (h u hu)
            · simp [decide_eq_false hm]
          · intro h u hu
            have := h u.1 (hh u hu)
            rw [hf u hu, decide_eq_true (List.mem_map_of_mem hu)] at this
            simpa using this

/-! ## A list as the parts of a bag -/

theorem relParts_items : ∀ {xs : List Val} {ys : Items a}, RelItems R w xs ys →
    RelParts I R w xs ys.parts
  | [], .nil, _ => rfl
  | x :: xs, .cons _ _, h => ⟨[x], xs, .refl _, .inl ⟨x, rfl, den_bool _, h.1⟩, relParts_items h.2⟩
  | [], .cons .., h | _ :: _, .nil, h => h.elim

theorem den_inRange {len i : Exp} {n j : Int} (hn : Den I w len (.num n))
    (hi : Den I w i (.num j)) : Den I w (inRange len i) (.tf (decide (0 ≤ j) && decide (j < n))) :=
  den_andS (den_le (den_int 0) hi) fun _ => den_lt hi hn

theorem has_int {v : SVal} {sig : Sig} (h : SVal.Has sig v .int) : ∃ n, v = .num n := by
  cases v <;> simp_all [SVal.Has]

theorem relParts_indexed {xs : List Val} {len : Exp} {at_ : Nat → Exp → Shape a} {pool : String}
    (h : RelSeq I R w xs len at_) :
    RelParts I R w xs (.cons (.over .int pool (fun _ i => inRange len i) at_) .nil) := by
  refine ⟨xs, [], by simp, ⟨xs.zipIdx.map fun p => (.num p.2, p.1), ?_, ?_, ?_, ?_⟩, rfl⟩
  · simp [List.map_map, Function.comp_def]
  · rw [List.map_map]
    have : ((fun u : SVal × Val => u.1) ∘ fun p : Val × Nat => (SVal.num p.2, p.1)) =
        (fun n : Nat => SVal.num n) ∘ Prod.snd := rfl
    rw [this, ← List.map_map, List.zipIdx_map_snd]
    refine List.pairwise_map.2 (List.Pairwise.imp ?_ (List.pairwise_lt_range' (step := 1)))
    intro i j hij he
    simp only [SVal.num.injEq] at he; omega
  · intro u hu
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hu
    simp [SVal.Has]
  · intro w' y sv hw hv hy
    obtain ⟨j, rfl⟩ := has_int hv
    have hr := den_inRange (h.1.mono hw) hy
    by_cases hj : 0 ≤ j ∧ j < xs.length
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj.1
      have hi : i < xs.length := by omega
      refine .inl ⟨(.num i, xs[i]), List.mem_map.2 ⟨(xs[i], i), ?_, rfl⟩, rfl, ?_,
        h.2 w' y i xs[i] hw (List.getElem?_eq_getElem hi) hy⟩
      · exact List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi)
      · simpa [hi] using hr
    · refine .inr ⟨fun u hu he => hj ?_, ?_⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
        have := List.snd_lt_of_mem_zipIdx hp
        simp only [SVal.num.injEq] at he
        omega
      · have : (decide (0 ≤ j) && decide (j < xs.length)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
        rwa [this] at hr

end Tazuna.Ask
