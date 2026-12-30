import Next.Ask.Same

/-! The item of a bag whose key is the least, asked and run: `min_by`, and `max_by` with the key's
sign turned round. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

variable {I : Interp} {w : World}

/-! ## A settled constructor -/

theorem noEntry_none : ∀ cs : Ctors, NoEntry I w (Entries.none cs)
  | .nil => trivial
  | .cons _ _ r => noEntry_none r

theorem relEntries_only : ∀ {cs : Ctors} {k : Nat} {fs : Fields} {xs : List Val}
    {args : FieldShapes fs} (h : cs.at? k = some fs), RelFields I fs w xs args →
    RelEntries I cs w k xs (Entries.only cs k h args)
  | .cons _ _ r, 0, _, _, _, h, hr => by cases h; exact ⟨den_bool _, hr, noEntry_none r⟩
  | .cons _ _ r, _ + 1, _, _, _, h, hr => relEntries_only (cs := r) h hr

theorem rel_con {dn : String} {cs : Ctors} {k : Nat} {fs : Fields} {xs : List Val}
    {args : FieldShapes fs} (h : cs.at? k = some fs) (hr : RelFields I fs w xs args) :
    Rel I (.data dn cs) w (.con k xs) (.con k h args) :=
  ⟨k, xs, rfl, relEntries_only h hr⟩

theorem rel_ok {a b : Ty} {x : Val} {s : Shape a} (h : Rel I a w x s) :
    Rel I (.res a b) w (.con 0 [x]) (okS s) := rel_con _ ⟨h, rfl⟩

theorem rel_err {a b : Ty} {x : Val} {s : Shape b} (h : Rel I b w x s) :
    Rel I (.res a b) w (.con 1 [x]) (errS s) := rel_con _ ⟨h, rfl⟩

/-! ## The least key -/

/-- The least of the keys, reached by one of the items. -/
def Least (g : Val → Int) (xs : List Val) (m : Int) : Prop :=
  (∃ u, u ∈ xs ∧ g u = m) ∧ ∀ u, u ∈ xs → m ≤ g u

private theorem foldl_least (g : Val → Int) : ∀ (xs : List Val) (i : Int),
    let m := xs.foldl (fun m y => if decide (g y < m) then g y else m) i
    (m = i ∨ ∃ u, u ∈ xs ∧ g u = m) ∧ m ≤ i ∧ ∀ u, u ∈ xs → m ≤ g u
  | [], i => by simp
  | x :: xs, i => by
      have h := foldl_least g xs (if decide (g x < i) then g x else i)
      simp only [List.foldl_cons]
      dsimp only at h
      generalize List.foldl _ _ xs = m at h ⊢
      obtain ⟨h₁, h₂, h₃⟩ := h
      by_cases hx : g x < i
      · simp only [hx, decide_true, ite_true] at h₁ h₂
        refine ⟨.inr ?_, by omega, ?_⟩
        · rcases h₁ with h | ⟨u, hu, h⟩
          · exact ⟨x, by simp, h.symm⟩
          · exact ⟨u, by simp [hu], h⟩
        · exact fun u hu => (List.mem_cons.1 hu).elim (fun e => e ▸ h₂) (h₃ u)
      · simp only [hx, decide_false, Bool.false_eq_true, ite_false] at h₁ h₂
        refine ⟨h₁.imp id fun ⟨u, hu, h⟩ => ⟨u, by simp [hu], h⟩, h₂, ?_⟩
        exact fun u hu => (List.mem_cons.1 hu).elim (fun e => by subst e; omega) (h₃ u)

/-- The one of these items, or why there is none. -/
def oneOf : List Val → Option (Option Val)
  | [u] => some (some u)
  | _ => some none

theorem pickBy_least (g : Val → Int) (x : Val) (xs : List Val) : ∃ m, Least g (x :: xs) m ∧
    pickBy (· < ·) g (x :: xs) = oneOf ((x :: xs).filter (g · == m)) := by
  refine ⟨_, ?_, rfl⟩
  obtain ⟨h₁, h₂, h₃⟩ := foldl_least g xs (g x)
  refine ⟨h₁.elim (fun h => ⟨x, by simp, h.symm⟩) fun ⟨u, hu, h⟩ => ⟨u, by simp [hu], h⟩, ?_⟩
  exact fun u hu => (List.mem_cons.1 hu).elim (fun e => e ▸ h₂) (h₃ u)

/-- The greatest key is the one whose negation is the least. -/
theorem pickBy_neg (g : Val → Int) : ∀ xs : List Val,
    pickBy (· > ·) g xs = pickBy (· < ·) (fun u => 0 - g u) xs
  | [] => rfl
  | x :: xs => by
      have h : ∀ (xs : List Val) (i j : Int), j = 0 - i →
          xs.foldl (fun m y => if decide (0 - g y < m) then 0 - g y else m) j =
          0 - xs.foldl (fun m y => if decide (g y > m) then g y else m) i := by
        intro xs
        induction xs with
        | nil => intro i j h; exact h
        | cons y ys ih =>
          intro i j h
          simp only [List.foldl_cons]
          refine ih _ _ ?_
          by_cases hy : g y > i
          · rw [ite_eq_left (decide_eq_true_iff.2 hy), ite_eq_left (decide_eq_true_iff.2 (by omega))]
          · rw [ite_eq_right (mt decide_eq_true_iff.1 hy),
              ite_eq_right (mt decide_eq_true_iff.1 (by omega))]
            exact h
      show oneOf _ = oneOf _
      congr 1
      refine List.filter_congr fun u _ => ?_
      rw [h xs _ _ rfl, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      dsimp only
      omega

/-! ## Asked -/

variable {a : Ty} {R : Reads a}

theorem den_partsLeast {key : Nat → Shape a → Exp} {g : Val → Int} : ∀ {ps : Parts a}
    {xs : List Val}, RelParts I R w xs ps → Says I w R xs key (fun u => .num (g u)) →
    ∃ b, Den I w (partsLeast w.d key ps).2 (.tf b) ∧ (b = false → xs = []) ∧
      (b = true → ∃ m, Least g xs m ∧ Den I w (partsLeast w.d key ps).1 (.num m))
  | .nil, _, h, _ => ⟨false, den_bool _, fun _ => h, nofun⟩
  | .cons p ps, xs, h, hp => by
      obtain ⟨ys, zs, hq, h, hs⟩ := h
      have hy := hp.mono (ys := ys) w.le_refl fun u hu => hq.mem_iff.2 (by simp [hu])
      obtain ⟨b₂, hb₂, hn₂, hm₂⟩ :=
        den_partsLeast hs (hp.mono w.le_refl fun u hu => hq.mem_iff.2 (by simp [hu]))
      have part : ∃ b, Den I w (partLeast w.d key p).2 (.tf b) ∧ (b = false → ys = []) ∧
          (b = true → ∃ m, Least g ys m ∧ Den I w (partLeast w.d key p).1 (.num m)) := by
        cases p with
        | one c x =>
          rcases h with ⟨u, rfl, hc, hu⟩ | ⟨rfl, hc⟩
          · exact ⟨true, hc, nofun, fun _ => ⟨g u, ⟨⟨u, by simp⟩, by simp⟩,
              hy w u x w.le_refl (by simp) hu⟩⟩
          · exact ⟨false, hc, fun _ => rfl, nofun⟩
        | over s pool c x =>
          obtain ⟨us, rfl, hn, hh, h⟩ := h
          obtain ⟨hl, hc, hr⟩ := over_bind hn hh h
          cases us with
          | nil =>
            exact ⟨false, den_ex hc (by simp), fun _ => rfl, nofun⟩
          | cons u us =>
            refine ⟨true, den_ex hc (by simpa using ⟨u.1, hh u (by simp), .inl rfl⟩), nofun,
              fun _ => ?_⟩
            obtain ⟨m, hm, _⟩ := pickBy_least g u.2 (us.map (·.2))
            obtain ⟨f, hf⟩ := ofSource hn g
            refine ⟨m, hm, den_least hl hc (f := f) (fun sv hv => ?_) ?_ fun sv hv => ?_⟩
            · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
              rw [hf u hu]
              exact hy _ _ _ (w.le_bind _) (List.mem_map_of_mem hu) (hr u hu)
            · obtain ⟨v, hv, he⟩ := hm.1
              rw [← List.map_cons (f := fun u : SVal × Val => u.2)] at hv
              obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
              exact ⟨u.1, List.mem_map_of_mem hu, (hf u hu).trans he⟩
            · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
              rw [hf u hu]
              exact hm.2 _ (List.mem_map_of_mem (f := fun u : SVal × Val => u.2) hu)
      obtain ⟨b₁, hb₁, hn₁, hm₁⟩ := part
      refine ⟨b₁ || b₂, den_orS hb₁ fun _ => hb₂, fun h => ?_, fun h => ?_⟩
      · rw [Bool.or_eq_false_iff] at h
        rw [hn₁ h.1, hn₂ h.2] at hq
        exact List.perm_nil.1 hq
      · have least : ∀ {m}, Least g (ys ++ zs) m → Least g xs m := fun ⟨⟨u, hu, he⟩, hm⟩ =>
          ⟨⟨u, hq.mem_iff.2 hu, he⟩, fun u hu => hm u (hq.mem_iff.1 hu)⟩
        cases b₁ with
        | false =>
          obtain ⟨m, hm, hd⟩ := hm₂ (by simpa using h)
          have hc := den_andS (y := false) hb₁ (b := Exp.impS (partsLeast w.d key ps).2
            (Exp.le (partLeast w.d key p).1 (partsLeast w.d key ps).1)) nofun
          refine ⟨m, least ?_, den_iteV hc nofun fun _ => hd⟩
          rwa [hn₁ rfl]
        | true =>
          obtain ⟨m₁, hl₁, hd₁⟩ := hm₁ rfl
          cases b₂ with
          | false =>
            have hc := den_andS hb₁ (b := Exp.impS (partsLeast w.d key ps).2
              (Exp.le (partLeast w.d key p).1 (partsLeast w.d key ps).1))
              fun _ => den_impS (y := false) hb₂ nofun
            refine ⟨m₁, least ?_, den_iteV hc (fun _ => hd₁) nofun⟩
            rwa [hn₂ rfl, List.append_nil]
          | true =>
            obtain ⟨m₂, hl₂, hd₂⟩ := hm₂ rfl
            have hc := den_andS hb₁ fun _ => den_impS hb₂ fun _ => den_le hd₁ hd₂
            by_cases hle : m₁ ≤ m₂
            · refine ⟨m₁, least ⟨?_, ?_⟩, den_iteV hc (fun _ => hd₁) (by simp [hle])⟩
              · exact hl₁.1.imp fun u hu => ⟨by simp [hu.1], hu.2⟩
              · exact fun u hu => (List.mem_append.1 hu).elim (hl₁.2 u)
                  fun hu => Int.le_trans hle (hl₂.2 u hu)
            · refine ⟨m₂, least ⟨?_, ?_⟩, den_iteV hc (by simp [hle]) fun _ => hd₂⟩
              · exact hl₂.1.imp fun u hu => ⟨by simp [hu.1], hu.2⟩
              · exact fun u hu => (List.mem_append.1 hu).elim
                  (fun hu => Int.le_trans (by omega) (hl₁.2 u hu)) (hl₂.2 u)

private theorem perm_one {us vs : List Val} {u : Val} (h : [u].Perm (us ++ vs)) :
    (us = [u] ∧ vs = []) ∨ (us = [] ∧ vs = [u]) := by
  have := List.singleton_perm.1 h
  cases us with
  | nil => exact .inr ⟨rfl, this.symm⟩
  | cons x xs => cases xs <;> cases vs <;> simp_all

theorem rel_pickItem {key : Nat → Shape a → Exp} {g : Val → Int} {e : Exp} {m : Int} {u : Val}
    (hv : Val.Has a u) (he : Den I w e (.num m)) : ∀ {ps : Parts a} {xs : List Val},
    RelParts I (Rel I a) w xs ps → Says I w (Rel I a) xs key (fun u => .num (g u)) →
    xs.filter (g · == m) = [u] → Rel I a w u (pickItem w.d key e ps)
  | .nil, _, h, _, hu => by cases (h : _ = []); simp at hu
  | .cons p ps, xs, h, hp, hu => by
      obtain ⟨ys, zs, hq, h, hs⟩ := h
      have hy := hp.mono (ys := ys) w.le_refl fun u hu => hq.mem_iff.2 (by simp [hu])
      have rest := rel_pickItem hv he hs
        (hp.mono w.le_refl fun u hu => hq.mem_iff.2 (by simp [hu]))
      have hf := hq.filter (g · == m)
      rw [hu, List.filter_append] at hf
      have hf := perm_one hf
      cases p with
      | one c x =>
        rcases h with ⟨v, rfl, hc, hr⟩ | ⟨rfl, hc⟩
        · have hh := den_andS hc fun _ => den_eq (r := g v == m) (hy w v x w.le_refl (by simp) hr)
            he (by simp)
          refine Rel.merge hv hh (fun h => ?_) (fun h => rest ?_)
          · rcases hf with ⟨h₁, _⟩ | ⟨h₁, _⟩
            · have := List.mem_filter.1 (h₁ ▸ List.mem_singleton_self u)
              rw [List.mem_singleton.1 this.1]; exact hr
            · have h : (g v == m) = true := by simpa using h
              simp [h] at h₁
          · rcases hf with ⟨h₁, _⟩ | ⟨_, h₂⟩
            · have h : (g v == m) = false := by simpa using h
              simp [h] at h₁
            · exact h₂
        · refine Rel.merge hv (den_andS (y := false) hc nofun) nofun fun _ => rest ?_
          rcases hf with ⟨h₁, _⟩ | ⟨_, h₂⟩
          · simp at h₁
          · exact h₂
      | over s pool c x =>
        obtain ⟨us, rfl, hn, hh, h⟩ := h
        obtain ⟨hl, hc, hr⟩ := over_bind hn hh h
        obtain ⟨f, hf'⟩ := ofSource hn fun u => g u == m
        have hit : ∀ sv, SVal.Has I.sig sv s → Den I (w.bind sv)
            (Exp.andS (c (w.d + 1) (.bnd w.d s))
              (Exp.eq (key (w.d + 1) (x (w.d + 1) (.bnd w.d s))) e))
            (.tf (decide (sv ∈ us.map (·.1)) && f sv)) := fun sv hv =>
          den_andS (hc sv hv) fun hm => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (of_decide_eq_true hm)
            refine den_eq (hy _ _ _ (w.le_bind _) (List.mem_map_of_mem hu) (hr u hu))
              (he.mono (w.le_bind _)) ?_
            rw [hf' u hu]; simp
        have known : ∀ v, v ∈ us → ((decide (v.1 ∈ us.map (·.1)) && f v.1) = true ↔
            v.2 ∈ (us.map (·.2)).filter (g · == m)) := fun v hv => by
          rw [hf' v hv, decide_eq_true (List.mem_map_of_mem hv), Bool.true_and, List.mem_filter]
          exact ⟨fun h => ⟨List.mem_map_of_mem hv, h⟩, fun h => h.2⟩
        rcases hf with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
        · obtain ⟨v, hv', hvu⟩ : ∃ v, us.filter (fun u => g u.2 == m) = [v] ∧ v.2 = u := by
            rw [List.filter_map] at h₁
            obtain ⟨v, hv, hvu⟩ := List.map_eq_singleton_iff.1 h₁
            exact ⟨v, hv, hvu⟩
          have hvm := List.mem_filter.1 (hv' ▸ List.mem_singleton_self v)
          have only : Lists I s (fun sv => decide (sv ∈ us.map (·.1)) && f sv) [v.1] := by
            refine ⟨by simp, fun sv => ⟨fun ⟨_, h⟩ => ?_, fun h => ?_⟩⟩
            · rw [Bool.and_eq_true] at h
              obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (of_decide_eq_true h.1)
              have : z ∈ us.filter (fun u => g u.2 == m) :=
                List.mem_filter.2 ⟨hz, (hf' z hz) ▸ h.2⟩
              rw [hv'] at this
              rw [List.mem_singleton.1 this]; simp
            · rw [List.mem_singleton.1 h]
              refine ⟨hh v hvm.1, (known v hvm.1).2 ?_⟩
              rw [h₁, hvu]; simp
          refine Rel.merge hv (den_ex (b := true) hit ?_) (fun _ => ?_) nofun
          · simp only [true_iff]
            exact ⟨v.1, (only.mem v.1).2 (by simp)⟩
          · have ht := den_theOne (pool := pool) only hit
            rcases h w _ v.1 w.le_refl (hh v hvm.1) ht with ⟨z, hz, hzv, _, hr⟩ | ⟨hz, _⟩
            · cases over_bind.eq_of_fst hn hz hvm.1 hzv
              exact hvu ▸ hr
            · exact absurd rfl (hz v hvm.1)
        · refine Rel.merge hv (den_ex (b := false) hit ?_) nofun fun _ => rest h₂
          simp only [Bool.false_eq_true, false_iff]
          rintro ⟨sv, _, h⟩
          have hm := (Bool.and_eq_true _ _ ▸ h : _ ∧ _).1
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (of_decide_eq_true hm)
          have := (known z hz).1 h
          rw [h₁] at this
          simp at this

theorem rel_pickS {key : Nat → Shape a → Exp} {g : Val → Int} {ps : Parts a} {xs : List Val}
    (hx : ∀ x, x ∈ xs → Val.Has a x) (h : RelParts I (Rel I a) w xs ps)
    (hk : Says I w (Rel I a) xs key (fun u => .num (g u))) :
    Rel I (.res a .pickError) w (Run.ofPick (pickBy (· < ·) g xs)) (pickS w.d key ps) := by
  have empty : Rel I (.res a .pickError) w (Run.err Run.emptyV) (errS emptyS) :=
    rel_err (rel_con _ rfl)
  have tie : Rel I (.res a .pickError) w (Run.err Run.tieV) (errS tieS) := rel_err (rel_con _ rfl)
  have hv := has_pick (wins := (· < ·)) (key := g) hx
  have hsize := den_size h
  obtain ⟨b, _, hn, hm⟩ := den_partsLeast h hk
  unfold pickS
  cases xs with
  | nil =>
    have hits := den_countBy (p := fun n x => Exp.eq (key n x) (partsLeast w.d key ps).1)
      (q := fun _ => false) h nofun
    exact Rel.merge hv (den_eq (r := false) hits (den_int 1) (by simp)) nofun fun _ =>
      Rel.merge hv (den_eq (r := true) hsize (den_int 0) (by simp)) (fun _ => empty) nofun
  | cons x xs =>
    obtain ⟨m, hl, hd⟩ := hm (by cases b; exact absurd (hn rfl) (by simp); rfl)
    obtain ⟨m', hl', hp⟩ := pickBy_least g x xs
    have : m = m' := by
      obtain ⟨⟨u, hu, rfl⟩, h₁⟩ := hl
      obtain ⟨⟨u', hu', rfl⟩, h₂⟩ := hl'
      exact Int.le_antisymm (h₁ _ hu') (h₂ _ hu)
    subst this
    rw [hp] at hv ⊢
    have hits := den_countBy (p := fun n x => Exp.eq (key n x) (partsLeast w.d key ps).1)
      (q := fun u => g u == m) h fun w' u s hw hu hr =>
        den_eq (hk w' u s hw hu hr) (hd.mono hw) (by simp)
    refine Rel.merge hv (den_eq (r := ((x :: xs).filter (g · == m)).length == 1) hits (den_int 1)
      (by rw [beq_iff_eq, SVal.num.injEq]; omega)) (fun h₁ => ?_) fun h₁ =>
      Rel.merge hv (den_eq (r := false) hsize (den_int 0) (by simp; omega)) nofun fun _ => ?_
    · obtain ⟨u, hu⟩ := List.length_eq_one_iff.1 (beq_iff_eq.1 h₁)
      have hmem := (List.mem_filter.1 (hu ▸ List.mem_singleton_self u)).1
      rw [hu]
      exact rel_ok (rel_pickItem (hx u hmem) hd h hk hu)
    · have : oneOf ((x :: xs).filter (g · == m)) = some none := by
        generalize (x :: xs).filter (g · == m) = l at h₁
        match l with
        | [] | _ :: _ :: _ => rfl
        | [_] => simp at h₁
      rw [this]; exact tie

end Tazuna.Ask
