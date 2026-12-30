import Next.Ask.Rel

/-! Taking a shape apart and laying two over each other keep what they stand for: the expression of a
settled value, the entries of an expression, and `Shape.merge`. Nothing is asked of the side a
condition does not pick. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

variable {I : Interp} {w : World}

theorem has_data {dn : String} {cs : Ctors} {v : Val} (h : Val.Has (.data dn cs) v) :
    ∃ k xs, v = .con k xs ∧ Val.HasCtors cs k xs := by
  cases v
  case con k xs => exact ⟨k, xs, rfl, by simpa only [Val.Has] using h⟩
  all_goals simp [Val.Has] at h

theorem has_list {a : Ty} {xs : List Val} (h : Val.Has (.list a) (.lst xs)) :
    ∀ x, x ∈ xs → Val.Has a x := by simpa [Val.Has] using h

theorem has_bag {a : Ty} {xs : List Val} (h : Val.Has (.bag a) (.bag xs)) :
    ∀ x, x ∈ xs → Val.Has a x := by simpa [Val.Has] using h

theorem has_table {k v : Ty} {rows : List (Val × Val)} (h : Val.Has (.table k v) (.tbl rows)) :
    k.simple = true ∧ (∀ e, e ∈ rows → Val.Has k e.1 ∧ Val.Has v e.2) ∧
      rows.Pairwise fun a b => Val.eqvAt k a.1 b.1 = false := by
  simpa only [Val.Has] using h

/-! ## The expression of a settled value -/

theorem rel_opaque : ∀ {t : Ty} {h : t.simple = true} {e : Exp} {v : Val},
    Rel I t w v (.opaque h e) ↔ Den I w e (toSVal t v)
  | .atom _, _, _, _ => by simp only [Rel, Shape.toExp]
  | .data _ _, _, _, _ => by simp only [Rel]
  | .list a, h, _, _ => absurd h (simple_list a)
  | .table k v, h, _, _ => absurd h (simple_table k v)
  | .bag a, h, _, _ => absurd h (simple_bag a)

mutual

/-- Where the type is one a solver compares with its own equality, the shape is one expression and
that is worth the value. -/
theorem Rel.toExp : ∀ {t : Ty} {v : Val} {s : Shape t}, t.simple = true → Val.Has t v →
    Rel I t w v s → Den I w s.toExp (toSVal t v)
  | .atom _, _, _, _, _, h => h
  | .data dn cs, v, .opaque _ e, _, _, h => by simpa only [Shape.toExp] using rel_opaque.1 h
  | .data dn cs, v, .data es, hs, hv, h => by
      obtain ⟨k, xs, rfl, hc⟩ := has_data hv
      obtain ⟨_, _, hk, h⟩ := h
      cases hk
      have := RelEntries.toExps (d := dtName (.data dn cs)) (j := 0) (dataSimple hs) hc h
      rw [Nat.zero_add] at this
      rw [Shape.toExp, toSVal]
      exact this.choose den_iteV
  | .list a, _, _, hs, _, _ => absurd hs (simple_list a)
  | .table k v, _, _, hs, _, _ => absurd hs (simple_table k v)
  | .bag a, _, _, hs, _, _ => absurd hs (simple_bag a)

theorem RelEntries.toExps {d : String} : ∀ {cs : Ctors} {k j : Nat} {xs : List Val}
    {es : Entries cs}, cs.simple = true → Val.HasCtors cs k xs → RelEntries I cs w k xs es →
    Picks I w (fun e => Den I w e (.dat d (j + k) (toSVals cs k xs))) (es.toExps d j)
  | .nil, _, _, _, _, _, _, h => h.elim
  | .cons _ _ _, 0, _, _, .present _ _ _, hs, hv, h => by
      rw [Entries.toExps, toSVals]
      rw [Val.HasCtors] at hv
      exact .inl ⟨h.1, den_app (RelFields.toExps (headSimple hs) hv h.2.1)⟩
  | .cons _ _ _, 0, _, _, .absent _, _, _, h => h.elim
  | .cons _ _ _, k + 1, j, _, .present _ _ es, hs, hv, h => by
      rw [Entries.toExps, toSVals]
      rw [Val.HasCtors] at hv
      have := RelEntries.toExps (d := d) (j := j + 1) (tailSimple hs) hv h.2
      rw [Nat.add_right_comm] at this
      exact .inr ⟨h.1, this⟩
  | .cons _ _ _, k + 1, j, _, .absent es, hs, hv, h => by
      rw [Entries.toExps, toSVals]
      rw [Val.HasCtors] at hv
      have := RelEntries.toExps (d := d) (j := j + 1) (es := es) (tailSimple hs) hv h
      rw [Nat.add_right_comm] at this
      exact this

theorem RelFields.toExps : ∀ {fs : Fields} {xs : List Val} {ys : FieldShapes fs},
    fs.simple = true → Val.HasFields fs xs → RelFields I fs w xs ys →
    DenL I w ys.toExps (toFields fs xs)
  | .nil, _, .nil, _, _, _ => by rw [FieldShapes.toExps, toFields]; exact .nil
  | .cons _ _ _, _ :: _, .cons _ _, hs, hv, h => by
      rw [Val.HasFields] at hv
      rw [FieldShapes.toExps, toFields]
      exact .cons (Rel.toExp (fieldSimple hs) hv.1 h.1)
        (RelFields.toExps (restSimple hs) hv.2 h.2)
  | .cons _ _ _, [], _, _, _, h => h.elim

end

/-! ## An expression, taken apart -/

private theorem field_append : ∀ (pre : List SVal) (x : SVal) (post : List SVal),
    SVal.field (pre ++ x :: post) pre.length = x
  | [], _, _ => rfl
  | _ :: pre, x, post => field_append pre x post

theorem relFields_ofExp {d : String} {e : Exp} {k : Nat} : ∀ {fs : Fields} {xs : List Val}
    {pre : List SVal} (hs : fs.simple = true), Val.HasFields fs xs →
    Den I w e (.dat d k (pre ++ toFields fs xs)) →
    RelFields I fs w xs (fieldsOfExp d e k fs hs pre.length)
  | .nil, [], _, _, _, _ => rfl
  | .nil, _ :: _, _, _, hv, _ => by simp [Val.HasFields] at hv
  | .cons _ _ _, [], _, _, hv, _ => by simp [Val.HasFields] at hv
  | .cons _ t r, x :: xs, pre, hs, hv, h => by
      rw [Val.HasFields] at hv
      rw [toFields] at h
      refine ⟨rel_opaque.2 ?_, ?_⟩
      · have := den_app1 (o := .fld d k pre.length) h
        simpa only [sop, beq_self_eq_true, ite_true, field_append] using this
      · have := relFields_ofExp (pre := pre ++ [toSVal t x]) (restSimple hs) hv.2
          (by simpa using h)
        simpa using this

theorem noEntry_ofExp {d : String} {e : Exp} {test : Nat → Exp} : ∀ {cs : Ctors} {j : Nat}
    (hs : cs.simple = true), (∀ m, j ≤ m → m < j + cs.count → Den I w (test m) (.tf false)) →
    NoEntry I w (entriesFrom d e test cs hs j)
  | .nil, _, _, _ => trivial
  | .cons _ _ r, j, hs, h =>
      ⟨h j (Nat.le_refl _) (by simp [Ctors.count]),
        noEntry_ofExp (tailSimple hs) fun m h₁ h₂ => h m (by omega) (by simp [Ctors.count]; omega)⟩

theorem relEntries_ofExp {d : String} {e : Exp} {test : Nat → Exp} : ∀ {cs : Ctors} {j k : Nat}
    {xs : List Val} (hs : cs.simple = true), Val.HasCtors cs k xs →
    Den I w e (.dat d (j + k) (toSVals cs k xs)) →
    (∀ m, j ≤ m → m < j + cs.count → Den I w (test m) (.tf (m == j + k))) →
    RelEntries I cs w k xs (entriesFrom d e test cs hs j)
  | .nil, _, _, _, _, hv, _, _ => by simp [Val.HasCtors] at hv
  | .cons _ _ r, j, 0, _, hs, hv, he, h => by
      rw [Val.HasCtors] at hv
      rw [toSVals] at he
      refine ⟨by simpa using h j (Nat.le_refl _) (by simp [Ctors.count]),
        relFields_ofExp (pre := []) (headSimple hs) hv he, noEntry_ofExp (tailSimple hs) ?_⟩
      intro m h₁ h₂
      have := h m (by omega) (by simp [Ctors.count]; omega)
      rwa [beq_eq_false_iff_ne.2 (by omega)] at this
  | .cons _ _ r, j, k + 1, _, hs, hv, he, h => by
      rw [Val.HasCtors] at hv
      rw [toSVals] at he
      have hj : j + (k + 1) = j + 1 + k := by omega
      refine ⟨?_, relEntries_ofExp (tailSimple hs) hv (hj ▸ he) fun m h₁ h₂ => ?_⟩
      · have := h j (Nat.le_refl _) (by simp [Ctors.count])
        rwa [beq_eq_false_iff_ne.2 (by omega)] at this
      · exact hj ▸ h m (by omega) (by simp [Ctors.count]; omega)

theorem hasCtors_lt : ∀ {cs : Ctors} {k : Nat} {xs : List Val}, Val.HasCtors cs k xs →
    k < cs.count
  | .nil, _, _, h => by simp [Val.HasCtors] at h
  | .cons _ _ _, 0, _, _ => by simp [Ctors.count]
  | .cons _ _ _, _ + 1, _, h => by
      rw [Val.HasCtors] at h
      exact Nat.succ_lt_succ (hasCtors_lt h)

theorem Rel.entriesOf {dn : String} {cs : Ctors} {k : Nat} {xs : List Val} :
    ∀ {s : Shape (.data dn cs)}, Val.HasCtors cs k xs → Rel I (.data dn cs) w (.con k xs) s →
    RelEntries I cs w k xs (Tazuna.Ask.entriesOf s)
  | .data _, _, h => by obtain ⟨_, _, hk, h⟩ := h; cases hk; exact h
  | .opaque hs e, hv, h => by
      have h := rel_opaque.1 h
      rw [toSVal] at h
      refine relEntries_ofExp (j := 0) (dataSimple hs) hv (by simpa using h) fun m _ hm => ?_
      have hk := hasCtors_lt hv
      rw [Nat.zero_add] at hm ⊢
      split
      · rename_i hc
        have hc : cs.count = 1 := by simpa using hc
        rw [show m = k by omega, beq_self_eq_true]; exact den_bool _
      · have := den_app1 (o := .tst (dtName (.data dn cs)) m) h
        simpa only [sop, beq_self_eq_true, Bool.true_and] using this

/-! ## Laying two shapes over each other -/

theorem den_iteAt {a : Atom} {c x y : Exp} {b : Bool} {v : Val} (hv : Val.Has (.atom a) v)
    (hc : Den I w c (.tf b)) (hx : b = true → Den I w x (toSVal (.atom a) v))
    (hy : b = false → Den I w y (toSVal (.atom a) v)) :
    Den I w (iteAt a c x y) (toSVal (.atom a) v) := by
  cases a
  case bool =>
    cases v <;> simp only [Val.Has] at hv
    simp only [toSVal] at hx hy ⊢
    exact den_iteS hc hx hy
  all_goals exact den_iteV hc hx hy

theorem NoEntry.entry {n : String} {fs : Fields} {r : Ctors} {c : Exp} {args : FieldShapes fs}
    {es : Entries r} (hc : Den I w c (.tf false)) (h : NoEntry I w es) :
    NoEntry I w (Entries.entry (name := n) c args es) := by
  unfold Entries.entry
  split
  · exact h
  · exact ⟨hc, h⟩

theorem relEntries_entry {n : String} {fs : Fields} {r : Ctors} {c : Exp} {args : FieldShapes fs}
    {es : Entries r} {k : Nat} {xs : List Val}
    (h : RelEntries I (.cons n fs r) w k xs (.present c args es)) :
    RelEntries I (.cons n fs r) w k xs (Entries.entry c args es) := by
  unfold Entries.entry
  split
  · rename_i hl
    cases k
    · exact absurd (h.1.lit hl) (by simp)
    · exact h.2
  · exact h

theorem NoEntry.merge {c : Exp} {b : Bool} (hc : Den I w c (.tf b)) : ∀ {cs : Ctors}
    {es gs : Entries cs}, (b = true → NoEntry I w es) → (b = false → NoEntry I w gs) →
    NoEntry I w (Entries.merge c es gs)
  | .nil, _, _, _, _ => trivial
  | .cons _ _ _, .absent es, .absent gs, h, g => by
      rw [Entries.merge]; exact NoEntry.merge (es := es) (gs := gs) hc h g
  | .cons _ _ _, .present _ _ es, .absent gs, h, g => by
      rw [Entries.merge]
      refine NoEntry.entry ?_ (NoEntry.merge (gs := gs) hc (fun e => (h e).2) g)
      simpa using den_andS (y := false) hc fun e => (h e).1
  | .cons _ _ _, .absent es, .present _ _ _, h, g => by
      rw [Entries.merge]
      refine NoEntry.entry ?_ (NoEntry.merge (es := es) hc h (fun e => (g e).2))
      simpa using den_andS (y := false) (den_negS hc) fun e => (g (by simpa using e)).1
  | .cons _ _ _, .present _ _ _, .present _ _ _, h, g => by
      rw [Entries.merge]
      exact NoEntry.entry (den_iteS hc (fun e => (h e).1) (fun e => (g e).1))
        (NoEntry.merge hc (fun e => (h e).2) (fun e => (g e).2))

theorem RelItems.len {a : Ty} {R : Reads a} : ∀ {xs : List Val} {ys : Items a},
    RelItems R w xs ys → ys.len = xs.length
  | [], .nil, _ => rfl
  | _ :: _, .cons _ _, h => congrArg (· + 1) h.2.len
  | [], .cons .., h | _ :: _, .nil, h => h.elim

theorem RelItems.zip {a : Ty} {R : Reads a} {f : Shape a → Shape a → Shape a} {b : Bool} :
    ∀ {xs : List Val} {ys zs : Items a}, ys.len = zs.len →
    (∀ x, x ∈ xs → ∀ {y z}, (b = true → R w x y) → (b = false → R w x z) → R w x (f y z)) →
    (b = true → RelItems R w xs ys) → (b = false → RelItems R w xs zs) →
    RelItems R w xs (Items.zip f ys zs)
  | [], .nil, .nil, _, _, _, _ => trivial
  | _ :: _, .nil, .nil, _, _, h, g => by cases b; exact g rfl; exact h rfl
  | [], .cons .., .cons .., _, _, h, g => by cases b; exact g rfl; exact h rfl
  | x :: _, .cons _ _, .cons _ _, hl, hf, h, g =>
      ⟨hf x (by simp) (fun e => (h e).1) (fun e => (g e).1),
        RelItems.zip (Nat.succ.inj hl) (fun x hx => hf x (by simp [hx])) (fun e => (h e).2)
          (fun e => (g e).2)⟩
  | _, .nil, .cons .., hl, _, _, _ | _, .cons .., .nil, hl, _, _, _ => by simp [Items.len] at hl

theorem RelParts.perm {a : Ty} {R : Reads a} : ∀ {xs ys : List Val} {ps : Parts a},
    RelParts I R w xs ps → xs.Perm ys → RelParts I R w ys ps
  | _, _, .nil, h, hp => by cases (h : _ = []); exact List.nil_perm.1 hp
  | _, _, .cons _ _, h, hp => by
      obtain ⟨ys, zs, hq, h⟩ := h
      exact ⟨ys, zs, hp.symm.trans hq, h⟩

theorem RelParts.app {a : Ty} {R : Reads a} : ∀ {xs ys : List Val} {ps qs : Parts a},
    RelParts I R w xs ps → RelParts I R w ys qs → RelParts I R w (xs ++ ys) (ps.app qs)
  | _, _, .nil, _, h, g => by cases (h : _ = []); exact g
  | _, ys, .cons _ _, _, h, g => by
      obtain ⟨us, vs, hq, h, hs⟩ := h
      exact ⟨us, vs ++ ys, (hq.append_right _).trans (by simp), h, hs.app g⟩

theorem RelParts.under {a : Ty} {R : Reads a} {c : Exp} (hc : Den I w c (.tf true)) :
    ∀ {xs : List Val} {ps : Parts a}, RelParts I R w xs ps → RelParts I R w xs (ps.under c)
  | _, .nil, h => h
  | _, .cons (.one _ _) _, h => by
      obtain ⟨us, vs, hq, h, hs⟩ := h
      refine ⟨us, vs, hq, ?_, hs.under hc⟩
      exact h.imp (fun ⟨u, hx, hd, hu⟩ => ⟨u, hx, by simpa using den_andS hc fun _ => hd, hu⟩)
        (fun ⟨hx, hd⟩ => ⟨hx, by simpa using den_andS hc fun _ => hd⟩)
  | _, .cons (.over _ _ _ _) _, h => by
      obtain ⟨xs, vs, hq, h, hs⟩ := h
      obtain ⟨us, hx, hn, hh, h⟩ := h
      refine ⟨xs, vs, hq, ⟨us, hx, hn, hh, fun w' y sv hw hv hy => ?_⟩, hs.under hc⟩
      exact (h w' y sv hw hv hy).imp
        (fun ⟨u, hu, he, hd, hr⟩ =>
          ⟨u, hu, he, by simpa using den_andS (hc.mono hw) fun _ => hd, hr⟩)
        (fun ⟨hu, hd⟩ => ⟨hu, by simpa using den_andS (hc.mono hw) fun _ => hd⟩)

theorem RelParts.under_none {a : Ty} {R : Reads a} {c : Exp} (hc : Den I w c (.tf false)) :
    ∀ {ps : Parts a}, RelParts I R w [] (ps.under c)
  | .nil => rfl
  | .cons (.one _ _) _ => ⟨[], [], by simp,
      .inr ⟨rfl, by simpa using den_andS (y := false) hc nofun⟩, RelParts.under_none hc⟩
  | .cons (.over _ _ _ _) _ => ⟨[], [], by simp, ⟨[], rfl, by simp, nofun, fun w' y sv hw _ _ =>
      .inr ⟨nofun, by simpa using den_andS (y := false) (hc.mono hw) nofun⟩⟩,
      RelParts.under_none hc⟩

theorem RelTable.merge {v : Ty} {R : Reads v} {k : Ty} {rows : List (Val × Val)} {c : Exp}
    {b : Bool} {h₁ h₂ : Nat → Exp → Exp} {a₁ a₂ : Nat → Exp → Shape v}
    {f : Shape v → Shape v → Shape v} (hc : Den I w c (.tf b))
    (hf : ∀ {w' e x y}, w ≤ w' → e ∈ rows → (b = true → R w' e.2 x) → (b = false → R w' e.2 y) →
      R w' e.2 (f x y))
    (h : b = true → RelTable I R k w rows h₁ a₁) (g : b = false → RelTable I R k w rows h₂ a₂) :
    RelTable I R k w rows (fun n x => Exp.iteS c (h₁ n x) (h₂ n x))
      (fun n x => f (a₁ n x) (a₂ n x)) := fun w' x sv hw hx => by
  have hc := hc.mono hw
  cases b
  · exact (g rfl w' x sv hw hx).imp
      (fun ⟨e, he, hk, hh, hr⟩ => ⟨e, he, hk, den_iteS hc nofun fun _ => hh,
        hf hw he nofun fun _ => hr⟩)
      (fun ⟨hn, hh⟩ => ⟨hn, den_iteS hc nofun fun _ => hh⟩)
  · exact (h rfl w' x sv hw hx).imp
      (fun ⟨e, he, hk, hh, hr⟩ => ⟨e, he, hk, den_iteS hc (fun _ => hh) nofun,
        hf hw he (fun _ => hr) nofun⟩)
      (fun ⟨hn, hh⟩ => ⟨hn, den_iteS hc (fun _ => hh) nofun⟩)

theorem RelList.either {a : Ty} {R : Reads a} {c : Exp} {b : Bool} {xs : List Val}
    {x y : Shape (.list a)} (hc : Den I w c (.tf b)) (h : b = true → RelList I R w xs x)
    (g : b = false → RelList I R w xs y) : RelList I R w xs (.either c x y) := by
  rw [relList_either]
  cases b
  · exact .inr ⟨hc, g rfl⟩
  · exact .inl ⟨hc, h rfl⟩

theorem RelList.merge {a : Ty} {R : Reads a} {c : Exp} {b : Bool} {xs : List Val}
    {f : Shape a → Shape a → Shape a} {x y : Shape (.list a)} (hc : Den I w c (.tf b))
    (hf : ∀ {w' u x y}, w ≤ w' → u ∈ xs → (b = true → R w' u x) → (b = false → R w' u y) →
      R w' u (f x y))
    (hx : b = true → RelList I R w xs x) (hy : b = false → RelList I R w xs y) :
    RelList I R w xs (mergeLists c f x y) := by
  have side : RelList I R w xs (.either c x y) := .either hc hx hy
  cases x with
  | «opaque» h _ => exact absurd h (simple_list a)
  | either _ _ _ => exact side
  | list ys =>
    cases y with
    | «opaque» h _ => exact absurd h (simple_list a)
    | either _ _ _ | seq _ _ => exact side
    | list zs =>
      simp only [relList_list] at hx hy
      show RelList I R w xs (if ys.len == zs.len then .list (Items.zip f ys zs) else _)
      split
      · rename_i hl
        rw [relList_list]
        exact RelItems.zip (by simpa using hl) (fun x hm _ _ => hf w.le_refl hm) hx hy
      · exact side
  | seq m₁ a₁ =>
    cases y with
    | «opaque» h _ => exact absurd h (simple_list a)
    | either _ _ _ | list _ => exact side
    | seq m₂ a₂ =>
      simp only [relList_seq] at hx hy
      show RelList I R w xs (.seq (Exp.iteV c m₁ m₂) (fun n i => f (a₁ n i) (a₂ n i)))
      rw [relList_seq]
      exact ⟨den_iteV hc (fun e => (hx e).1) (fun e => (hy e).1), fun w' x i u hw hi hd =>
        hf hw (List.mem_of_getElem? hi) (fun e => (hx e).2 w' x i u hw hi hd)
          (fun e => (hy e).2 w' x i u hw hi hd)⟩

mutual

/-- **Laid over each other, two shapes stand for the value the picked one does.** -/
theorem Rel.merge : ∀ {t : Ty} {w : World} {v : Val} {c : Exp} {b : Bool} {x y : Shape t},
    Val.Has t v → Den I w c (.tf b) → (b = true → Rel I t w v x) → (b = false → Rel I t w v y) →
    Rel I t w v (Shape.merge c x y)
  | .atom _, _, _, _, _, _, _, hv, hc, hx, hy => by
      rw [Shape.merge]; exact rel_opaque.2 (den_iteAt hv hc hx hy)
  | .data dn cs, w, v, c, b, x, y, hv, hc, hx, hy => by
      have split : Rel I (.data dn cs) w v
          (.data (Entries.merge c (Tazuna.Ask.entriesOf x) (Tazuna.Ask.entriesOf y))) := by
        obtain ⟨k, xs, rfl, hk⟩ := has_data hv
        exact ⟨k, xs, rfl, RelEntries.merge hk hc (fun e => (hx e).entriesOf hk)
          (fun e => (hy e).entriesOf hk)⟩
      cases x with
      | data _ => exact split
      | «opaque» h e₁ =>
        cases y with
        | data _ => exact split
        | «opaque» _ e₂ =>
          rw [Shape.merge]
          exact rel_opaque.2 (den_iteV hc (fun e => rel_opaque.1 (hx e))
            (fun e => rel_opaque.1 (hy e)))
  | .list a, w, v, c, b, x, y, hv, hc, hx, hy => by
      obtain ⟨xs, rfl⟩ : ∃ xs, v = .lst xs := by
        cases b
        · exact (hy rfl).imp fun _ h => h.1
        · exact (hx rfl).imp fun _ h => h.1
      have hx : b = true → RelList I (Rel I a) w xs x := fun e => by
        obtain ⟨_, h, hr⟩ := hx e; cases h; exact hr
      have hy : b = false → RelList I (Rel I a) w xs y := fun e => by
        obtain ⟨_, h, hr⟩ := hy e; cases h; exact hr
      rw [Shape.merge]
      exact ⟨xs, rfl, RelList.merge hc (fun hw hm => Rel.merge (has_list hv _ hm) (hc.mono hw)) hx hy⟩
  | .table k v, w, u, c, b, x, y, hv, hc, hx, hy => by
      cases x with | «opaque» h _ => exact absurd h (simple_table k v) | table h₁ a₁ =>
      cases y with | «opaque» h _ => exact absurd h (simple_table k v) | table h₂ a₂ =>
      obtain ⟨rows, rfl⟩ : ∃ rows, u = .tbl rows := by
        cases b
        · exact (hy rfl).imp fun _ h => h.1
        · exact (hx rfl).imp fun _ h => h.1
      have hv := (has_table hv).2.1
      rw [Shape.merge]
      exact ⟨rows, rfl, RelTable.merge hc
        (fun hw he => Rel.merge (hv _ he).2 (hc.mono hw))
        (fun e => by obtain ⟨_, h, hr⟩ := hx e; cases h; exact hr)
        (fun e => by obtain ⟨_, h, hr⟩ := hy e; cases h; exact hr)⟩
  | .bag a, w, v, c, b, x, y, _, hc, hx, hy => by
      cases x with | «opaque» h _ => exact absurd h (simple_bag a) | bag p₁ =>
      cases y with | «opaque» h _ => exact absurd h (simple_bag a) | bag p₂ =>
      rw [Shape.merge]
      cases b
      · obtain ⟨xs, rfl, h⟩ := hy rfl
        exact ⟨xs, rfl, (RelParts.under_none hc).app (RelParts.under (den_negS hc) h)⟩
      · obtain ⟨xs, rfl, h⟩ := hx rfl
        have := (RelParts.under hc h).app (RelParts.under_none (ps := p₂) (den_negS hc))
        rw [List.append_nil] at this
        exact ⟨xs, rfl, this⟩

theorem RelEntries.merge : ∀ {cs : Ctors} {w : World} {k : Nat} {xs : List Val} {c : Exp}
    {b : Bool} {es gs : Entries cs}, Val.HasCtors cs k xs → Den I w c (.tf b) →
    (b = true → RelEntries I cs w k xs es) → (b = false → RelEntries I cs w k xs gs) →
    RelEntries I cs w k xs (Entries.merge c es gs)
  | .nil, _, _, _, _, _, _, _, hv, _, _, _ => by simp [Val.HasCtors] at hv
  | .cons _ _ _, _, 0, _, _, b, .absent _, .absent _, _, _, h, g => by
      cases b; exact (g rfl).elim; exact (h rfl).elim
  | .cons _ _ _, _, 0, _, _, b, .present _ _ es, .absent gs, _, hc, h, g => by
      cases b
      · exact (g rfl).elim
      · rw [Entries.merge]
        obtain ⟨h₁, h₂, h₃⟩ := h rfl
        have := den_andS hc fun _ => h₁
        exact relEntries_entry
          ⟨this, h₂, NoEntry.merge (gs := gs) hc (fun _ => h₃) nofun⟩
  | .cons _ _ _, _, 0, _, _, b, .absent es, .present _ _ gs, _, hc, h, g => by
      cases b
      · rw [Entries.merge]
        obtain ⟨h₁, h₂, h₃⟩ := g rfl
        have := den_andS (den_negS hc) fun _ => h₁
        exact relEntries_entry
          ⟨this, h₂, NoEntry.merge (es := es) hc nofun (fun _ => h₃)⟩
      · exact (h rfl).elim
  | .cons _ _ _, _, 0, _, _, _, .present _ _ es, .present _ _ gs, hv, hc, h, g => by
      rw [Val.HasCtors] at hv
      rw [Entries.merge]
      have := den_iteS hc (fun e => (h e).1) (fun e => (g e).1)
      exact relEntries_entry ⟨this,
        RelFields.merge hv hc (fun e => (h e).2.1) (fun e => (g e).2.1),
        NoEntry.merge hc (fun e => (h e).2.2) (fun e => (g e).2.2)⟩
  | .cons _ _ _, _, _ + 1, _, _, _, .absent es, .absent gs, hv, hc, h, g => by
      rw [Val.HasCtors] at hv
      rw [Entries.merge]
      exact RelEntries.merge (es := es) (gs := gs) hv hc h g
  | .cons _ _ _, _, _ + 1, _, _, _, .present _ _ es, .absent gs, hv, hc, h, g => by
      rw [Val.HasCtors] at hv
      rw [Entries.merge]
      have := den_andS (y := false) hc fun e => (h e).1
      rw [Bool.and_false] at this
      exact relEntries_entry ⟨this, RelEntries.merge (gs := gs) hv hc (fun e => (h e).2) g⟩
  | .cons _ _ _, _, _ + 1, _, _, _, .absent es, .present _ _ gs, hv, hc, h, g => by
      rw [Val.HasCtors] at hv
      rw [Entries.merge]
      have := den_andS (y := false) (den_negS hc) fun e => (g (by simpa using e)).1
      rw [Bool.and_false] at this
      exact relEntries_entry ⟨this, RelEntries.merge (es := es) hv hc h (fun e => (g e).2)⟩
  | .cons _ _ _, _, _ + 1, _, _, _, .present _ _ es, .present _ _ gs, hv, hc, h, g => by
      rw [Val.HasCtors] at hv
      rw [Entries.merge]
      have := den_iteS hc (fun e => (h e).1) (fun e => (g e).1)
      exact relEntries_entry ⟨this,
        RelEntries.merge hv hc (fun e => (h e).2) (fun e => (g e).2)⟩

theorem RelFields.merge : ∀ {fs : Fields} {w : World} {xs : List Val} {c : Exp} {b : Bool}
    {ys zs : FieldShapes fs}, Val.HasFields fs xs → Den I w c (.tf b) →
    (b = true → RelFields I fs w xs ys) → (b = false → RelFields I fs w xs zs) →
    RelFields I fs w xs (FieldShapes.merge c ys zs)
  | .nil, _, _, _, b, _, _, _, _, h, g => by cases b; exact g rfl; exact h rfl
  | .cons _ _ _, _, [], _, _, _, _, hv, _, _, _ => by simp [Val.HasFields] at hv
  | .cons _ _ _, _, _ :: _, _, _, .cons _ _, .cons _ _, hv, hc, h, g => by
      rw [Val.HasFields] at hv
      rw [FieldShapes.merge]
      exact ⟨Rel.merge hv.1 hc (fun e => (h e).1) (fun e => (g e).1),
        RelFields.merge hv.2 hc (fun e => (h e).2) (fun e => (g e).2)⟩

end

end Tazuna.Ask
