import Tazuna.Semantics.Value

namespace Tazuna.Ir

mutual
/-- The values a pattern binds, the first binding innermost, when it matches. -/
def Pat.match {t : Ty} {Δ : List Ty} : Pat t Δ → t.den → Option (Ty.dens Δ)
  | .wild, _ => some ()
  | .bind, x => some (x, ())
  | .int n, x => if @BEq.beq Int _ x n then some () else none
  | .str s, x => if @BEq.beq Str _ x s then some () else none
  | .bool b, x => if Ty.toBool x == b then some () else none
  | .tuple ps, x => Pats.match ps x
  | .ctor v ps, x => (Alts.proj x v).bind (Pats.match ps)
  | .as p, x => (Pat.match p x).map fun δ => Dens.append δ (x, ())
def Pats.match {ts : List Ty} {Δ : List Ty} : Pats ts Δ → Ty.dens ts → Option (Ty.dens Δ)
  | .nil, () => some ()
  | .cons p ps, (x, xs) => (Pat.match p x).bind fun a => (Pats.match ps xs).map fun b => Dens.append a b
end

namespace Shape

mutual
/-- The values a shape stands for. A literal stands for none, so the check never counts on one. -/
def Matches : (t : Ty) → Shape → t.den → Prop
  | _, .any, _ => True
  | _, .lit, _ => False
  | .tuple ts, .ctor k args, x => k = 0 ∧ MatchesAll ts args x
  | .adt _ _ vs, .ctor k args, x => MatchesAlt vs k args x
  | .bool, .ctor k args, x => args = [] ∧ k = if Ty.toBool x then 0 else 1
  | .int, .ctor .., _ | .str, .ctor .., _ | .list _, .ctor .., _ | .fn .., .ctor .., _ | .param _, .ctor .., _
  | .bag _, .ctor .., _ | .table .., .ctor .., _ | .point _, .ctor .., _ | .id, .ctor .., _
  | .dsl .., .ctor .., _ | .span, .ctor .., _ => False
def MatchesAll : (ts : List Ty) → List Shape → Ty.dens ts → Prop
  | [], [], _ => True
  | t :: ts, s :: ss, (x, xs) => Matches t s x ∧ MatchesAll ts ss xs
  | [], _ :: _, _ | _ :: _, [], _ => False
def MatchesAlt : (vs : List (Alt Ty)) → Nat → List Shape → Ty.alts vs → Prop
  | ⟨_, fs⟩ :: _, 0, args, .inl x => MatchesFields fs args x
  | _ :: vs, k + 1, args, .inr x => MatchesAlt vs k args x
  | _ :: _, 0, _, .inr _ | _ :: _, _ + 1, _, .inl _ => False
def MatchesFields : (fs : List (Field Ty)) → List Shape → Ty.fdens fs → Prop
  | [], [], _ => True
  | ⟨_, t⟩ :: ts, s :: ss, (x, xs) => Matches t s x ∧ MatchesFields ts ss xs
  | [], _ :: _, _ | _ :: _, [], _ => False
end

theorem matches_any : {t : Ty} → (x : t.den) → Matches t .any x
  | .int, _ | .str, _ | .bool, _ | .list _, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _
  | .bag _, _ | .table .., _ | .point _, _ | .id, _ | .dsl .., _ | .span, _ => trivial

theorem matches_bool {k : Nat} {args : List Shape} {x : Ty.bool.den} :
    MatchesAlt Ty.boolAlts k args (if Ty.toBool x then .inl () else .inr (.inl ())) → Matches .bool (.ctor k args) x := by
  cases x <;> rcases k with _ | _ | _ <;> cases args <;> simp [Ty.boolAlts, MatchesAlt, MatchesFields, Matches, Ty.toBool]

theorem matchesFields_iff : (fs : List (Field Ty)) → (args : List Shape) → (y : Ty.dens (fs.map Field.ty)) →
    MatchesFields fs args (Fields.ofDens y) ↔ MatchesAll (fs.map Field.ty) args y
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => Iff.rfl
  | ⟨_, _⟩ :: fs, _ :: ss, (_, xs) => and_congr Iff.rfl (matchesFields_iff fs ss xs)

theorem matchesAlt_inj : {vs : List (Alt Ty)} → (v : Fin vs.length) → (args : List Shape) →
    (y : Ty.dens (vs.get v).tys) → MatchesAll (vs.get v).tys args y → MatchesAlt vs v.val args (Alts.inj v y)
  | ⟨_, fs⟩ :: _, ⟨0, _⟩, args, y, h => (matchesFields_iff fs args y).2 h
  | _ :: _, ⟨k + 1, hk⟩, args, y, h => matchesAlt_inj (vs := _) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ args y h

theorem proj_of_matchesAlt : {vs : List (Alt Ty)} → (v : Fin vs.length) → (args : List Shape) →
    (x : Ty.alts vs) → MatchesAlt vs v.val args x → ∃ y, Alts.proj x v = some y ∧ MatchesAll (vs.get v).tys args y
  | ⟨_, fs⟩ :: _, ⟨0, _⟩, args, .inl y, h =>
    ⟨_, rfl, (matchesFields_iff fs args (Fields.toDens y)).1 ((Fields.ofDens_toDens y).symm ▸ h)⟩
  | _ :: _, ⟨k + 1, hk⟩, args, .inr x, h => proj_of_matchesAlt (vs := _) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ args x h
  | _ :: _, ⟨0, _⟩, _, .inr _, h => nomatch h
  | _ :: _, ⟨_ + 1, _⟩, _, .inl _, h => nomatch h

end Shape

mutual
theorem Pat.match_of_matches {t : Ty} {Δ : List Ty} :
    (p : Pat t Δ) → (x : t.den) → Shape.Matches t p.shape x → (p.match x).isSome
  | .wild, _, _ => rfl
  | .bind, _, _ => rfl
  | .int _, _, h => nomatch h
  | .str _, _, h => nomatch h
  | .bool b, x, h => by
    cases b <;> cases hx : Ty.toBool x <;> simp_all [Pat.shape, Shape.Matches, Pat.match, Option.isSome]
  | .tuple ps, x, h => by
    simp only [Pat.shape, Shape.Matches] at h
    simp only [Pat.match]
    exact Pats.match_of_matches ps x h.2
  | .ctor v ps, x, h => by
    simp only [Pat.shape, Shape.Matches] at h
    obtain ⟨y, hy, hm⟩ := Shape.proj_of_matchesAlt v _ x h
    simp only [Pat.match, hy, Option.bind_some]
    exact Pats.match_of_matches ps y hm
  | .as p, x, h => by
    simp only [Pat.shape] at h
    have := Pat.match_of_matches p x h
    simp only [Pat.match, Option.isSome_map]
    exact this
theorem Pats.match_of_matches {ts : List Ty} {Δ : List Ty} :
    (ps : Pats ts Δ) → (xs : Ty.dens ts) → Shape.MatchesAll ts ps.shapes xs → (ps.match xs).isSome
  | .nil, (), _ => rfl
  | .cons p ps, (x, xs), h => by
    simp only [Pats.shapes, Shape.MatchesAll] at h
    have h1 := Pat.match_of_matches p x h.1
    have h2 := Pats.match_of_matches ps xs h.2
    simp only [Pats.match]
    cases e1 : p.match x with
    | none => simp [e1] at h1
    | some a =>
      cases e2 : ps.match xs with
      | none => simp [e2] at h2
      | some b => simp
end

theorem Ty.size_pos : (t : Ty) → 0 < t.size
  | .tuple _ | .adt _ _ _ => by simp only [Ty.size]; omega
  | .int | .str | .bool | .list _ | .bag _ | .table _ _ | .fn _ _ | .param _ | .point _ | .span | .id | .dsl _ _ => by
    simp [Ty.size]

theorem Ty.sizes_append : (a b : List Ty) → Ty.sizes (a ++ b) = Ty.sizes a + Ty.sizes b
  | [], _ => by simp [Ty.sizes]
  | t :: a, b => by simp only [List.cons_append, Ty.sizes, Ty.sizes_append a b]; omega

theorem Ty.sizeFields_eq : (fs : List (Field Ty)) → Ty.sizeFields fs = Ty.sizes (fs.map Field.ty)
  | [] => rfl
  | ⟨_, t⟩ :: fs => by simp only [Ty.sizeFields, List.map, Ty.sizes, Ty.sizeFields_eq fs]

theorem Ty.sizes_le_sizess : (vs : List (Alt Ty)) → ∀ a ∈ vs, Ty.sizes a.tys ≤ Ty.sizess vs
  | [], _, h => by cases h
  | ⟨_, fs⟩ :: vs, a, h => by
    simp only [Ty.sizess, Ty.sizeFields_eq]
    rcases List.mem_cons.1 h with rfl | h
    · simp [Alt.tys]
    · have := Ty.sizes_le_sizess vs a h; omega

namespace Shape

theorem matchesAll_append : {fs ts : List Ty} → (A B : List Shape) → (y : Ty.dens fs) → (xs : Ty.dens ts) →
    A.length = fs.length → MatchesAll (fs ++ ts) (A ++ B) (Dens.append y xs) →
    MatchesAll fs A y ∧ MatchesAll ts B xs
  | [], _, [], _, (), _, _, h => ⟨trivial, h⟩
  | _ :: _, _, a :: A, B, (y, ys), xs, hl, h => by
    simp only [List.cons_append, Dens.append, MatchesAll] at h ⊢
    have := matchesAll_append A B ys xs (by simpa using hl) h.2
    exact ⟨⟨h.1, this.1⟩, this.2⟩
  | [], _, _ :: _, _, _, _, hl, _ => nomatch hl
  | _ :: _, _, [], _, _, _, hl, _ => nomatch hl

theorem specialize_sound {t : Ty} {fs ts : List Ty} (k : Nat) (x : t.den) (y : Ty.dens fs) (xs : Ty.dens ts)
    (hx : ∀ args, args.length = fs.length → MatchesAll fs args y → Matches t (.ctor k args) x) :
    (rows : List (List Shape)) → (row' : List Shape) → row' ∈ specialize k fs.length rows →
    MatchesAll (fs ++ ts) row' (Dens.append y xs) → ∃ row ∈ rows, MatchesAll (t :: ts) row (x, xs)
  | [], _, hm, _ => nomatch hm
  | (.any :: rest) :: rows, row', hm, h => by
    simp only [specialize, List.mem_cons] at hm
    rcases hm with rfl | hm
    · have := matchesAll_append _ rest y xs (by simp) h
      exact ⟨.any :: rest, by simp, matches_any x, this.2⟩
    · obtain ⟨row, hr, hmr⟩ := specialize_sound k x y xs hx rows row' hm h
      exact ⟨row, by simp [hr], hmr⟩
  | (.ctor j args :: rest) :: rows, row', hm, h => by
    simp only [specialize] at hm
    split at hm
    · rename_i hj
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · have := matchesAll_append args rest y xs hj.2 h
        refine ⟨.ctor j args :: rest, by simp, ?_, this.2⟩
        rw [hj.1]
        exact hx args hj.2 this.1
      · obtain ⟨row, hr, hmr⟩ := specialize_sound k x y xs hx rows row' hm h
        exact ⟨row, by simp [hr], hmr⟩
    · obtain ⟨row, hr, hmr⟩ := specialize_sound k x y xs hx rows row' hm h
      exact ⟨row, by simp [hr], hmr⟩
  | [] :: rows, row', hm, h | (.lit :: _) :: rows, row', hm, h => by
    simp only [specialize] at hm
    obtain ⟨row, hr, hmr⟩ := specialize_sound k x y xs hx rows row' hm h
    exact ⟨row, by simp [hr], hmr⟩

theorem dflt_sound {t : Ty} {ts : List Ty} (x : t.den) (xs : Ty.dens ts) :
    (rows : List (List Shape)) → (row' : List Shape) → row' ∈ dflt rows → MatchesAll ts row' xs →
    ∃ row ∈ rows, MatchesAll (t :: ts) row (x, xs)
  | [], _, hm, _ => nomatch hm
  | (.any :: rest) :: rows, row', hm, h => by
    simp only [dflt, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨.any :: row', by simp, matches_any x, h⟩
    · obtain ⟨row, hr, hmr⟩ := dflt_sound x xs rows row' hm h
      exact ⟨row, by simp [hr], hmr⟩
  | [] :: rows, row', hm, h | (.lit :: _) :: rows, row', hm, h | (.ctor .. :: _) :: rows, row', hm, h => by
    simp only [dflt] at hm
    obtain ⟨row, hr, hmr⟩ := dflt_sound x xs rows row' hm h
    exact ⟨row, by simp [hr], hmr⟩

theorem eachVariant_get (c : List (List Shape) → List Ty → Bool) (rows : List (List Shape)) (ts : List Ty) :
    (k : Nat) → (vs : List (Alt Ty)) → eachVariant c rows ts k vs = true → (v : Fin vs.length) →
    c (specialize (k + v.val) (vs.get v).tys.length rows) ((vs.get v).tys ++ ts) = true
  | _, [], _, v => v.elim0
  | k, _ :: _, h, ⟨0, _⟩ => by
    simp only [eachVariant, Bool.and_eq_true] at h
    simpa using h.1
  | k, _ :: vs, h, ⟨j + 1, hj⟩ => by
    simp only [eachVariant, Bool.and_eq_true] at h
    have := eachVariant_get c rows ts (k + 1) vs h.2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    simp only [List.get_cons_succ]
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact this


theorem eachVariant_congr {c c' : List (List Shape) → List Ty → Bool} {rows : List (List Shape)} {ts : List Ty} :
    (k : Nat) → (vs : List (Alt Ty)) → (∀ a ∈ vs, ∀ r, c r (a.tys ++ ts) = c' r (a.tys ++ ts)) →
    eachVariant c rows ts k vs = eachVariant c' rows ts k vs
  | _, [], _ => rfl
  | k, a :: vs, h => by
    simp only [eachVariant, h a (List.mem_cons_self ..),
      eachVariant_congr (k + 1) vs fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- Each step takes the first type off and puts back parts of it, so the stack's size falls by one: fuel as large as
the size gives the answer every larger fuel gives. -/
theorem covers_succ : (n : Nat) → (rows : List (List Shape)) → (ts : List Ty) → Ty.sizes ts ≤ n →
    covers (n + 1) rows ts = covers n rows ts
  | _, rows, [], _ => by simp [covers]
  | 0, _, t :: ts, h => by have := Ty.size_pos t; simp only [Ty.sizes] at h; omega
  | n + 1, rows, t :: ts, h => by
    simp only [Ty.sizes] at h
    cases t with
    | adt i args vs =>
      simp only [covers]
      refine eachVariant_congr 0 vs fun a ha r => covers_succ n r _ ?_
      have := Ty.sizes_le_sizess vs a ha
      simp only [Ty.size] at h
      rw [Ty.sizes_append]; omega
    | bool =>
      simp only [covers]
      refine eachVariant_congr 0 _ fun a ha r => covers_succ n r _ ?_
      simp only [Ty.boolAlts, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp [Alt.tys, Ty.size] at h ⊢ <;> omega
    | tuple us =>
      simp only [covers]
      refine covers_succ n _ _ ?_
      simp only [Ty.size] at h
      rw [Ty.sizes_append]; omega
    | int | str | list _ | bag _ | table _ _ | fn _ _ | param _ | point _ | span | id | dsl _ _ =>
      simp only [covers]
      exact covers_succ n _ _ (by simp only [Ty.size] at h; omega)

theorem covers_stable {rows : List (List Shape)} {ts : List Ty} : (n : Nat) → Ty.sizes ts ≤ n →
    covers n rows ts = covers (Ty.sizes ts) rows ts
  | n, h => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero => rfl
    | succ d ih => rw [← Nat.add_assoc, covers_succ _ rows ts (by omega), ih (by omega)]

theorem covers_sound : (fuel : Nat) → (rows : List (List Shape)) → (ts : List Ty) → covers fuel rows ts = true →
    (xs : Ty.dens ts) → ∃ row ∈ rows, MatchesAll ts row xs
  | _, rows, [], h, () => by
    simp only [covers, List.any_eq_true] at h
    obtain ⟨row, hr, he⟩ := h
    cases row with
    | nil => exact ⟨[], hr, trivial⟩
    | cons => simp at he
  | 0, _, _ :: _, h, _ => by simp [covers] at h
  | n + 1, rows, .adt i args vs :: ts, h, (x, xs) => by
    simp only [covers] at h
    have hv := eachVariant_get (covers n) rows ts 0 vs h (Alts.view x).1
    rw [Nat.zero_add] at hv
    obtain ⟨row', hr', hm'⟩ := covers_sound n _ _ hv (Dens.append (Alts.view x).2 xs)
    refine specialize_sound (t := .adt i args vs) _ x (Alts.view x).2 xs ?_ rows row' hr' hm'
    intro as _ hm
    have := matchesAlt_inj (Alts.view x).1 as _ hm
    have e : Alts.inj (Alts.view x).1 (Alts.view x).2 = x := Alts.inj_view (vs := vs) x
    simp only [Matches]
    rw [e] at this
    exact this
  | n + 1, rows, .bool :: ts, h, (x, xs) => by
    simp only [covers] at h
    let a : Ty.alts Ty.boolAlts := if Ty.toBool x then .inl () else .inr (.inl ())
    have hv := eachVariant_get (covers n) rows ts 0 Ty.boolAlts h (Alts.view a).1
    rw [Nat.zero_add] at hv
    obtain ⟨row', hr', hm'⟩ := covers_sound n _ _ hv (Dens.append (Alts.view a).2 xs)
    refine specialize_sound (t := .bool) _ x (Alts.view a).2 xs ?_ rows row' hr' hm'
    intro as _ hm
    have := matchesAlt_inj (Alts.view a).1 as _ hm
    rw [Alts.inj_view a] at this
    exact matches_bool this
  | n + 1, rows, .tuple us :: ts, h, (x, xs) => by
    simp only [covers] at h
    obtain ⟨row', hr', hm'⟩ := covers_sound n _ _ h (Dens.append (a := us) (b := ts) x xs)
    exact specialize_sound (t := .tuple us) 0 x x xs (fun as _ hm => ⟨rfl, hm⟩) rows row' hr' hm'
  | n + 1, rows, .int :: ts, h, (x, xs) | n + 1, rows, .str :: ts, h, (x, xs)
  | n + 1, rows, .list _ :: ts, h, (x, xs) | n + 1, rows, .fn .. :: ts, h, (x, xs)
  | n + 1, rows, .param _ :: ts, h, (x, xs) | n + 1, rows, .bag _ :: ts, h, (x, xs)
  | n + 1, rows, .table .. :: ts, h, (x, xs) | n + 1, rows, .point _ :: ts, h, (x, xs)
  | n + 1, rows, .id :: ts, h, (x, xs) | n + 1, rows, .dsl .. :: ts, h, (x, xs) | n + 1, rows, .span :: ts, h, (x, xs) => by
    simp only [covers] at h
    obtain ⟨row', hr', hm'⟩ := covers_sound n _ _ h xs
    exact dflt_sound x xs rows row' hr' hm'

end Shape

/-- `exhaustive?`'s fuel is enough: a case it refuses is refused at every larger fuel, so the refusal is never the
fuel's. -/
theorem exhaustive?_none {t : Ty} {sh : List Shape} (h : exhaustive? t sh = none) {n : Nat} (hn : t.size ≤ n) :
    Shape.covers n (sh.map fun s => [s]) [t] = false := by
  unfold exhaustive? at h
  split at h
  · cases h
  · rename_i hc
    have hs : Ty.sizes [t] = t.size := by simp [Ty.sizes]
    rw [Shape.covers_stable n (by omega), ← Shape.covers_stable (t.size + 1) (by omega)]
    simpa using hc

theorem Exhaustive.sound {t : Ty} {sh : List Shape} (h : Exhaustive t sh) (x : t.den) :
    ∃ s ∈ sh, Shape.Matches t s x := by
  obtain ⟨fuel, hc⟩ := h
  obtain ⟨row, hr, hm⟩ := Shape.covers_sound fuel _ [t] hc (x, ())
  simp only [List.mem_map] at hr
  obtain ⟨s, hs, rfl⟩ := hr
  exact ⟨s, hs, hm.1⟩

end Tazuna.Ir
