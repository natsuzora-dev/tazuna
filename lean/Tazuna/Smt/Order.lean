import Tazuna.Smt.Wf
import Tazuna.Semantics.Order

/-! The canonical order as terms: for two terms of a type, whether the first comes before the second and whether no
later, in Erlang term order (`Tazuna.Semantics.Order`). Ints and dates compare as numbers, strings by code points
(`str.<`), ids fresh before named, tuples and records of one variant field by field, and an enumeration by its
variants' atoms, an order fixed before any solver runs. Other types (bags, tables, lists, variants with fields among
others) have no order term. `ordOf_rel` proves the terms denote the order on the values the terms denote, so a step
encoding that orders instances by these terms orders them as the step does. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- The condition that never holds. -/
def ff : TTerm .bool := .bool false

/-- Two orders combined lexicographically: before when the first is, or when it ties and the second is. -/
def lexT (a b : TTerm .bool × TTerm .bool) : TTerm .bool × TTerm .bool :=
  let eq := TTerm.and a.2 (.not a.1)
  (.or a.1 (.and eq b.1), .or a.1 (.and eq b.2))

/-- The rank of `s` among the strings `S`: how many of them come before it. -/
def rank (S : List String) (s : String) : Int := ((S.filter (· < s)).length : Int)

theorem rank_lt {S : List String} {s t : String} (hs : s ∈ S) (h : s < t) : rank S s < rank S t := by
  unfold rank
  have e : (S.filter (· < t)).filter (· < s) = S.filter (· < s) := by
    rw [List.filter_filter]
    congr 1; funext x
    by_cases hx : x < s
    · simp [hx, String.lt_trans hx h]
    · simp [hx]
  have hl := List.length_eq_countP_add_countP (fun x => decide (x < s)) (l := S.filter (· < t))
  simp only [List.countP_eq_length_filter, e] at hl
  have hm : s ∈ (S.filter (· < t)).filter (fun x => decide ¬ (decide (x < s) = true)) := by
    simp [List.mem_filter, hs, h]
  have hp := List.length_pos_of_mem hm
  omega

theorem rank_lt_iff {S : List String} {s t : String} (hs : s ∈ S) (ht : t ∈ S) : rank S s < rank S t ↔ s < t := by
  refine ⟨fun h => ?_, rank_lt hs⟩
  by_cases hst : s < t
  · exact hst
  · by_cases hts : t < s
    · exact absurd (rank_lt ht hts) (by omega)
    · rw [String.le_antisymm hts hst] at h; omega

theorem rank_inj {S : List String} {s t : String} (hs : s ∈ S) (ht : t ∈ S) (h : rank S s = rank S t) : s = t := by
  by_cases hst : s < t
  · exact absurd (rank_lt hs hst) (by omega)
  · by_cases hts : t < s
    · exact absurd (rank_lt ht hts) (by omega)
    · exact String.le_antisymm hts hst

/-- The term of `rs` at the index of the variant `z` is, counting from `k`: `isK k z` says `z` is variant `k`. -/
def byVariantT {s : SmtSort} (isK : Nat → TTerm s → TTerm .bool) (z : TTerm s) : List (TTerm .int) → Nat → TTerm .int
  | [], _ => .int 0
  | [r], _ => r
  | r :: r' :: rs, k => .ite (isK k z) r (byVariantT isK z (r' :: rs) (k + 1))

/-- An enumeration's order: `isK k x` says `x` is variant `k`, and variants compare by their atoms `ats`, as the
atoms' ranks among them. -/
def enumOrd {s : SmtSort} (isK : Nat → TTerm s → TTerm .bool) (ats : List String) (x y : TTerm s) :
    TTerm .bool × TTerm .bool :=
  let r z := byVariantT isK z (ats.map fun a => .int (rank ats a)) 0
  (.lt (r x) (r y), .le (r x) (r y))

/-- An id's order: fresh ids by their step's counter, then their label, before named ones, which compare by name. -/
def idOrd (d : Nat) (x y : TTerm (.dt d)) : TTerm .bool × TTerm .bool :=
  let fx := TTerm.is d 0 x
  let fy := TTerm.is d 0 y
  let sx : TTerm .int := .sel d 0 0 x
  let sy : TTerm .int := .sel d 0 0 y
  let ix : TTerm .str := .sel d 0 1 x
  let iy : TTerm .str := .sel d 0 1 y
  let fr := lexT (.lt sx sy, .le sx sy) (.slt ix iy, .or (.slt ix iy) (.eq ix iy))
  let nx : TTerm .str := .sel d 1 0 x
  let ny : TTerm .str := .sel d 1 0 y
  (.ite fx (.ite fy fr.1 tt) (.ite fy ff (.slt nx ny)),
   .ite fx (.ite fy fr.2 tt) (.ite fy ff (.or (.slt nx ny) (.eq nx ny))))

/-- Whether Bool's value `x` is variant `k`: True is variant 0. -/
def boolIs (k : Nat) (x : TTerm .bool) : TTerm .bool := if k = 0 then x else .not x

section
variable (L : Layout) (T : List TypeDecl)

mutual
/-- The canonical order of `t` as terms: for `x` and `y`, whether `x` comes before `y`, and whether no later; none when
`t` has no order term, a fact of the type alone. -/
def ordOf? : (t : Ty) → Option (TTerm (L.sort t) → TTerm (L.sort t) → TTerm .bool × TTerm .bool)
  | .int | .point _ | .span => some fun x y => (.lt x y, .le x y)
  | .str => some fun x y => (.slt x y, .or (.slt x y) (.eq x y))
  | .id => (L.find? .id).map fun _ => idOrd (L.dtOf .id)
  | .tuple ts => (L.find? (.tuple ts)).bind fun _ => ordFields? (L.dtOf (.tuple ts)) ts 0
  | .bool => some (enumOrd boolIs ["true", "false"])
  | .adt i a [fs] => (L.find? (.adt i a [fs])).bind fun _ => ordFields? (L.dtOf (.adt i a [fs])) fs 0
  | .adt i a vs =>
    if vs.all (·.isEmpty) then (L.find? (.adt i a vs)).map fun _ =>
      enumOrd (TTerm.is (L.dtOf (.adt i a vs))) ((List.range vs.length).map (atomAt (variantsAt T i)))
    else none
  | _ => none
/-- The fields of constructor 0 of datatype `d` from field `j` on, compared in order. -/
def ordFields? (d : Nat) : List Ty → Nat → Option (TTerm (.dt d) → TTerm (.dt d) → TTerm .bool × TTerm .bool)
  | [], _ => some fun _ _ => (ff, tt)
  | t :: ts, j => do
    let a ← ordOf? t
    let b ← ordFields? d ts (j + 1)
    pure fun x y => lexT (a (.sel d 0 j x) (.sel d 0 j y)) (b x y)
end

end

/-! The terms denote the order. -/

section
variable {M : Model}

/-- What the pair of terms says of an order `o`: before, and no later. -/
def OrdDen (M : Model) (p : TTerm .bool × TTerm .bool) (o : Ordering) : Prop :=
  p.1.raw.denote M = .bool (o == .lt) ∧ p.2.raw.denote M = .bool o.isLE

theorem lexT_den {a b : TTerm .bool × TTerm .bool} {o o' : Ordering} (ha : OrdDen M a o) (hb : OrdDen M b o') :
    OrdDen M (lexT a b) (o.then o') := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb
  simp only [OrdDen, lexT, TTerm.or, TTerm.and, TTerm.not, Term.denote, h1, h2, h3, h4, Val.toBool]
  cases o <;> cases o' <;> exact ⟨rfl, rfl⟩

theorem string_cmp (a b : String) : (compare a b == .lt) = decide (a < b) ∧ (compare a b).isLE = decide (a < b ∨ a = b) := by
  simp only [compare, String.compare, compareOfLessAndEq]
  by_cases h : a < b
  · simp [h]
  · by_cases e : a = b <;> simp [h, e]

theorem int_cmp (a b : Int) : (compare a b == .lt) = decide (a < b) ∧ (compare a b).isLE = decide (a ≤ b) := by
  simp only [compare, compareOfLessAndEq]
  by_cases h : a < b
  · simp [h]; omega
  · by_cases e : a = b
    · simp [e]
    · simp [h, e]; omega

theorem byVariantT_den {s : SmtSort} {isK : Nat → TTerm s → TTerm .bool} {z : TTerm s} {n kz : Nat}
    (hz : ∀ k < n, (isK k z).raw.denote M = .bool (k == kz)) : (rs : List (TTerm .int)) → (k : Nat) → (h1 : k ≤ kz) →
    (h2 : kz < k + rs.length) → k + rs.length ≤ n → (byVariantT isK z rs k).raw.denote M = (rs[kz - k]'(by omega)).raw.denote M
  | [], _, h1, h2, _ => absurd h2 (by simp; omega)
  | [r], k, h1, h2, _ => by
    obtain rfl : kz = k := by simp at h2; omega
    simp [byVariantT]
  | r :: r' :: rs, k, h1, h2, h3 => by
    simp only [List.length_cons] at h2 h3
    simp only [byVariantT, TTerm.ite, Term.denote, hz k (by omega), Val.toBool]
    by_cases e : k = kz
    · subst e; simp
    · rw [ite_eq_right (by simpa using e), byVariantT_den hz (r' :: rs) (k + 1) (by omega) (by simp; omega) (by simp; omega)]
      have hj : kz - k = kz - (k + 1) + 1 := by omega
      simp only [hj, List.getElem_cons_succ]

theorem enumOrd_den {s : SmtSort} {isK : Nat → TTerm s → TTerm .bool} {x y : TTerm s} {kx ky : Nat} (ats : List String)
    (hkx : kx < ats.length) (hky : ky < ats.length)
    (hx : ∀ k < ats.length, (isK k x).raw.denote M = .bool (k == kx))
    (hy : ∀ k < ats.length, (isK k y).raw.denote M = .bool (k == ky)) :
    OrdDen M (enumOrd isK ats x y) (compare ats[kx] ats[ky]) := by
  have hr {z kz} (hkz : kz < ats.length) (hz : ∀ k < ats.length, (isK k z).raw.denote M = .bool (k == kz)) :
      (byVariantT isK z (ats.map fun a => .int (rank ats a)) 0).raw.denote M = .int (rank ats ats[kz]) := by
    rw [byVariantT_den hz _ 0 (Nat.zero_le _) (by simpa using hkz) (by simp)]
    simp [Term.denote]
  have mx := List.getElem_mem hkx
  have my := List.getElem_mem hky
  simp only [OrdDen, enumOrd, TTerm.lt, TTerm.le, Term.denote, hr hkx hx, hr hky hy, Val.toInt, (string_cmp _ _).1, (string_cmp _ _).2,
    rank_lt_iff mx my, Int.le_iff_lt_or_eq]
  by_cases h : ats[kx] = ats[ky]
  · simp [h]
  · simp only [h, or_false]
    refine ⟨trivial, ?_⟩
    exact congrArg Val.bool (decide_eq_decide.2 ⟨fun h' => h'.elim id (fun e => absurd (rank_inj mx my e) h), .inl⟩)

/-- An enumeration's value is its variant's constructor without fields, and its term the variant's atom. -/
theorem enum_rel (L : Layout) (T : List TypeDecl) (decl : List Variant) (d i : Nat) (a : List Ty) : (k0 : Nat) → (vs : List (List Ty)) →
    vs.all (·.isEmpty) = true → (x : (Ty.semAltsWith Dsl.base vs).1) → (h : (Ty.adt i a vs).isData = true) →
    (v : Val) → RelAlts L d k0 vs (Ty.up (.adt i a vs) h x) v →
    ∃ k < vs.length, v = .ctor d (k0 + k) [] ∧ Ty.erlAlts T decl k0 vs x = .atom (atomAt decl (k0 + k))
  | _, [], _, x, _, _, _ => nomatch x
  | k0, [] :: vs, he, .inl u, h, v, hv => by
    have e := Ty.up_inl i a [] vs h rfl u
    erw [e] at hv
    obtain ⟨vals, rfl, hvals⟩ := hv
    simp only [RelWiths] at hvals; subst hvals
    exact ⟨0, by simp, rfl, rfl⟩
  | k0, [] :: vs, he, .inr y, h, v, hv => by
    have hvs : (Ty.adt i a vs).isData = true := by simpa [Ty.isData, Ty.isDatass, Ty.isDatas] using h
    rw [Ty.up_inr i a [] vs h hvs] at hv
    obtain ⟨k, hk, rfl, he'⟩ := enum_rel L T decl d i a (k0 + 1) vs (by simpa using he) y hvs v hv
    exact ⟨k + 1, by simp; omega, by rw [show k0 + (k + 1) = k0 + 1 + k by omega], by
      simp only [Ty.erlAlts]; rw [he', show k0 + (k + 1) = k0 + 1 + k by omega]⟩
  | _, (_ :: _) :: _, he, _, _, _, _ => by simp at he

theorem erls_length (T : List TypeDecl) : (ts : List Ty) → (x : (Ty.semsWith Dsl.base ts).1) →
    (Ty.erls T ts x).length = ts.length
  | [], () => rfl
  | _ :: ts, (_, xs) => by simp [Ty.erls, erls_length T ts xs]

theorem val_str_beq (a b : Str) : (Val.str a == Val.str b) = decide (a.1 = b.1) := by
  show Val.beq _ _ = _
  simp only [Val.beq]; rw [Bool.eq_iff_iff]; simp

theorem int_ord {x y : TTerm .int} {a b : Int} (ha : x.raw.denote M = .int a) (hb : y.raw.denote M = .int b) :
    OrdDen M (.lt x y, .le x y) (ErlangTerm.cmp (.int a) (.int b)) := by
  simp only [OrdDen, TTerm.lt, TTerm.le, Term.denote]; rw [ha, hb]
  simp only [Val.toInt, ErlangTerm.cmp_int, (int_cmp a b).1, (int_cmp a b).2]; exact ⟨rfl, rfl⟩

theorem str_ord {x y : TTerm .str} {a b : Str} (ha : x.raw.denote M = .str a) (hb : y.raw.denote M = .str b) :
    OrdDen M (.slt x y, .or (.slt x y) (.eq x y)) (ErlangTerm.cmp (.bin a.1) (.bin b.1)) := by
  simp only [OrdDen, TTerm.slt, TTerm.or, TTerm.eq, Term.denote]; rw [ha, hb]
  simp only [Val.toStr, ErlangTerm.cmp_bin, (string_cmp a.1 b.1).1, (string_cmp a.1 b.1).2, val_str_beq, Val.toBool]
  refine ⟨rfl, ?_⟩
  congr 1

theorem erl_compare (a b : ErlangTerm) : compare a b = ErlangTerm.cmp a b := rfl

theorem string_compare_self (s : String) : compare s s = .eq := by
  simp only [compare, String.compare, compareOfLessAndEq]; simp

theorem id_ord (T : List TypeDecl) {d : Nat} {x y : TTerm (.dt d)} (a b : IdV) (ha : x.raw.denote M = idVal d a)
    (hb : y.raw.denote M = idVal d b) : OrdDen M (idOrd d x y) (Ty.cmp T .id a b) := by
  cases a with
  | fresh s i =>
    cases b with
    | fresh s' i' =>
      have hl := lexT_den (int_ord (M := M) (x := .sel d 0 0 x) (y := .sel d 0 0 y) (a := s) (b := s')
          (by simp [Term.denote, ha, idVal]) (by simp [Term.denote, hb, idVal]))
        (str_ord (M := M) (x := .sel d 0 1 x) (y := .sel d 0 1 y) (a := i) (b := i')
          (by simp [Term.denote, ha, idVal]) (by simp [Term.denote, hb, idVal]))
      obtain ⟨h1, h2⟩ := hl
      simp only [TTerm.lt, TTerm.le, TTerm.slt, TTerm.or, TTerm.eq, TTerm.sel] at h1 h2
      simp only [OrdDen, idOrd, TTerm.ite, TTerm.is, TTerm.lt, TTerm.le, TTerm.slt, TTerm.or, TTerm.eq, TTerm.sel, Term.denote, ha, hb, idVal, Ty.cmp, Ty.erl, erl_compare,
        ErlangTerm.cmp_pair]
      simp [Val.toBool, h1, h2]
    | named n =>
      simp only [OrdDen, idOrd, TTerm.ite, TTerm.is, TTerm.lt, TTerm.le, TTerm.slt, TTerm.or, TTerm.eq, TTerm.sel, Term.denote, ha, hb, idVal, Ty.cmp, Ty.erl]
      simp [Val.toBool, tt, Term.denote, erl_compare, ErlangTerm.cmp_tuple_bin]
  | named n =>
    cases b <;> simp only [OrdDen, idOrd, TTerm.ite, TTerm.is, TTerm.lt, TTerm.le, TTerm.slt, TTerm.or, TTerm.eq, TTerm.sel, Term.denote, ha, hb, idVal, Ty.cmp, Ty.erl] <;>
      simp [Val.toBool, Val.toStr, Term.denote, ff, erl_compare, val_str_beq, ErlangTerm.cmp_bin, ErlangTerm.cmp_bin_tuple,
        (string_cmp _ _).1, (string_cmp _ _).2]

mutual
/-- The order terms denote the canonical order of the values the compared terms denote. -/
theorem ordOf_rel (L : Layout) (T : List TypeDecl) : (t : Ty) → (x y : TTerm (L.sort t)) →
    (f : TTerm (L.sort t) → TTerm (L.sort t) → TTerm .bool × TTerm .bool) →
    ordOf? L T t = some f → (ht : t.isData = true) → (a b : t.den0) →
    RelV L t (Ty.up t ht a) (x.raw.denote M) → RelV L t (Ty.up t ht b) (y.raw.denote M) → OrdDen M (f x y) (Ty.cmp T t a b)
  | .int, x, y, p, h, _, a, b, ha, hb | .span, x, y, p, h, _, a, b, ha, hb => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    change x.raw.denote M = .int a at ha; change y.raw.denote M = .int b at hb
    exact int_ord ha hb
  | .point _, x, y, p, h, _, a, b, ha, hb => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    change x.raw.denote M = .int a at ha; change y.raw.denote M = .int b at hb
    exact int_ord ha hb
  | .str, x, y, p, h, _, a, b, ha, hb => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    change x.raw.denote M = .str a at ha; change y.raw.denote M = .str b at hb
    exact str_ord ha hb
  | .id, x, y, p, h, _, a, b, ha, hb => by
    obtain ⟨d, n, hf, ha⟩ := ha
    obtain ⟨d', n', hf', hb⟩ := hb
    rw [hf] at hf'; cases hf'
    simp only [ordOf?, hf, Option.map_some, Option.some.injEq] at h; subst h
    rw [← Layout.dtOf_eq hf] at ha hb
    exact id_ord T a b ha hb
  | .tuple ts, x, y, p, h, ht, a, b, ha, hb => by
    obtain ⟨d, n, xv, hf, hxv, ha⟩ := ha
    obtain ⟨d', n', yv, hf', hyv, hb⟩ := hb
    rw [hf] at hf'; cases hf'
    simp only [ordOf?, hf, Option.bind_some] at h
    rw [← Layout.dtOf_eq hf] at hxv hyv
    have hfo := ordFields_rel L T _ ts x y 0 p h ht a b xv yv ha hb
      (fun i hi => by rw [Nat.zero_add, sel_ctor i hxv]; simp [hi])
      (fun i hi => by rw [Nat.zero_add, sel_ctor i hyv]; simp [hi])
    show OrdDen M (p x y) (ErlangTerm.cmp (.tuple (Ty.erls T ts a)) (.tuple (Ty.erls T ts b)))
    rw [ErlangTerm.cmp_tuple, ite_eq_left_of_eq_true _ _ (eq_true ((erls_length T ts a).trans (erls_length T ts b).symm))]
    exact hfo
  | .bool, x, y, p, h, _, a, b, ha, hb => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    have hk : ∀ (u : Ty.bool.den0) (z : TTerm .bool), z.raw.denote M = .bool u →
        ∀ j < 2, (boolIs j z).raw.denote M = .bool (j == cond u 0 1) := by
      intro u z hz j hj
      match j, hj with
      | 0, _ => cases u <;> simp [boolIs, hz]
      | 1, _ => cases u <;> simp [boolIs, Term.denote, hz, Val.toBool]
    have := enumOrd_den (isK := boolIs) (x := x) (y := y) ["true", "false"] (kx := cond a 0 1) (ky := cond b 0 1)
      (by cases a <;> decide) (by cases b <;> decide) (hk a x ha) (hk b y hb)
    show OrdDen M _ (ErlangTerm.cmp _ _)
    cases a <;> cases b <;> (simp only [Ty.erl]; rw [ErlangTerm.cmp_atom]; exact this)
  | .adt i args [fs], x, y, p, h, ht, a, b, ha, hb => by
    obtain ⟨d, n, hf, ha⟩ := ha
    obtain ⟨d', n', hf', hb⟩ := hb
    rw [hf] at hf'; cases hf'
    simp only [ordOf?, hf, Option.bind_some] at h
    have hfs : (Ty.tuple fs).isData = true := by simpa [Ty.isData, Ty.isDatass, Ty.isDatas] using ht
    match a, b, ha, hb with
    | .inr a, _, _, _ => exact nomatch a
    | .inl _, .inr b, _, _ => exact nomatch b
    | .inl a, .inl b, ha, hb =>
    erw [Ty.up_inl i args fs [] ht hfs a] at ha
    erw [Ty.up_inl i args fs [] ht hfs b] at hb
    obtain ⟨xv, hxv, ha⟩ := ha
    obtain ⟨yv, hyv, hb⟩ := hb
    rw [← Layout.dtOf_eq hf] at hxv hyv
    have hfo := ordFields_rel L T _ fs x y 0 p h hfs a b xv yv ha hb
      (fun i hi => by rw [Nat.zero_add, sel_ctor i hxv]; simp [hi])
      (fun i hi => by rw [Nat.zero_add, sel_ctor i hyv]; simp [hi])
    cases fs with
    | nil =>
      show OrdDen M (p x y) (ErlangTerm.cmp (.atom _) (.atom _))
      rw [ErlangTerm.cmp_atom, string_compare_self]; exact hfo
    | cons f fs =>
      show OrdDen M (p x y) (ErlangTerm.cmp (.tuple (.atom _ :: Ty.erls T (f :: fs) a)) (.tuple (.atom _ :: Ty.erls T (f :: fs) b)))
      rw [ErlangTerm.cmp_tuple, ite_eq_left_of_eq_true _ _ (eq_true (by simp only [List.length_cons]; rw [erls_length, erls_length]))]
      simp only [ErlangTerm.cmps, ErlangTerm.cmp_atom, string_compare_self, Ordering.then]; exact hfo
  | .adt _ _ [], _, _, _, _, _, a, _, _, _ => nomatch a
  | .adt i args (f1 :: f2 :: vs), x, y, p, h, ht, a, b, ha, hb => by
    simp only [ordOf?] at h
    split at h
    · rename_i he
      obtain ⟨d, n, hf, ha⟩ := ha
      obtain ⟨d', n', hf', hb⟩ := hb
      rw [hf] at hf'; cases hf'
      simp only [hf, Option.map_some, Option.some.injEq] at h; subst h
      rw [← Layout.dtOf_eq hf] at ha hb
      obtain ⟨kx, hkx, hxv, ex⟩ := enum_rel L T (variantsAt T i) _ i args 0 _ he a ht _ ha
      obtain ⟨ky, hky, hyv, ey⟩ := enum_rel L T (variantsAt T i) _ i args 0 _ he b ht _ hb
      simp only [Nat.zero_add] at hxv hyv ex ey
      have hlen : ((List.range (f1 :: f2 :: vs).length).map (atomAt (variantsAt T i))).length =
          (f1 :: f2 :: vs).length := by simp
      have hisx : ∀ k, (TTerm.is (L.dtOf (.adt i args (f1 :: f2 :: vs))) k x).raw.denote M = .bool (k == kx) := fun k => by
        simp only [TTerm.is, Term.denote, hxv, beq_self_eq_true, Bool.true_and]
        exact congrArg Val.bool (Bool.eq_iff_iff.2 (by simp only [beq_iff_eq]; exact eq_comm))
      have hisy : ∀ k, (TTerm.is (L.dtOf (.adt i args (f1 :: f2 :: vs))) k y).raw.denote M = .bool (k == ky) := fun k => by
        simp only [TTerm.is, Term.denote, hyv, beq_self_eq_true, Bool.true_and]
        exact congrArg Val.bool (Bool.eq_iff_iff.2 (by simp only [beq_iff_eq]; exact eq_comm))
      have := enumOrd_den (isK := TTerm.is (L.dtOf (.adt i args (f1 :: f2 :: vs)))) (x := x) (y := y)
        ((List.range (f1 :: f2 :: vs).length).map (atomAt (variantsAt T i)))
        (by rw [hlen]; exact hkx) (by rw [hlen]; exact hky) (fun k _ => hisx k) (fun k _ => hisy k)
      simp only [List.getElem_map, List.getElem_range] at this
      show OrdDen M _ (ErlangTerm.cmp (Ty.erlAlts T (variantsAt T i) 0 _ a) (Ty.erlAlts T (variantsAt T i) 0 _ b))
      rw [ex, ey, ErlangTerm.cmp_atom]; exact this
    · cases h
  | .list _, _, _, _, h, _, _, _, _, _ | .bag _, _, _, _, h, _, _, _, _, _ | .table .., _, _, _, h, _, _, _, _, _
  | .fn .., _, _, _, h, _, _, _, _, _ | .param _, _, _, _, h, _, _, _, _, _ | .dsl .., _, _, _, h, _, _, _, _, _ => by
    simp [ordOf?] at h
theorem ordFields_rel (L : Layout) (T : List TypeDecl) (d : Nat) : (ts : List Ty) → (x y : TTerm (.dt d)) → (j : Nat) →
    (f : TTerm (.dt d) → TTerm (.dt d) → TTerm .bool × TTerm .bool) → ordFields? L T d ts j = some f →
    (hts : (Ty.tuple ts).isData = true) →
    (a b : (Ty.tuple ts).den0) → (xv yv : List Val) → RelVs L ts (Ty.up _ hts a) xv → RelVs L ts (Ty.up _ hts b) yv →
    (∀ i (hi : i < xv.length), (Term.sel d 0 (j + i) x.raw).denote M = xv[i]) →
    (∀ i (hi : i < yv.length), (Term.sel d 0 (j + i) y.raw).denote M = yv[i]) →
    OrdDen M (f x y) (ErlangTerm.cmps (Ty.erls T ts a) (Ty.erls T ts b))
  | [], _, _, _, p, h, _, _, _, _, _, _, _, _, _ => by
    simp only [ordFields?, Option.some.injEq] at h; subst h
    exact ⟨rfl, rfl⟩
  | t :: ts, x, y, j, p, h, hts, (a, as), (b, bs), xv, yv, ha, hb, hx, hy => by
    have ht : t.isData = true := by simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true] at hts; exact hts.1
    have hts' : (Ty.tuple ts).isData = true := by
      simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true] at hts ⊢; exact hts.2
    erw [Ty.up_tuple t ts hts ht hts'] at ha hb
    obtain ⟨v, vs, rfl, hav, has⟩ := ha
    obtain ⟨w, ws, rfl, hbw, hbs⟩ := hb
    obtain ⟨p1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p2, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    have e0 := hx 0 (by simp); have f0 := hy 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at e0 f0
    have r1 := ordOf_rel L T t (.sel d 0 j x) (.sel d 0 j y) p1 h1 ht a b (by simp only [TTerm.sel]; rw [e0]; exact hav) (by simp only [TTerm.sel]; rw [f0]; exact hbw)
    have r2 := ordFields_rel L T d ts x y (j + 1) p2 h2 hts' as bs vs ws has hbs
      (fun i hi => by have := hx (i + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
      (fun i hi => by have := hy (i + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
    exact lexT_den r1 r2
end

end

end Tazuna.Smt
