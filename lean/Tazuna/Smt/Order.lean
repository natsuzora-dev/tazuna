import Tazuna.Smt.Wf
import Tazuna.Semantics.Order

namespace Tazuna.Smt

open Tazuna.Ir

def ff : Term .bool := .bool false

def lexT (a b : Term .bool × Term .bool) : Term .bool × Term .bool :=
  let eq := Term.and a.2 (.not a.1)
  (.or a.1 (.and eq b.1), .or a.1 (.and eq b.2))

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

def byVariantT {s : SmtSort} (isK : Nat → Term s → Term .bool) (z : Term s) : List (Term .int) → Nat → Term .int
  | [], _ => .int 0
  | [r], _ => r
  | r :: r' :: rs, k => .ite (isK k z) r (byVariantT isK z (r' :: rs) (k + 1))

def enumOrd {s : SmtSort} (isK : Nat → Term s → Term .bool) (ats : List String) (x y : Term s) :
    Term .bool × Term .bool :=
  let r z := byVariantT isK z (ats.map fun a => .int (rank ats a)) 0
  (.lt (r x) (r y), .le (r x) (r y))

def idOrd (d : Nat) (x y : Term (.dt d)) : Term .bool × Term .bool :=
  let fx := Term.is d 0 x
  let fy := Term.is d 0 y
  let sx : Term .int := .sel d 0 0 x
  let sy : Term .int := .sel d 0 0 y
  let ix : Term .str := .sel d 0 1 x
  let iy : Term .str := .sel d 0 1 y
  let fr := lexT (.lt sx sy, .le sx sy) (.slt ix iy, .or (.slt ix iy) (.eq ix iy))
  let nx : Term .str := .sel d 1 0 x
  let ny : Term .str := .sel d 1 0 y
  (.ite fx (.ite fy fr.1 tt) (.ite fy ff (.slt nx ny)),
   .ite fx (.ite fy fr.2 tt) (.ite fy ff (.or (.slt nx ny) (.eq nx ny))))

def boolIs (k : Nat) (x : Term .bool) : Term .bool := if k = 0 then x else .not x

section
variable (L : Layout)

/-- The lexicographic order of datatype `d`'s fields from position `j`, the order of each field type by `o`. -/
def ordFieldsBy (d : Nat) : (ts : List Ty) →
    ((t : Ty) → t ∈ ts → Option (Term (L.sort t) → Term (L.sort t) → Term .bool × Term .bool)) → Nat →
    Option (Term (.dt d) → Term (.dt d) → Term .bool × Term .bool)
  | [], _, _ => some fun _ _ => (ff, tt)
  | t :: ts, o, j => do
    let a ← o t List.mem_cons_self
    let b ← ordFieldsBy d ts (fun u h => o u (List.mem_cons_of_mem _ h)) (j + 1)
    pure fun x y => lexT (a (.sel d 0 j x) (.sel d 0 j y)) (b x y)

/-- The order of a declared type's datatype `d` with variants `vs`: a single variant's fields lexicographically,
else the variants' atoms when no variant has fields; the field types' orders by `o`. -/
def ordAltsBy (d : Nat) : (vs : List (Alt Ty)) →
    ((v : Alt Ty) → v ∈ vs → (t : Ty) → t ∈ v.tys →
      Option (Term (L.sort t) → Term (L.sort t) → Term .bool × Term .bool)) →
    Option (Term (.dt d) → Term (.dt d) → Term .bool × Term .bool)
  | [v], o => ordFieldsBy L d v.tys (o v List.mem_cons_self) 0
  | vs, _ => if vs.all (·.fields.isEmpty) then some (enumOrd (Term.is d) (vs.map (atomName ·.name))) else none

def ordOf? (T : TypeTable) : (t : Ty) → Option (Term (L.sort t) → Term (L.sort t) → Term .bool × Term .bool)
  | .int | .point _ | .span => some fun x y => (.lt x y, .le x y)
  | .str => some fun x y => (.slt x y, .or (.slt x y) (.eq x y))
  | .id => (L.find? .id).map fun _ => idOrd (L.dtOf .id)
  | .tuple ts => (L.find? (.tuple ts)).bind fun _ => ordFieldsBy L (L.dtOf (.tuple ts)) ts (fun u _ => ordOf? T u) 0
  | .bool => some (enumOrd boolIs ["true", "false"])
  | .adt i a => (L.find? (.adt i a)).bind fun _ =>
    ordAltsBy L (L.dtOf (.adt i a)) (TypeDecl.altsAt T i a) fun _ _ u _ => ordOf? T u
  | _ => none
termination_by t => t.size T

end

section

variable {T : Ir.TypeTable}
variable {M : SolverModel}

def OrdDen (M : SolverModel) (p : Term .bool × Term .bool) (o : Ordering) : Prop :=
  p.1.denote M = .bool (o == .lt) ∧ p.2.denote M = .bool o.isLE

theorem lexT_den {a b : Term .bool × Term .bool} {o o' : Ordering} (ha : OrdDen M a o) (hb : OrdDen M b o') :
    OrdDen M (lexT a b) (o.then o') := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb
  simp only [OrdDen, lexT, Term.denote, h1, h2, h3, h4, Val.toBool]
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

theorem byVariantT_den {s : SmtSort} {isK : Nat → Term s → Term .bool} {z : Term s} {n kz : Nat}
    (hz : ∀ k < n, (isK k z).denote M = .bool (k == kz)) : (rs : List (Term .int)) → (k : Nat) → (h1 : k ≤ kz) →
    (h2 : kz < k + rs.length) → k + rs.length ≤ n → (byVariantT isK z rs k).denote M = (rs[kz - k]'(by omega)).denote M
  | [], _, h1, h2, _ => absurd h2 (by simp; omega)
  | [r], k, h1, h2, _ => by
    obtain rfl : kz = k := by simp at h2; omega
    simp [byVariantT]
  | r :: r' :: rs, k, h1, h2, h3 => by
    simp only [List.length_cons] at h2 h3
    simp only [byVariantT, Term.denote, hz k (by omega), Val.toBool]
    by_cases e : k = kz
    · subst e; simp
    · rw [ite_eq_right (by simpa using e), byVariantT_den hz (r' :: rs) (k + 1) (by omega) (by simp; omega) (by simp; omega)]
      have hj : kz - k = kz - (k + 1) + 1 := by omega
      simp only [hj, List.getElem_cons_succ]

theorem enumOrd_den {s : SmtSort} {isK : Nat → Term s → Term .bool} {x y : Term s} {kx ky : Nat} (ats : List String)
    (hkx : kx < ats.length) (hky : ky < ats.length)
    (hx : ∀ k < ats.length, (isK k x).denote M = .bool (k == kx))
    (hy : ∀ k < ats.length, (isK k y).denote M = .bool (k == ky)) :
    OrdDen M (enumOrd isK ats x y) (compare ats[kx] ats[ky]) := by
  have hr {z kz} (hkz : kz < ats.length) (hz : ∀ k < ats.length, (isK k z).denote M = .bool (k == kz)) :
      (byVariantT isK z (ats.map fun a => .int (rank ats a)) 0).denote M = .int (rank ats ats[kz]) := by
    rw [byVariantT_den hz _ 0 (Nat.zero_le _) (by simpa using hkz) (by simp)]
    simp [Term.denote]
  have mx := List.getElem_mem hkx
  have my := List.getElem_mem hky
  simp only [OrdDen, enumOrd, Term.denote, hr hkx hx, hr hky hy, Val.toInt, (string_cmp _ _).1, (string_cmp _ _).2, rank_lt_iff mx my, Int.le_iff_lt_or_eq]
  by_cases h : ats[kx] = ats[ky]
  · simp [h]
  · simp only [h, or_false]
    refine ⟨trivial, ?_⟩
    exact congrArg Val.bool (decide_eq_decide.2 ⟨fun h' => h'.elim id (fun e => absurd (rank_inj mx my e) h), .inl⟩)

theorem val_str_beq (a b : Str) : (Val.str a == Val.str b) = decide (a.1 = b.1) := by
  show Val.beq _ _ = _
  simp only [Val.beq]; rw [Bool.eq_iff_iff]; simp

theorem int_ord {x y : Term .int} {a b : Int} (ha : x.denote M = .int a) (hb : y.denote M = .int b) :
    OrdDen M (.lt x y, .le x y) (ErlangTerm.cmp (.int a) (.int b)) := by
  simp only [OrdDen, Term.denote]; rw [ha, hb]
  simp only [Val.toInt, ErlangTerm.cmp_int, (int_cmp a b).1, (int_cmp a b).2]; exact ⟨rfl, rfl⟩

theorem str_ord {x y : Term .str} {a b : Str} (ha : x.denote M = .str a) (hb : y.denote M = .str b) :
    OrdDen M (.slt x y, .or (.slt x y) (.eq x y)) (ErlangTerm.cmp (.bin a.1) (.bin b.1)) := by
  simp only [OrdDen, Term.denote]; rw [ha, hb]
  simp only [Val.toStr, ErlangTerm.cmp_bin, (string_cmp a.1 b.1).1, (string_cmp a.1 b.1).2, val_str_beq, Val.toBool]
  refine ⟨rfl, ?_⟩
  congr 1

theorem erl_compare (a b : ErlangTerm) : compare a b = ErlangTerm.cmp a b := rfl

theorem string_compare_self (s : String) : compare s s = .eq := by
  simp only [compare, String.compare, compareOfLessAndEq]; simp

theorem id_ord {d : Nat} {x y : Term (.dt d)} (a b : IdV) (ha : x.denote M = idVal d a)
    (hb : y.denote M = idVal d b) : OrdDen M (idOrd d x y) (Ty.cmp (T := T) .id a b) := by
  cases a with
  | fresh s i =>
    cases b with
    | fresh s' i' =>
      have hl := lexT_den (int_ord (M := M) (x := .sel d 0 0 x) (y := .sel d 0 0 y) (a := s) (b := s')
          (by simp [Term.denote, ha, idVal]) (by simp [Term.denote, hb, idVal]))
        (str_ord (M := M) (x := .sel d 0 1 x) (y := .sel d 0 1 y) (a := i) (b := i')
          (by simp [Term.denote, ha, idVal]) (by simp [Term.denote, hb, idVal]))
      obtain ⟨h1, h2⟩ := hl
      simp only [OrdDen, idOrd, Term.denote, ha, hb, idVal, Ty.cmp, Ty.erl, erl_compare, ErlangTerm.cmp_pair]
      simp [Val.toBool, h1, h2]
    | named n =>
      simp only [OrdDen, idOrd, Term.denote, ha, hb, idVal, Ty.cmp, Ty.erl]
      simp [Val.toBool, tt, Term.denote, erl_compare, ErlangTerm.cmp_tuple_bin]
  | named n =>
    cases b <;> simp only [OrdDen, idOrd, Term.denote, ha, hb, idVal, Ty.cmp, Ty.erl] <;>
      simp [Val.toBool, Val.toStr, Term.denote, ff, erl_compare, val_str_beq, ErlangTerm.cmp_bin, ErlangTerm.cmp_bin_tuple, (string_cmp _ _).1, (string_cmp _ _).2]

theorem enum_rel (L : Layout) (d : Nat) : (k0 : Nat) → (vs : List (Alt Ty)) →
    vs.all (·.fields.isEmpty) = true → (x : (Ty.semAltsWith Dsl.base T vs).1) → (h : Ty.isStructureFreess T vs = true) →
    (v : Val) → RelAlts (T := T) L d k0 vs (Ty.upAlts vs h x) v → v = .ctor d (k0 + (Alts.view x).1) []
  | _, [], _, x, _, _, _ => nomatch x
  | k0, ⟨_, []⟩ :: vs, _, .inl u, h, v, hv => by
    rw [Ty.upAlts_inl _ _ h (by simp) u] at hv
    obtain ⟨vals, rfl, hvals⟩ := hv
    cases hvals
    rfl
  | k0, ⟨_, []⟩ :: vs, he, .inr y, h, v, hv => by
    have hvs : Ty.isStructureFreess T vs = true := by
      have h' := h; simp only [Ty.isStructureFreess_cons, Bool.and_eq_true] at h'; exact h'.2
    rw [Ty.upAlts_inr _ _ h hvs y] at hv
    rw [enum_rel L d (k0 + 1) vs (by simpa using he) y hvs v hv]
    simp only [Alts.view, Fin.val_succ]
    congr 1; omega
  | _, ⟨_, _ :: _⟩ :: _, he, _, _, _, _ => by simp at he

theorem variant_cmp_same (a : String) (xs ys : List ErlangTerm) (hl : xs.length = ys.length) :
    compare (ErlangTerm.variant a xs) (ErlangTerm.variant a ys) = ErlangTerm.cmps xs ys := by
  match xs, ys, hl with
  | [], [], _ =>
    show ErlangTerm.cmp (.atom a) (.atom a) = _
    rw [ErlangTerm.cmp_atom, string_compare_self]; rfl
  | x :: xs, y :: ys, hl =>
    show ErlangTerm.cmp (.tuple (.atom a :: x :: xs)) (.tuple (.atom a :: y :: ys)) = _
    rw [ErlangTerm.cmp_tuple, ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hl))]
    simp only [ErlangTerm.cmps, ErlangTerm.cmp_atom, string_compare_self, Ordering.then]

theorem ordFieldsBy_rel (L : Layout) (d : Nat) : (ts : List Ty) →
    (o : (t : Ty) → t ∈ ts → Option (Term (L.sort t) → Term (L.sort t) → Term .bool × Term .bool)) →
    (∀ t (ht : t ∈ ts) (u w : Term (L.sort t)) f, o t ht = some f → (hs : t.isStructureFree T = true) →
      (a b : t.den0 T) → RelV (T := T) L t (Ty.up t hs a) (u.denote M) → RelV (T := T) L t (Ty.up t hs b) (w.denote M) →
      OrdDen M (f u w) (Ty.cmp t a b)) →
    (x y : Term (.dt d)) → (j : Nat) →
    (f : Term (.dt d) → Term (.dt d) → Term .bool × Term .bool) → ordFieldsBy L d ts o j = some f →
    (hts : (Ty.tuple ts).isStructureFree T = true) →
    (a b : (Ty.tuple ts).den0 T) → (xv yv : List Val) → RelVs (T := T) L ts (Ty.up _ hts a) xv →
    RelVs (T := T) L ts (Ty.up _ hts b) yv →
    (∀ i (hi : i < xv.length) {s : SmtSort}, (Term.sel (s := s) d 0 (j + i) x).denote M = xv[i]) →
    (∀ i (hi : i < yv.length) {s : SmtSort}, (Term.sel (s := s) d 0 (j + i) y).denote M = yv[i]) →
    OrdDen M (f x y) (ErlangTerm.cmps (Dens.mapMem ts a fun t _ z => Ty.erl t z) (Dens.mapMem ts b fun t _ z => Ty.erl t z))
  | [], _, _, _, _, _, p, h, _, _, _, _, _, _, _, _, _ => by
    simp only [ordFieldsBy, Option.some.injEq] at h; subst h
    exact ⟨rfl, rfl⟩
  | t :: ts, o, ih, x, y, j, p, h, hts, (a, as), (b, bs), xv, yv, ha, hb, hx, hy => by
    have ht : t.isStructureFree T = true := by simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Bool.and_eq_true] at hts; exact hts.1
    have hts' : (Ty.tuple ts).isStructureFree T = true := by
      simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Bool.and_eq_true] at hts ⊢; exact hts.2
    erw [Ty.up_tuple t ts hts ht hts'] at ha hb
    obtain ⟨v, vs, rfl, hav, has⟩ := ha
    obtain ⟨w, ws, rfl, hbw, hbs⟩ := hb
    simp only [ordFieldsBy] at h
    obtain ⟨p1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p2, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    have e0 := @hx 0 (by simp); have f0 := @hy 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at e0 f0
    have r1 := ih t List.mem_cons_self (.sel d 0 j x) (.sel d 0 j y) p1 h1 ht a b (by rw [e0]; exact hav) (by rw [f0]; exact hbw)
    have r2 := ordFieldsBy_rel L d ts _ (fun u hu => ih u (List.mem_cons_of_mem _ hu)) x y (j + 1) p2 h2 hts' as bs vs ws has hbs
      (fun i hi => by intro s; have := @hx (i + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
      (fun i hi => by intro s; have := @hy (i + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
    rw [Dens.mapMem_cons, Dens.mapMem_cons]
    exact lexT_den r1 r2

theorem ordAltsBy_rel (L : Layout) (d : Nat) (vs : List (Alt Ty))
    (o : (v : Alt Ty) → v ∈ vs → (t : Ty) → t ∈ v.tys →
      Option (Term (L.sort t) → Term (L.sort t) → Term .bool × Term .bool))
    (ih : ∀ v (hv : v ∈ vs) t (ht : t ∈ v.tys) (u w : Term (L.sort t)) f, o v hv t ht = some f →
      (hs : t.isStructureFree T = true) → (a b : t.den0 T) → RelV (T := T) L t (Ty.up t hs a) (u.denote M) →
      RelV (T := T) L t (Ty.up t hs b) (w.denote M) → OrdDen M (f u w) (Ty.cmp t a b))
    (x y : Term (.dt d)) (f : Term (.dt d) → Term (.dt d) → Term .bool × Term .bool) (hf : ordAltsBy L d vs o = some f)
    (h : Ty.isStructureFreess T vs = true) (a b : (Ty.semAltsWith Dsl.base T vs).1)
    (ha : RelAlts (T := T) L d 0 vs (Ty.upAlts vs h a) (x.denote M))
    (hb : RelAlts (T := T) L d 0 vs (Ty.upAlts vs h b) (y.denote M)) :
    OrdDen M (f x y)
      (compare (ErlangTerm.variant (atomName (vs.get (Alts.view a).1).name) (Dens.mapMem _ (Alts.view a).2 fun t _ z => Ty.erl t z))
        (ErlangTerm.variant (atomName (vs.get (Alts.view b).1).name) (Dens.mapMem _ (Alts.view b).2 fun t _ z => Ty.erl t z))) := by
  match vs, o, ih, hf, h, a, b, ha, hb with
  | [], _, _, _, _, a, _, _, _ => exact nomatch a
  | [v], o, ih, hf, h, .inr a, _, _, _ => exact nomatch a
  | [v], o, ih, hf, h, .inl _, .inr b, _, _ => exact nomatch b
  | [v], o, ih, hf, h, .inl a, .inl b, ha, hb =>
    have hv : (Ty.tuple v.tys).isStructureFree T = true := by
      have h' := h; simp only [Ty.isStructureFreess_cons, Bool.and_eq_true] at h'; simpa using h'.1
    rw [Ty.upAlts_inl _ _ h hv a] at ha
    rw [Ty.upAlts_inl _ _ h hv b] at hb
    obtain ⟨xv, hxv, ha⟩ := ha
    obtain ⟨yv, hyv, hb⟩ := hb
    simp only [ordAltsBy] at hf
    have hfo := ordFieldsBy_rel L d v.tys _ (ih v List.mem_cons_self) x y 0 f hf hv a b xv yv ha hb
      (fun i hi => by intro s; rw [Nat.zero_add, sel_ctorT i hxv]; simp [hi])
      (fun i hi => by intro s; rw [Nat.zero_add, sel_ctorT i hyv]; simp [hi])
    show OrdDen M (f x y) (compare (ErlangTerm.variant (atomName v.name) (Dens.mapMem v.tys a fun t _ z => Ty.erl t z))
      (ErlangTerm.variant (atomName v.name) (Dens.mapMem v.tys b fun t _ z => Ty.erl t z)))
    rw [variant_cmp_same _ _ _ ((Dens.length_mapMem _ _ _).trans (Dens.length_mapMem _ _ _).symm)]
    exact hfo
  | v1 :: v2 :: vs, o, ih, hf, h, a, b, ha, hb =>
    simp only [ordAltsBy] at hf
    split at hf
    · rename_i he
      cases hf
      have ex := enum_rel L d 0 _ he a h _ ha
      have ey := enum_rel L d 0 _ he b h _ hb
      simp only [Nat.zero_add] at ex ey
      have hnil : ∀ (k : Fin (v1 :: v2 :: vs).length) (z : (Ty.semsWith Dsl.base T ((v1 :: v2 :: vs).get k).tys).1),
          ErlangTerm.variant (atomName ((v1 :: v2 :: vs).get k).name) (Dens.mapMem _ z fun t _ z => Ty.erl t z) =
            .atom (atomName ((v1 :: v2 :: vs).get k).name) := by
        intro k z
        have h0 : ((v1 :: v2 :: vs).get k).tys = [] := by
          have := List.all_eq_true.1 he _ (List.mem_iff_get.2 ⟨k, rfl⟩)
          simpa [Alt.tys] using this
        have hl : (Dens.mapMem _ z fun t _ z => Ty.erl t z).length = 0 := by rw [Dens.length_mapMem, h0]; rfl
        rw [List.eq_nil_of_length_eq_zero hl]; rfl
      rw [hnil, hnil]
      have hlen : ((v1 :: v2 :: vs).map (atomName ·.name)).length = (v1 :: v2 :: vs).length := by simp
      have hisx : ∀ k, (Term.is d k x).denote M = .bool (k == (Alts.view a).1) := fun k => by
        simp only [Term.denote, ex, beq_self_eq_true, Bool.true_and]
        exact congrArg Val.bool (Bool.eq_iff_iff.2 (by simp only [beq_iff_eq]; exact eq_comm))
      have hisy : ∀ k, (Term.is d k y).denote M = .bool (k == (Alts.view b).1) := fun k => by
        simp only [Term.denote, ey, beq_self_eq_true, Bool.true_and]
        exact congrArg Val.bool (Bool.eq_iff_iff.2 (by simp only [beq_iff_eq]; exact eq_comm))
      have := enumOrd_den (isK := Term.is d) (x := x) (y := y) ((v1 :: v2 :: vs).map (atomName ·.name))
        (by rw [hlen]; exact (Alts.view a).1.2) (by rw [hlen]; exact (Alts.view b).1.2) (fun k _ => hisx k) (fun k _ => hisy k)
      simp only [List.getElem_map] at this
      show OrdDen M _ (ErlangTerm.cmp (.atom _) (.atom _))
      rw [ErlangTerm.cmp_atom]; exact this
    · cases hf

theorem ordOf_rel (L : Layout) : (t : Ty) → (x y : Term (L.sort t)) →
    (f : Term (L.sort t) → Term (L.sort t) → Term .bool × Term .bool) →
    ordOf? L T t = some f → (ht : t.isStructureFree T = true) → (a b : t.den0 T) →
    RelV (T := T) L t (Ty.up t ht a) (x.denote M) → RelV (T := T) L t (Ty.up t ht b) (y.denote M) → OrdDen M (f x y) (Ty.cmp t a b)
  | .int, x, y, p, h, _, a, b, ha, hb => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    simp only [Ty.cmp, Ty.erl]
    exact int_ord ((RelWith_int (D := Dsl.val T) L).1 ha) ((RelWith_int (D := Dsl.val T) L).1 hb)
  | .span, x, y, p, h, _, a, b, ha, hb => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    simp only [Ty.cmp, Ty.erl]
    exact int_ord ((RelWith_span (D := Dsl.val T) L).1 ha) ((RelWith_span (D := Dsl.val T) L).1 hb)
  | .point _, x, y, p, h, _, a, b, ha, hb => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    simp only [Ty.cmp, Ty.erl]
    exact int_ord ((RelWith_point (D := Dsl.val T) L).1 ha) ((RelWith_point (D := Dsl.val T) L).1 hb)
  | .str, x, y, p, h, _, a, b, ha, hb => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    simp only [Ty.cmp, Ty.erl]
    exact str_ord ((RelWith_str (D := Dsl.val T) L).1 ha) ((RelWith_str (D := Dsl.val T) L).1 hb)
  | .id, x, y, p, h, _, a, b, ha, hb => by
    obtain ⟨d, n, hf, ha⟩ := (RelWith_id L).1 ha
    obtain ⟨d', n', hf', hb⟩ := (RelWith_id L).1 hb
    rw [hf] at hf'; cases hf'
    simp only [ordOf?, hf, Option.map_some, Option.some.injEq] at h; subst h
    rw [← Layout.dtOf_eq hf] at ha hb
    exact id_ord a b ha hb
  | .tuple ts, x, y, p, h, ht, a, b, ha, hb => by
    obtain ⟨d, n, xv, hf, hxv, ha⟩ := (RelWith_tuple L).1 ha
    obtain ⟨d', n', yv, hf', hyv, hb⟩ := (RelWith_tuple L).1 hb
    rw [hf] at hf'; cases hf'
    rw [ordOf?] at h
    simp only [hf, Option.bind_some] at h
    rw [← Layout.dtOf_eq hf] at hxv hyv
    have hfo := ordFieldsBy_rel L _ ts _ (fun u _ => ordOf_rel L u) x y 0 p h ht a b xv yv ha hb
      (fun i hi => by intro s; rw [Nat.zero_add, sel_ctorT i hxv]; simp [hi])
      (fun i hi => by intro s; rw [Nat.zero_add, sel_ctorT i hyv]; simp [hi])
    simp only [Ty.cmp]; rw [Ty.erl, Ty.erl]
    show OrdDen M (p x y) (ErlangTerm.cmp _ _)
    have hl := (Dens.length_mapMem (D := Dsl.base) ts a fun t _ z => Ty.erl t z).trans
      (Dens.length_mapMem (D := Dsl.base) ts b fun t _ z => Ty.erl t z).symm
    rw [ErlangTerm.cmp_tuple, ite_eq_left_of_eq_true _ _ (eq_true hl)]
    exact hfo
  | .bool, x, y, p, h, _, a, b, ha, hb => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    have ha := (RelWith_bool L).1 ha
    have hb := (RelWith_bool L).1 hb
    have hk : ∀ (u : Ty.bool.den0 T) (z : Term .bool), z.denote M = .bool u →
        ∀ j < 2, (boolIs j z).denote M = .bool (j == cond u 0 1) := by
      intro u z hz j hj
      match j, hj with
      | 0, _ => cases u <;> simp [boolIs, hz]
      | 1, _ => cases u <;> simp [boolIs, Term.denote, hz, Val.toBool]
    have := enumOrd_den (isK := boolIs) (x := x) (y := y) ["true", "false"] (kx := cond a 0 1) (ky := cond b 0 1)
      (by cases a <;> decide) (by cases b <;> decide) (hk a x ha) (hk b y hb)
    simp only [Ty.cmp]
    cases a <;> cases b <;> (simp only [Ty.erl]; rw [erl_compare, ErlangTerm.cmp_atom]; exact this)
  | .adt i args, x, y, p, h, ht, a, b, ha, hb => by
    obtain ⟨d, n, hf, ha⟩ := (RelWith_adt L).1 ha
    obtain ⟨d', n', hf', hb⟩ := (RelWith_adt L).1 hb
    rw [hf] at hf'; cases hf'
    rw [ordOf?] at h
    simp only [hf, Option.bind_some] at h
    rw [← Layout.dtOf_eq hf] at ha hb
    rw [Ty.up_adt _ _ ht a, Adt.toAlts_ofAlts] at ha
    rw [Ty.up_adt _ _ ht b, Adt.toAlts_ofAlts] at hb
    have hfo := ordAltsBy_rel L _ _ _ (fun _ _ u _ => ordOf_rel L u) x y p h _ _ _ ha hb
    simp only [Ty.cmp]; rw [Ty.erl, Ty.erl]
    exact hfo
  | .list _, _, _, _, h, _, _, _, _, _ | .bag _, _, _, _, h, _, _, _, _, _ | .table .., _, _, _, h, _, _, _, _, _
  | .fn .., _, _, _, h, _, _, _, _, _ | .param _, _, _, _, h, _, _, _, _, _ | .dsl .., _, _, _, h, _, _, _, _, _ => by
    simp [ordOf?] at h
termination_by t => t.size T

end

end Tazuna.Smt
