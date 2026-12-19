import Tazuna.Smt.Wf
import Tazuna.Semantics.Order

namespace Tazuna.Smt

open Tazuna.Ir

def ff : B (Tm .bool) := B.lit false

def lexT (a b : Tm .bool × Tm .bool) : B (Tm .bool × Tm .bool) := do
  let eq ← B.and a.2 (← B.not a.1)
  pure (← B.or a.1 (← B.and eq b.1), ← B.or a.1 (← B.and eq b.2))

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

def byVariantT {s : SmtSort} (isK : Nat → Tm s → B (Tm .bool)) (z : Tm s) : List (Tm .int) → Nat → B (Tm .int)
  | [], _ => B.int 0
  | [r], _ => pure r
  | r :: r' :: rs, k => do B.ite (← isK k z) r (← byVariantT isK z (r' :: rs) (k + 1))

/-- An order's two tests: strictly before, and before or equal. -/
abbrev OrdT (s : SmtSort) := Tm s → Tm s → B (Tm .bool × Tm .bool)

def enumOrd {s : SmtSort} (isK : Nat → Tm s → B (Tm .bool)) (ats : List String) : OrdT s := fun x y => do
  let r (z : Tm s) : B (Tm .int) := do byVariantT isK z (← ats.mapM fun a => B.int (rank ats a)) 0
  let rx ← r x
  let ry ← r y
  pure (← B.lt rx ry, ← B.le rx ry)

/-- The order of integers. -/
def intOrd : OrdT .int := fun x y => do pure (← B.lt x y, ← B.le x y)

/-- The order of strings. -/
def strOrd : OrdT .str := fun x y => do
  let a ← B.slt x y
  pure (a, ← B.or a (← B.eq x y))

def idOrd (d : Nat) : OrdT (.dt d) := fun x y => do
  let t ← tt
  let f ← ff
  let fx ← B.is d 0 x
  let fy ← B.is d 0 y
  let fr ← lexT (← intOrd (← B.sel d 0 0 x) (← B.sel d 0 0 y)) (← strOrd (← B.sel d 0 1 x) (← B.sel d 0 1 y))
  let nr ← strOrd (← B.sel d 1 0 x) (← B.sel d 1 0 y)
  pure (← B.ite fx (← B.ite fy fr.1 t) (← B.ite fy f nr.1), ← B.ite fx (← B.ite fy fr.2 t) (← B.ite fy f nr.2))

def boolIs (k : Nat) (x : Tm .bool) : B (Tm .bool) := if k = 0 then pure x else B.not x

section
variable (L : Layout)

/-- The lexicographic order of datatype `d`'s fields from position `j`, the order of each field type by `o`. -/
def ordFieldsBy (d : Nat) : (ts : List Ty) → ((t : Ty) → t ∈ ts → Option (OrdT (L.sort t))) → Nat → Option (OrdT (.dt d))
  | [], _, _ => some fun _ _ => do pure (← ff, ← tt)
  | t :: ts, o, j => do
    let a ← o t List.mem_cons_self
    let b ← ordFieldsBy d ts (fun u h => o u (List.mem_cons_of_mem _ h)) (j + 1)
    pure fun x y => do lexT (← a (← B.sel d 0 j x) (← B.sel d 0 j y)) (← b x y)

/-- The order of a declared type's datatype `d` with variants `vs`: a single variant's fields lexicographically,
else the variants' atoms when no variant has fields; the field types' orders by `o`. -/
def ordAltsBy (d : Nat) : (vs : List (Alt Ty)) →
    ((v : Alt Ty) → v ∈ vs → (t : Ty) → t ∈ v.tys → Option (OrdT (L.sort t))) → Option (OrdT (.dt d))
  | [v], o => ordFieldsBy L d v.tys (o v List.mem_cons_self) 0
  | vs, _ => if vs.all (·.fields.isEmpty) then some (enumOrd (B.is d) (vs.map (atomName ·.name))) else none

def ordOf? (T : TypeTable) : (t : Ty) → Option (OrdT (L.sort t))
  | .int | .point _ | .span => some intOrd
  | .str => some strOrd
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

def OrdDen (X : TermTable) (M : SolverModel) (p : Tm .bool × Tm .bool) (o : Ordering) : Prop :=
  X.den M p.1.id = .bool (o == .lt) ∧ X.den M p.2.id = .bool o.isLE

open TermTable

theorem lexT_made {st : Interning} {a b : Tm .bool × Tm .bool} (ha1 : a.1.Valid st.tab) (ha2 : a.2.Valid st.tab)
    (hb1 : b.1.Valid st.tab) (hb2 : b.2.Valid st.tab) :
    Made st (lexT a b st) fun X p => p.1.Valid X ∧ p.2.Valid X ∧
      ∀ M o o', OrdDen X M a o → OrdDen X M b o' → OrdDen X M p (o.then o') := by
  simp only [lexT]
  refine Made.bind' (B.not_made ha1) fun n st1 h1 hn => ?_
  refine Made.bind' (B.and_made (ha2.le h1) (hn _ (Le.refl _)).1) fun e st2 h2 he => ?_
  refine Made.bind' (B.and_made (he _ (Le.refl _)).1 (hb1.le (h1.trans h2))) fun e1 st3 h3 he1 => ?_
  refine Made.bind' (B.or_made (ha1.le (h1.trans (h2.trans h3))) (he1 _ (Le.refl _)).1) fun r1 st4 h4 hr1 => ?_
  refine Made.bind' (B.and_made (he _ (h3.trans h4)).1 (hb2.le (h1.trans (h2.trans (h3.trans h4)))))
    fun e2 st5 h5 he2 => ?_
  refine Made.bind' (B.or_made (ha1.le (h1.trans (h2.trans (h3.trans (h4.trans h5))))) (he2 _ (Le.refl _)).1)
    fun r2 st6 h6 hr2 => Made.pure' fun X hX => ⟨(hr1 X (by le_chain)).1, (hr2 X hX).1, fun M o o' hA hB => ?_⟩
  unfold OrdDen at hA hB ⊢
  simp only [(hr1 X (by le_chain)).2 M, (hr2 X (by le_chain)).2 M, (he1 X (by le_chain)).2 M,
    (he2 X (by le_chain)).2 M, (he X (by le_chain)).2 M, (hn X (by le_chain)).2 M, hA.1, hA.2, hB.1, hB.2]
  cases o <;> cases o' <;> exact ⟨rfl, rfl⟩

theorem erl_compare (a b : ErlangTerm) : compare a b = ErlangTerm.cmp a b := rfl

theorem string_compare_self (s : String) : compare s s = .eq := by
  simp only [compare, String.compare, compareOfLessAndEq]; simp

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

theorem val_str_beq (a b : Str) : (Val.str a == Val.str b) = decide (a.1 = b.1) := by
  show Val.beq _ _ = _
  simp only [Val.beq]; rw [Bool.eq_iff_iff]; simp

theorem intOrd_made {st : Interning} {x y : Tm .int} (hx : x.Valid st.tab) (hy : y.Valid st.tab) :
    Made st (intOrd x y st) fun X p => p.1.Valid X ∧ p.2.Valid X ∧ ∀ M (a b : Int), X.den M x.id = .int a →
      X.den M y.id = .int b → OrdDen X M p (ErlangTerm.cmp (.int a) (.int b)) := by
  simp only [intOrd]
  refine Made.bind' (B.lt_made hx hy) fun r1 st1 h1 hr1 => ?_
  refine Made.bind' (B.le_made (hx.le h1) (hy.le h1)) fun r2 st2 h2 hr2 => Made.pure' fun X hX =>
    ⟨(hr1 X (by le_chain)).1, (hr2 X hX).1, fun M a b ha hb => ?_⟩
  unfold OrdDen
  rw [(hr1 X (by le_chain)).2 M, (hr2 X hX).2 M, ha, hb]
  simp only [Val.toInt, ErlangTerm.cmp_int, (int_cmp a b).1, (int_cmp a b).2]; exact ⟨rfl, rfl⟩

theorem strOrd_made {st : Interning} {x y : Tm .str} (hx : x.Valid st.tab) (hy : y.Valid st.tab) :
    Made st (strOrd x y st) fun X p => p.1.Valid X ∧ p.2.Valid X ∧ ∀ M (a b : Str), X.den M x.id = .str a →
      X.den M y.id = .str b → OrdDen X M p (ErlangTerm.cmp (.bin a.1) (.bin b.1)) := by
  simp only [strOrd]
  refine Made.bind' (B.slt_made hx hy) fun r1 st1 h1 hr1 => ?_
  refine Made.bind' (B.eq_made (hx.le h1) (hy.le h1)) fun r2 st2 h2 hr2 => ?_
  refine Made.bind' (B.or_made (hr1 _ h2).1 (hr2 _ (Le.refl _)).1) fun r3 st3 h3 hr3 => Made.pure' fun X hX =>
    ⟨(hr1 X (by le_chain)).1, (hr3 X hX).1, fun M a b ha hb => ?_⟩
  unfold OrdDen
  simp only [(hr1 X (by le_chain)).2 M, (hr3 X hX).2 M, (hr2 X (by le_chain)).2 M, ha, hb]
  simp only [Val.toStr, ErlangTerm.cmp_bin, (string_cmp a.1 b.1).1, (string_cmp a.1 b.1).2, val_str_beq, Val.toBool]
  refine ⟨rfl, ?_⟩
  congr 1

theorem intsMapM_made {α : Type} (g : α → Int) : (as : List α) → {st : Interning} →
    Made st (as.mapM (fun a => B.int (g a)) st) fun X rs =>
      Forall2 (fun m r => r.Valid X ∧ ∀ M, X.den M r.id = .int m) (as.map g) rs
  | [], st => by rw [List.mapM_nil]; exact Made.pure' fun _ _ => trivial
  | a :: as, st => by
    rw [List.mapM_cons]
    refine Made.bind' (B.int_made (g a)) fun r st1 h1 hr => Made.bind' (intsMapM_made g as) fun rs st2 h2 hrs =>
      Made.pure' fun X hX => ⟨hr X (h2.trans hX), hrs X hX⟩

theorem byVariantT_made {s : SmtSort} {isK : Nat → Tm s → B (Tm .bool)} {z : Tm s} {n : Nat}
    {kz : SolverModel → Nat} {Q : SolverModel → Prop} {st0 : Interning}
    (hK : ∀ k < n, ∀ st : Interning, st0.tab.Le st.tab →
      Made st (isK k z st) fun X c => c.Valid X ∧ ∀ M, Q M → X.den M c.id = .bool (k == kz M)) :
    (ns : List Int) → (rs : List (Tm .int)) → (k : Nat) → k + ns.length ≤ n → {st : Interning} → st0.tab.Le st.tab →
    Forall2 (fun m r => r.Valid st.tab ∧ ∀ M, st.tab.den M r.id = .int m) ns rs →
    Made st (byVariantT isK z rs k st) fun X r => r.Valid X ∧
      ∀ M, Q M → (h1 : k ≤ kz M) → (h2 : kz M < k + ns.length) → X.den M r.id = .int (ns[kz M - k]'(by omega))
  | [], [], k, _, st, _, _ =>
    (B.int_made 0).mono fun X r _ h => ⟨h.1, fun M _ h1 h2 => absurd h2 (by simp; omega)⟩
  | [m], [r], k, _, st, _, ⟨hr, _⟩ => Made.pure' fun X hX => ⟨hr.1.le hX, fun M _ h1 h2 => by
      obtain rfl : kz M = k := by simp at h2; omega
      simp [den_le hX M hr.1.1, hr.2 M]⟩
  | m :: m' :: ms, r :: r' :: rs, k, hn, st, hz, ⟨hr, hrs⟩ => by
    simp only [byVariantT]
    simp only [List.length_cons] at hn
    refine Made.bind' (hK k (by omega) st hz) fun c st1 h1 hc => ?_
    refine Made.bind' (byVariantT_made hK (m' :: ms) (r' :: rs) (k + 1) (by simp; omega) (hz.trans h1)
      (forall2_imp_mem (fun _ _ _ _ h => ⟨h.1.le h1, fun M => by rw [den_le h1 M h.1.1]; exact h.2 M⟩) hrs))
      fun b st2 h2 hb => ?_
    have vi := B.ite_made (hc _ h2).1 (hr.1.le (h1.trans h2)) (hb _ (Le.refl _)).1
    refine vi.mono fun X x hX hx => ⟨hx.1, fun M hQ h1' h2' => ?_⟩
    rw [hx.2 M, (hc X (h2.trans (vi.le.trans hX))).2 M hQ]
    by_cases e : k = kz M
    · subst e; simp [den_le (h1.trans (h2.trans (vi.le.trans hX))) M hr.1.1, hr.2 M, Val.toBool]
    · have hne : (k == kz M) = false := by simpa using e
      simp only [hne, Val.toBool, Bool.false_eq_true, ite_false]
      rw [(hb X (vi.le.trans hX)).2 M hQ (by omega) (by simp at h2' ⊢; omega)]
      have hj : kz M - k = kz M - (k + 1) + 1 := by omega
      simp only [hj, List.getElem_cons_succ]
  | [], _ :: _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, h => h.elim
  | [_], _ :: _ :: _, _, _, _, _, h => h.2.elim
  | _ :: _ :: _, [_], _, _, _, _, h => h.2.elim

theorem enumOrd_made {s : SmtSort} {isK : Nat → Tm s → B (Tm .bool)} {x y : Tm s} (ats : List String)
    {kx ky : SolverModel → Nat} {Qx Qy : SolverModel → Prop} {st : Interning}
    (hKx : ∀ k < ats.length, ∀ st' : Interning, st.tab.Le st'.tab →
      Made st' (isK k x st') fun X c => c.Valid X ∧ ∀ M, Qx M → X.den M c.id = .bool (k == kx M))
    (hKy : ∀ k < ats.length, ∀ st' : Interning, st.tab.Le st'.tab →
      Made st' (isK k y st') fun X c => c.Valid X ∧ ∀ M, Qy M → X.den M c.id = .bool (k == ky M)) :
    Made st (enumOrd isK ats x y st) fun X p => p.1.Valid X ∧ p.2.Valid X ∧ ∀ M, Qx M → Qy M →
      (hkx : kx M < ats.length) → (hky : ky M < ats.length) → OrdDen X M p (compare ats[kx M] ats[ky M]) := by
  simp only [enumOrd]
  refine Made.bind' (Made.bind' (intsMapM_made (rank ats) ats) fun rs1 st1 h1 hrs1 =>
    byVariantT_made hKx _ rs1 0 (by simp) h1 (hrs1 _ (Le.refl _))) fun rx st2 h2 hrx => ?_
  refine Made.bind' (Made.bind' (intsMapM_made (rank ats) ats) fun rs2 st3 h3 hrs2 =>
    byVariantT_made hKy _ rs2 0 (by simp) (h2.trans h3) (hrs2 _ (Le.refl _))) fun ry st4 h4 hry => ?_
  refine Made.bind' (B.lt_made (hrx _ h4).1 (hry _ (Le.refl _)).1) fun r1 st5 h5 hr1 => ?_
  refine Made.bind' (B.le_made (hrx _ (h4.trans h5)).1 (hry _ h5).1) fun r2 st6 h6 hr2 =>
    Made.pure' fun X hX => ⟨(hr1 X (by le_chain)).1, (hr2 X hX).1, fun M qx qy hkx hky => ?_⟩
  have ex := (hrx X (by le_chain)).2 M qx (Nat.zero_le _) (by simpa using hkx)
  have ey := (hry X (by le_chain)).2 M qy (Nat.zero_le _) (by simpa using hky)
  simp only [Nat.sub_zero, List.getElem_map] at ex ey
  have mx := List.getElem_mem hkx
  have my := List.getElem_mem hky
  unfold OrdDen
  simp only [(hr1 X (by le_chain)).2 M, (hr2 X hX).2 M, ex, ey, Val.toInt, (string_cmp _ _).1, (string_cmp _ _).2,
    rank_lt_iff mx my, Int.le_iff_lt_or_eq]
  by_cases h : ats[kx M] = ats[ky M]
  · simp [h]
  · simp only [h, or_false]
    refine ⟨trivial, ?_⟩
    exact congrArg Val.bool (decide_eq_decide.2 ⟨fun h' => h'.elim id (fun e => absurd (rank_inj mx my e) h), .inl⟩)

theorem idOrd_made {d : Nat} {st : Interning} {x y : Tm (.dt d)} (hx : x.Valid st.tab) (hy : y.Valid st.tab) :
    Made st (idOrd d x y st) fun X p => p.1.Valid X ∧ p.2.Valid X ∧ ∀ M (a b : IdV), X.den M x.id = idVal d a →
      X.den M y.id = idVal d b → OrdDen X M p (Ty.cmp (T := T) .id a b) := by
  simp only [idOrd]
  refine Made.bind' tt_made fun t st1 h1 ht => ?_
  refine Made.bind' (B.lit_made false) fun f st2 h2 hf => ?_
  refine Made.bind' (B.is_made (k := 0) (by valid_chain)) fun fx st3 h3 hfx => ?_
  refine Made.bind' (B.is_made (k := 0) (by valid_chain)) fun fy st4 h4 hfy => ?_
  refine Made.bind' (B.sel_made (k := 0) (j := 0) (by valid_chain)) fun sx st5 h5 hsx => ?_
  refine Made.bind' (B.sel_made (k := 0) (j := 0) (by valid_chain)) fun sy st6 h6 hsy => ?_
  refine Made.bind' (intOrd_made (hsx _ h6).1 (hsy _ (Le.refl _)).1) fun io st7 h7 hio => ?_
  refine Made.bind' (B.sel_made (k := 0) (j := 1) (by valid_chain)) fun ix st8 h8 hix => ?_
  refine Made.bind' (B.sel_made (k := 0) (j := 1) (by valid_chain)) fun iy st9 h9 hiy => ?_
  refine Made.bind' (strOrd_made (hix _ h9).1 (hiy _ (Le.refl _)).1) fun so st10 h10 hso => ?_
  have hio' := hio _ (h8.trans (h9.trans h10))
  refine Made.bind' (lexT_made hio'.1 hio'.2.1 (hso _ (Le.refl _)).1 (hso _ (Le.refl _)).2.1) fun fr st11 h11 hfr => ?_
  refine Made.bind' (B.sel_made (k := 1) (j := 0) (by valid_chain)) fun nx st12 h12 hnx => ?_
  refine Made.bind' (B.sel_made (k := 1) (j := 0) (by valid_chain)) fun ny st13 h13 hny => ?_
  refine Made.bind' (strOrd_made (hnx _ h13).1 (hny _ (Le.refl _)).1) fun nr st14 h14 hnr => ?_
  have vt := ht st14.tab (by le_chain)
  have vf := hf st14.tab (by le_chain)
  have vfx := hfx st14.tab (by le_chain)
  have vfy := hfy st14.tab (by le_chain)
  have vfr := hfr st14.tab (by le_chain)
  have vnr := hnr st14.tab (Le.refl _)
  refine Made.bind' (B.ite_made vfy.1 vfr.1 vt.1) fun a1 st15 h15 ha1 => ?_
  refine Made.bind' (B.ite_made (vfy.1.le h15) (vf.1.le h15) (vnr.1.le h15)) fun a2 st16 h16 ha2 => ?_
  refine Made.bind' (B.ite_made (vfx.1.le (h15.trans h16)) (ha1 _ h16).1 (ha2 _ (Le.refl _)).1)
    fun p1 st17 h17 hp1 => ?_
  refine Made.bind' (B.ite_made (st := st17) (vfy.1.le (by le_chain)) (vfr.2.1.le (by le_chain)) (vt.1.le (by le_chain))) fun b1 st18 h18 hb1 => ?_
  refine Made.bind' (B.ite_made (st := st18) (vfy.1.le (by le_chain)) (vf.1.le (by le_chain)) (vnr.2.1.le (by le_chain))) fun b2 st19 h19 hb2 => ?_
  refine Made.bind' (B.ite_made (st := st19) (vfx.1.le (by le_chain)) (hb1 _ h19).1 (hb2 _ (Le.refl _)).1) fun p2 st20 h20 hp2 =>
    Made.pure' fun X hX => ⟨(hp1 X (by le_chain)).1, (hp2 X hX).1, fun M a b ha hb => ?_⟩
  have hsel {s : SmtSort} {k j : Nat} {z : Tm (.dt d)} {r : Tm s} {sti : Interning}
      (hr : ∀ T, sti.tab.Le T → r.Valid T ∧ ∀ M, T.den M r.id = M.sel d k j (T.den M z.id)) (hle : sti.tab.Le X)
      {c : IdV} (hz : X.den M z.id = idVal d c) : X.den M r.id = M.sel d k j (idVal d c) := by
    rw [(hr X hle).2 M, hz]
  unfold OrdDen
  rw [(hp1 X (by le_chain)).2 M, (hp2 X hX).2 M, (ha1 X (by le_chain)).2 M, (ha2 X (by le_chain)).2 M,
    (hb1 X (by le_chain)).2 M, (hb2 X (by le_chain)).2 M, (hfx X (by le_chain)).2 M, (hfy X (by le_chain)).2 M,
    (ht X (by le_chain)).2 M, (hf X (by le_chain)).2 M, ha, hb]
  cases a with
  | fresh s i =>
    cases b with
    | fresh s' i' =>
      have e := (hfr X (by le_chain)).2.2 M _ _
        ((hio X (by le_chain)).2.2 M s s' (by rw [hsel hsx (by le_chain) ha]; simp [idVal])
          (by rw [hsel hsy (by le_chain) hb]; simp [idVal]))
        ((hso X (by le_chain)).2.2 M i i' (by rw [hsel hix (by le_chain) ha]; simp [idVal])
          (by rw [hsel hiy (by le_chain) hb]; simp [idVal]))
      simp only [idVal, Val.is, beq_self_eq_true, Bool.and_self, Val.toBool, ite_true, e.1, e.2]
      simp [Ty.cmp, Ty.erl, erl_compare, ErlangTerm.cmp_pair]
    | named n =>
      simp only [idVal, Val.is, beq_self_eq_true, Bool.and_self, Val.toBool, ite_true]
      simp [Ty.cmp, Ty.erl, erl_compare, ErlangTerm.cmp_tuple_bin]
  | named n =>
    cases b with
    | fresh s' i' =>
      simp only [idVal, Val.is, beq_self_eq_true, Bool.and_self, Val.toBool, ite_true]
      simp [Ty.cmp, Ty.erl, erl_compare, ErlangTerm.cmp_bin_tuple]
    | named n' =>
      have e := (hnr X (by le_chain)).2.2 M n n' (by rw [hsel hnx (by le_chain) ha]; simp [idVal])
        (by rw [hsel hny (by le_chain) hb]; simp [idVal])
      simp only [idVal, Val.is, beq_self_eq_true, Val.toBool, e.1, e.2]
      simp [Ty.cmp, Ty.erl, erl_compare, ErlangTerm.cmp_bin]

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

variable (T) in
/-- An order's tests on any two valid terms: built valid, and for values related to the terms, their order. -/
def OrdOk (L : Layout) (t : Ty) (o : OrdT (L.sort t)) : Prop :=
  ∀ (st : Interning) (x y : Tm (L.sort t)), x.Valid st.tab → y.Valid st.tab →
    Made st (o x y st) fun X p => p.1.Valid X ∧ p.2.Valid X ∧ ∀ M (ht : t.isStructureFree T = true) (a b : t.den0 T),
      RelV (T := T) L t (Ty.up t ht a) (X.den M x.id) → RelV (T := T) L t (Ty.up t ht b) (X.den M y.id) →
      OrdDen X M p (Ty.cmp t a b)

theorem ordFieldsBy_made (L : Layout) (d : Nat) : (ts : List Ty) → (o : (t : Ty) → t ∈ ts → Option (OrdT (L.sort t))) →
    (∀ t (ht : t ∈ ts) f, o t ht = some f → OrdOk T L t f) →
    (j : Nat) → (f : OrdT (.dt d)) → ordFieldsBy L d ts o j = some f →
    {st : Interning} → (x y : Tm (.dt d)) → x.Valid st.tab → y.Valid st.tab →
    Made st (f x y st) fun X p => p.1.Valid X ∧ p.2.Valid X ∧ ∀ M (hts : (Ty.tuple ts).isStructureFree T = true)
      (a b : (Ty.tuple ts).den0 T) (xv yv : List Val), RelVs (T := T) L ts (Ty.up _ hts a) xv →
      RelVs (T := T) L ts (Ty.up _ hts b) yv →
      (∀ i (hi : i < xv.length), M.sel d 0 (j + i) (X.den M x.id) = xv[i]) →
      (∀ i (hi : i < yv.length), M.sel d 0 (j + i) (X.den M y.id) = yv[i]) →
      OrdDen X M p (ErlangTerm.cmps (Dens.mapMem ts a fun t _ z => Ty.erl t z)
        (Dens.mapMem ts b fun t _ z => Ty.erl t z))
  | [], _, _, _, p, h, st, _, _, _, _ => by
    simp only [ordFieldsBy, Option.some.injEq] at h; subst h
    refine Made.bind' (B.lit_made false) fun a st1 h1 ha => Made.bind' tt_made fun b st2 h2 hb =>
      Made.pure' fun X hX => ⟨(ha X (h2.trans hX)).1, (hb X hX).1, fun M _ _ _ _ _ _ _ _ _ => ?_⟩
    unfold OrdDen
    rw [(ha X (h2.trans hX)).2 M, (hb X hX).2 M]
    exact ⟨rfl, rfl⟩
  | t :: ts, o, ih, j, p, h, st, x, y, hx, hy => by
    simp only [ordFieldsBy] at h
    obtain ⟨p1, hp1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p2, hp2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    refine Made.bind' (B.sel_made (s := L.sort t) (k := 0) (j := j) hx) fun sx st1 g1 hsx => ?_
    refine Made.bind' (B.sel_made (s := L.sort t) (k := 0) (j := j) (hy.le g1)) fun sy st2 g2 hsy => ?_
    refine Made.bind' (ih t List.mem_cons_self p1 hp1 st2 sx sy (hsx _ g2).1 (hsy _ (Le.refl _)).1)
      fun q1 st3 g3 hq1 => ?_
    refine Made.bind' (ordFieldsBy_made L d ts _ (fun u hu => ih u (List.mem_cons_of_mem _ hu)) (j + 1) p2 hp2 x y
      (hx.le (g1.trans (g2.trans g3))) (hy.le (g1.trans (g2.trans g3)))) fun q2 st4 g4 hq2 => ?_
    have vq1 := hq1 _ g4
    have vl := lexT_made vq1.1 vq1.2.1 (hq2 _ (Le.refl _)).1 (hq2 _ (Le.refl _)).2.1
    refine vl.mono fun X p hX hp => ⟨hp.1, hp.2.1, fun M hts a b xv yv ha hb hxs hys => ?_⟩
    have lX : st4.tab.Le X := vl.le.trans hX
    have ht : t.isStructureFree T = true := by
      simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Bool.and_eq_true] at hts; exact hts.1
    have hts' : (Ty.tuple ts).isStructureFree T = true := by
      simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Bool.and_eq_true] at hts ⊢; exact hts.2
    obtain ⟨a1, as⟩ := a
    obtain ⟨b1, bs⟩ := b
    erw [Ty.up_tuple t ts hts ht hts'] at ha hb
    obtain ⟨v, vs, rfl, hav, has⟩ := ha
    obtain ⟨w, ws, rfl, hbw, hbs⟩ := hb
    have r1 := (hq1 X (g4.trans lX)).2.2 M ht a1 b1
      (by rw [(hsx X (by le_chain)).2 M, ← Nat.add_zero j, hxs 0 (by simp)]; exact hav)
      (by rw [(hsy X (by le_chain)).2 M, ← Nat.add_zero j, hys 0 (by simp)]; exact hbw)
    have r2 := (hq2 X lX).2.2 M hts' as bs vs ws has hbs
      (fun i hi => by have := hxs (i + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
      (fun i hi => by have := hys (i + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
    rw [Dens.mapMem_cons, Dens.mapMem_cons]
    exact hp.2.2 M _ _ r1 r2

theorem ctor_sel {M : SolverModel} {d k : Nat} {v : Val} {xv : List Val} (h : v = .ctor d k xv) :
    ∀ i (hi : i < xv.length), M.sel d k (0 + i) v = xv[i] := fun i hi => by
  rw [h, Nat.zero_add, SolverModel.sel_self _ hi]

/-- The index of a constructor value's variant. -/
def ctorIdx : Val → Nat
  | .ctor _ k _ => k
  | _ => 0

theorem is_ctor_made (d : Nat) {k : Nat} {st st' : Interning} {x : Tm (.dt d)} (hx : x.Valid st.tab)
    (hle : st.tab.Le st'.tab) :
    Made st' (B.is d k x st') fun X c => c.Valid X ∧
      ∀ M, (∃ j, st.tab.den M x.id = .ctor d j []) → X.den M c.id = .bool (k == ctorIdx (st.tab.den M x.id)) :=
  (B.is_made (k := k) (hx.le hle)).mono fun X c hX hc => ⟨hc.1, fun M ⟨j, hj⟩ => by
    rw [hc.2 M, den_le ((B.is_made (k := k) (hx.le hle)).le.trans hX |> hle.trans) M hx.1, hj]
    simp only [Val.is, ctorIdx, beq_self_eq_true, Bool.true_and]
    rw [Bool.beq_comm]⟩

/-- An enumeration's order on constructor values without fields: the order of their variants' names. -/
theorem enumAdt_made (d : Nat) (ats : List String) {st : Interning} {x y : Tm (.dt d)} (hx : x.Valid st.tab)
    (hy : y.Valid st.tab) :
    Made st (enumOrd (B.is d) ats x y st) fun X p => p.1.Valid X ∧ p.2.Valid X ∧ ∀ M kx ky,
      X.den M x.id = .ctor d kx [] → X.den M y.id = .ctor d ky [] → (hkx : kx < ats.length) →
      (hky : ky < ats.length) → OrdDen X M p (compare ats[kx] ats[ky]) := by
  have hm := enumOrd_made (isK := B.is d) (x := x) (y := y) ats
    (kx := fun M => ctorIdx (st.tab.den M x.id)) (ky := fun M => ctorIdx (st.tab.den M y.id))
    (fun k _ st' hle => is_ctor_made d hx hle) (fun k _ st' hle => is_ctor_made d hy hle)
  refine hm.mono fun X p hX hp => ⟨hp.1, hp.2.1, fun M kx ky ex ey hkx hky => ?_⟩
  have lX : st.tab.Le X := hm.le.trans hX
  rw [den_le lX M hx.1] at ex
  rw [den_le lX M hy.1] at ey
  have := hp.2.2 M ⟨_, ex⟩ ⟨_, ey⟩ (by simp only [ex, ctorIdx]; exact hkx) (by simp only [ey, ctorIdx]; exact hky)
  simpa only [ex, ey, ctorIdx] using this

theorem ordAltsBy_made (L : Layout) (d : Nat) (vs : List (Alt Ty))
    (o : (v : Alt Ty) → v ∈ vs → (t : Ty) → t ∈ v.tys → Option (OrdT (L.sort t)))
    (ih : ∀ v (hv : v ∈ vs) t (ht : t ∈ v.tys) f, o v hv t ht = some f → OrdOk T L t f)
    (f : OrdT (.dt d)) (hf : ordAltsBy L d vs o = some f) {st : Interning} (x y : Tm (.dt d)) (hx : x.Valid st.tab)
    (hy : y.Valid st.tab) :
    Made st (f x y st) fun X p => p.1.Valid X ∧ p.2.Valid X ∧ ∀ M (h : Ty.isStructureFreess T vs = true)
      (a b : (Ty.semAltsWith Dsl.base T vs).1),
      RelAlts (T := T) L d 0 vs (Ty.upAlts vs h a) (X.den M x.id) →
      RelAlts (T := T) L d 0 vs (Ty.upAlts vs h b) (X.den M y.id) →
      OrdDen X M p (compare
        (ErlangTerm.variant (atomName (vs.get (Alts.view a).1).name) (Dens.mapMem _ (Alts.view a).2 fun t _ z => Ty.erl t z))
        (ErlangTerm.variant (atomName (vs.get (Alts.view b).1).name) (Dens.mapMem _ (Alts.view b).2 fun t _ z => Ty.erl t z))) := by
  match vs, o, ih, hf with
  | [], _, _, hf =>
    simp only [ordAltsBy, List.all_nil, ite_true, Option.some.injEq] at hf
    subst hf
    exact (enumAdt_made d _ hx hy).mono fun X p _ hp => ⟨hp.1, hp.2.1, fun _ _ a => nomatch a⟩
  | [v], o, ih, hf =>
    simp only [ordAltsBy] at hf
    refine (ordFieldsBy_made L d v.tys _ (ih v List.mem_cons_self) 0 f hf x y hx hy).mono
      fun X p _ hp => ⟨hp.1, hp.2.1, fun M h a b ha hb => ?_⟩
    have hv : (Ty.tuple v.tys).isStructureFree T = true := by
      have h' := h; simp only [Ty.isStructureFreess_cons, Bool.and_eq_true] at h'; simpa using h'.1
    match a, b, ha, hb with
    | .inr a, _, _, _ => exact nomatch a
    | .inl _, .inr b, _, _ => exact nomatch b
    | .inl a, .inl b, ha, hb =>
      rw [Ty.upAlts_inl _ _ h hv a] at ha
      rw [Ty.upAlts_inl _ _ h hv b] at hb
      obtain ⟨xv, hxv, ha⟩ := ha
      obtain ⟨yv, hyv, hb⟩ := hb
      have hfo := hp.2.2 M hv a b xv yv ha hb (ctor_sel hxv) (ctor_sel hyv)
      show OrdDen X M p (compare (ErlangTerm.variant (atomName v.name) (Dens.mapMem v.tys a fun t _ z => Ty.erl t z))
        (ErlangTerm.variant (atomName v.name) (Dens.mapMem v.tys b fun t _ z => Ty.erl t z)))
      rw [variant_cmp_same _ _ _ ((Dens.length_mapMem _ _ _).trans (Dens.length_mapMem _ _ _).symm)]
      exact hfo
  | v1 :: v2 :: vs, o, ih, hf =>
    simp only [ordAltsBy] at hf
    split at hf
    · rename_i he
      cases hf
      refine (enumAdt_made d _ hx hy).mono fun X p hX hp => ⟨hp.1, hp.2.1, fun M h a b ha hb => ?_⟩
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
      have := hp.2.2 M _ _ ex ey (by rw [hlen]; exact (Alts.view a).1.2) (by rw [hlen]; exact (Alts.view b).1.2)
      simp only [List.getElem_map] at this
      show OrdDen X M _ (ErlangTerm.cmp (.atom _) (.atom _))
      rw [ErlangTerm.cmp_atom]; exact this
    · cases hf

theorem boolIs_made {st st' : Interning} {x : Tm .bool} (hx : x.Valid st.tab) (hle : st.tab.Le st'.tab) {k : Nat}
    (hk : k < 2) :
    Made st' (boolIs k x st') fun X c => c.Valid X ∧
      ∀ M, (∃ u, st.tab.den M x.id = .bool u) → X.den M c.id = .bool (k == cond (st.tab.den M x.id).toBool 0 1) := by
  match k, hk with
  | 0, _ =>
    exact Made.pure' fun X hX => ⟨hx.le (hle.trans hX), fun M ⟨u, hu⟩ => by
      rw [den_le (hle.trans hX) M hx.1, hu]; cases u <;> rfl⟩
  | 1, _ =>
    have hn := B.not_made (hx.le hle)
    exact hn.mono fun X c hX hc => ⟨hc.1, fun M ⟨u, hu⟩ => by
      rw [hc.2 M, den_le (hle.trans (hn.le.trans hX)) M hx.1, hu]; cases u <;> rfl⟩

theorem ordOf_made (L : Layout) : (t : Ty) → (f : OrdT (L.sort t)) → ordOf? L T t = some f → OrdOk T L t f
  | .int, f, h => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    exact fun st x y hx hy => (intOrd_made hx hy).mono fun X p _ hp => ⟨hp.1, hp.2.1, fun M _ a b ha hb => by
      simp only [Ty.cmp, Ty.erl]
      exact hp.2.2 M a b ((RelWith_int (D := Dsl.val T) L).1 ha) ((RelWith_int (D := Dsl.val T) L).1 hb)⟩
  | .span, f, h => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    exact fun st x y hx hy => (intOrd_made hx hy).mono fun X p _ hp => ⟨hp.1, hp.2.1, fun M _ a b ha hb => by
      simp only [Ty.cmp, Ty.erl]
      exact hp.2.2 M a b ((RelWith_span (D := Dsl.val T) L).1 ha) ((RelWith_span (D := Dsl.val T) L).1 hb)⟩
  | .point _, f, h => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    exact fun st x y hx hy => (intOrd_made hx hy).mono fun X p _ hp => ⟨hp.1, hp.2.1, fun M _ a b ha hb => by
      simp only [Ty.cmp, Ty.erl]
      exact hp.2.2 M a b ((RelWith_point (D := Dsl.val T) L).1 ha) ((RelWith_point (D := Dsl.val T) L).1 hb)⟩
  | .str, f, h => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    exact fun st x y hx hy => (strOrd_made hx hy).mono fun X p _ hp => ⟨hp.1, hp.2.1, fun M _ a b ha hb => by
      simp only [Ty.cmp, Ty.erl]
      exact hp.2.2 M _ _ ((RelWith_str (D := Dsl.val T) L).1 ha) ((RelWith_str (D := Dsl.val T) L).1 hb)⟩
  | .id, f, h => by
    simp only [ordOf?] at h
    obtain ⟨_, hfind, rfl⟩ := Option.map_eq_some_iff.1 h
    exact fun st x y hx hy => (idOrd_made hx hy).mono fun X p _ hp => ⟨hp.1, hp.2.1, fun M _ a b ha hb => by
      obtain ⟨d, n, hf, ha⟩ := (RelWith_id L).1 ha
      obtain ⟨d', n', hf', hb⟩ := (RelWith_id L).1 hb
      rw [hf] at hf'; cases hf'
      rw [← Layout.dtOf_eq hf] at ha hb
      exact hp.2.2 M a b ha hb⟩
  | .tuple ts, f, h => by
    rw [ordOf?] at h
    obtain ⟨⟨d0, n0⟩, hfind, h⟩ := Option.bind_eq_some_iff.1 h
    exact fun st x y hx hy => (ordFieldsBy_made L _ ts _ (fun u _ g hg => ordOf_made L u g hg) 0 f h x y hx hy).mono
      fun X p _ hp => ⟨hp.1, hp.2.1, fun M ht a b ha hb => by
        obtain ⟨d, n, xv, hf, hxv, ha⟩ := (RelWith_tuple L).1 ha
        obtain ⟨d', n', yv, hf', hyv, hb⟩ := (RelWith_tuple L).1 hb
        rw [hf] at hf'; cases hf'
        rw [← Layout.dtOf_eq hf] at hxv hyv
        have hfo := hp.2.2 M ht a b xv yv ha hb (ctor_sel hxv) (ctor_sel hyv)
        simp only [Ty.cmp]; rw [Ty.erl, Ty.erl]
        show OrdDen X M p (ErlangTerm.cmp _ _)
        have hl := (Dens.length_mapMem (D := Dsl.base) ts a fun t _ z => Ty.erl t z).trans
          (Dens.length_mapMem (D := Dsl.base) ts b fun t _ z => Ty.erl t z).symm
        rw [ErlangTerm.cmp_tuple, ite_eq_left_of_eq_true _ _ (eq_true hl)]
        exact hfo⟩
  | .bool, f, h => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    intro st x y hx hy
    have hm := enumOrd_made (isK := boolIs) (x := x) (y := y) ["true", "false"]
      (kx := fun M => cond (st.tab.den M x.id).toBool 0 1) (ky := fun M => cond (st.tab.den M y.id).toBool 0 1)
      (fun k hk st' hle => boolIs_made hx hle hk) (fun k hk st' hle => boolIs_made hy hle hk)
    refine hm.mono fun X p hX hp => ⟨hp.1, hp.2.1, fun M _ a b ha hb => ?_⟩
    have lX : st.tab.Le X := hm.le.trans hX
    have hsx : st.tab.den M x.id = .bool a := by rw [← den_le lX M hx.1]; exact (RelWith_bool (D := Dsl.val T) L).1 ha
    have hsy : st.tab.den M y.id = .bool b := by rw [← den_le lX M hy.1]; exact (RelWith_bool (D := Dsl.val T) L).1 hb
    have := hp.2.2 M ⟨a, hsx⟩ ⟨b, hsy⟩ (by simp only [hsx, Val.toBool]; cases a <;> decide)
      (by simp only [hsy, Val.toBool]; cases b <;> decide)
    simp only [hsx, hsy, Val.toBool] at this
    simp only [Ty.cmp]
    cases a <;> cases b <;> (simp only [Ty.erl]; rw [erl_compare, ErlangTerm.cmp_atom]; exact this)
  | .adt i args, f, h => by
    rw [ordOf?] at h
    obtain ⟨⟨d0, n0⟩, hfind, h⟩ := Option.bind_eq_some_iff.1 h
    exact fun st x y hx hy => (ordAltsBy_made L _ _ _ (fun _ _ u _ g hg => ordOf_made L u g hg) f h x y hx hy).mono
      fun X p _ hp => ⟨hp.1, hp.2.1, fun M ht a b ha hb => by
        obtain ⟨d, n, hf, ha⟩ := (RelWith_adt L).1 ha
        obtain ⟨d', n', hf', hb⟩ := (RelWith_adt L).1 hb
        rw [hf] at hf'; cases hf'
        rw [← Layout.dtOf_eq hf] at ha hb
        rw [Ty.up_adt _ _ ht a, Adt.toAlts_ofAlts] at ha
        rw [Ty.up_adt _ _ ht b, Adt.toAlts_ofAlts] at hb
        have hfo := hp.2.2 M _ _ _ ha hb
        simp only [Ty.cmp]; rw [Ty.erl, Ty.erl]
        exact hfo⟩
  | .list _, _, h | .bag _, _, h | .table .., _, h | .fn .., _, h | .param _, _, h | .dsl .., _, h => by
    simp [ordOf?] at h
termination_by t => t.size T

end

end Tazuna.Smt
