import Tazuna.Smt.Wf
import Tazuna.Semantics.Order

namespace Tazuna.Smt

open Tazuna.Ir

/-- An order's two tests in `t`: strictly before, and before or equal. -/
abbrev LtLe (t : TermTable) := TmIn t .bool × TmIn t .bool

def LtLe.lift {t u : TermTable} (p : LtLe t) (h : t.Le u) : LtLe u := (p.1.lift h, p.2.lift h)

/-- `a`'s tests, then `b`'s where `a` finds the two equal. -/
def lexT {t : TermTable} (a b : LtLe t) : Build t LtLe :=
  (G.not a.1).bind fun h1 n =>
  (G.and (a.2.lift h1) n).bind fun h2 eq =>
  (G.and eq (b.1.lift (by le_chain))).bind fun h3 e1 =>
  (G.or (a.1.lift (by le_chain)) e1).bind fun h4 lt =>
  (G.and (eq.lift (by le_chain)) (b.2.lift (by le_chain))).bind fun h5 e2 =>
  (G.or (a.1.lift (by le_chain)) e2).bind fun h6 le =>
  .pure (lt.lift (by le_chain), le)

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

/-- Of `rs`, the one at `z`'s variant, counted from `k`. -/
def byVariantT {s : SmtSort} (isK : {u : TermTable} → Nat → TmIn u s → Build u (TmIn · .bool)) :
    {t : TermTable} → TmIn t s → (rs : List (Tm .int)) → AllIn (@Tm.Valid .int) t rs → Nat → Build t (TmIn · .int)
  | _, _, [], _, _ => G.int 0
  | _, _, [r], h, _ => .pure ⟨r.id, h r (.head _)⟩
  | _, z, r :: r' :: rs, h, k =>
    (isK k z).bind fun h1 c =>
    (byVariantT isK (z.lift h1) (r' :: rs) (fun x hx => (h x (.tail _ hx)).le h1) (k + 1)).bind fun h2 b =>
    G.ite (c.lift h2) ⟨r.id, (h r (.head _)).le (by le_chain)⟩ b

/-- An order of a sort's terms, in any table. -/
abbrev OrdT (s : SmtSort) := (t : TermTable) → TmIn t s → TmIn t s → Build t LtLe

/-- The rank of `z`'s variant's name among `ats`. -/
def variantRankT {s : SmtSort} (isK : {u : TermTable} → Nat → TmIn u s → Build u (TmIn · .bool)) (ats : List String)
    {t : TermTable} (z : TmIn t s) : Build t (TmIn · .int) :=
  (G.mapT TmIn.plain ats fun _ a _ => G.int (rank ats a)).bind fun h rs => byVariantT isK (z.lift h) rs.val rs.valid 0

/-- The order of integers. -/
def intOrd : OrdT .int := fun _ x y =>
  (G.lt x y).bind fun h1 a =>
  (G.le (x.lift h1) (y.lift h1)).bind fun h2 b => .pure (a.lift h2, b)

def enumOrd {s : SmtSort} (isK : {u : TermTable} → Nat → TmIn u s → Build u (TmIn · .bool)) (ats : List String) :
    OrdT s := fun _ x y =>
  (variantRankT isK ats x).bind fun h1 rx =>
  (variantRankT isK ats (y.lift h1)).bind fun h2 ry => intOrd _ (rx.lift h2) ry

/-- The order of strings. -/
def strOrd : OrdT .str := fun _ x y =>
  (G.slt x y).bind fun h1 a =>
  (G.eq (x.lift h1) (y.lift h1)).bind fun h2 e =>
  (G.or (a.lift h2) e).bind fun h3 b => .pure (a.lift (by le_chain), b)

/-- The order of ids, a fresh id's variant after a named one's. -/
def idOrd (d : Nat) : OrdT (.dt d) := fun _ x y =>
  (G.lit true).bind fun h1 t =>
  (G.lit false).bind fun h2 f =>
  (G.is d 0 (x.lift (by le_chain))).bind fun h3 fx =>
  (G.is d 0 (y.lift (by le_chain))).bind fun h4 fy =>
  (G.sel d 0 0 (x.lift (by le_chain))).bind fun h5 sx =>
  (G.sel d 0 0 (y.lift (by le_chain))).bind fun h6 sy =>
  (intOrd _ (sx.lift h6) sy).bind fun h7 so =>
  (G.sel d 0 1 (x.lift (by le_chain))).bind fun h8 ix =>
  (G.sel d 0 1 (y.lift (by le_chain))).bind fun h9 iy =>
  (strOrd _ (ix.lift h9) iy).bind fun h10 io =>
  (lexT (so.lift (by le_chain)) io).bind fun h11 fr =>
  (G.sel d 1 0 (x.lift (by le_chain))).bind fun h12 nx =>
  (G.sel d 1 0 (y.lift (by le_chain))).bind fun h13 ny =>
  (strOrd _ (nx.lift h13) ny).bind fun h14 nr =>
  (G.ite (fy.lift (by le_chain)) (fr.1.lift (by le_chain)) (t.lift (by le_chain))).bind fun h15 a1 =>
  (G.ite (fy.lift (by le_chain)) (f.lift (by le_chain)) (nr.1.lift (by le_chain))).bind fun h16 a2 =>
  (G.ite (fx.lift (by le_chain)) (a1.lift h16) a2).bind fun h17 lt =>
  (G.ite (fy.lift (by le_chain)) (fr.2.lift (by le_chain)) (t.lift (by le_chain))).bind fun h18 b1 =>
  (G.ite (fy.lift (by le_chain)) (f.lift (by le_chain)) (nr.2.lift (by le_chain))).bind fun h19 b2 =>
  (G.ite (fx.lift (by le_chain)) (b1.lift h19) b2).bind fun h20 le =>
  .pure (lt.lift (by le_chain), le)

def boolIs {t : TermTable} (k : Nat) (x : TmIn t .bool) : Build t (TmIn · .bool) := if k = 0 then .pure x else G.not x

section
variable (L : LayoutTypes)

/-- The lexicographic order of datatype `d`'s fields from position `j`, the order of each field type by `o`. -/
def ordFieldsBy (d : Nat) : (ts : List Ty) → ((t : Ty) → t ∈ ts → Option (OrdT (L.sort t))) → Nat → Option (OrdT (.dt d))
  | [], _, _ => some fun _ _ _ => (G.lit false).bind fun _ a => (G.lit true).bind fun h b => .pure (a.lift h, b)
  | t :: ts, o, j => do
    let a ← o t List.mem_cons_self
    let b ← ordFieldsBy d ts (fun u h => o u (List.mem_cons_of_mem _ h)) (j + 1)
    pure fun _ x y =>
      (G.sel d 0 j x).bind fun h1 sx =>
      (G.sel d 0 j (y.lift h1)).bind fun h2 sy =>
      (a _ (sx.lift h2) sy).bind fun h3 p =>
      (b _ (x.lift (by le_chain)) (y.lift (by le_chain))).bind fun h4 q => lexT (p.lift h4) q

/-- The order of a declared type's datatype `d` with variants `vs`: a single variant's fields lexicographically,
else the variants' atoms when no variant has fields; the field types' orders by `o`. -/
def ordAltsBy (d : Nat) : (vs : List (Alt Ty)) →
    ((v : Alt Ty) → v ∈ vs → (t : Ty) → t ∈ v.tys → Option (OrdT (L.sort t))) → Option (OrdT (.dt d))
  | [v], o => ordFieldsBy L d v.tys (o v List.mem_cons_self) 0
  | vs, _ => if vs.all (·.fields.isEmpty) then some (enumOrd (G.is d) (vs.map (atomName ·.name))) else none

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

variable {T : Ir.Signatures}
variable {M : SolverModel}

/-- `p`'s tests are those of `o`. -/
def OrdDen (X : TermTable) (M : SolverModel) {t : TermTable} (p : LtLe t) (o : Ordering) : Prop :=
  X.den M p.1.id = .bool (o == .lt) ∧ X.den M p.2.id = .bool o.isLE

open TermTable

theorem lexT_keeps {t : TermTable} (a b : LtLe t) : (lexT a b).Keeps fun X p =>
    ∀ M o o', OrdDen X M a o → OrdDen X M b o' → OrdDen X M p (o.then o') := by
  unfold lexT
  refine .bind (G.not_keeps _) fun h1 n hn => ?_
  refine .bind (G.and_keeps _ _) fun h2 e he => ?_
  refine .bind (G.and_keeps _ _) fun h3 e1 he1 => ?_
  refine .bind (G.or_keeps _ _) fun h4 r1 hr1 => ?_
  refine .bind (G.and_keeps _ _) fun h5 e2 he2 => ?_
  refine .bind (G.or_keeps _ _) fun h6 r2 hr2 X hX M o o' hA hB => ?_
  have en := (hn X (by le_chain) M).trans (by rw [hA.1])
  have ee := he X (by le_chain) M hA.2 fun _ => en
  have e1 := hr1 X (by le_chain) M hA.1 fun _ => he1 X (by le_chain) M ee fun _ => hB.1
  have e2 := hr2 X hX M hA.1 fun _ => he2 X (by le_chain) M ee fun _ => hB.2
  refine ⟨e1.trans ?_, e2.trans ?_⟩ <;> cases o <;> cases o' <;> rfl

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

theorem intOrd_keeps {t : TermTable} (x y : TmIn t .int) : (intOrd t x y).Keeps fun X p =>
    ∀ M (a b : Int), X.den M x.id = .int a → X.den M y.id = .int b →
      OrdDen X M p (ErlangTerm.cmp (.int a) (.int b)) := by
  unfold intOrd
  refine .bind (G.lt_keeps _ _) fun h1 r1 hr1 => .bind (G.le_keeps _ _) fun h2 r2 hr2 X hX M a b ha hb => ?_
  unfold OrdDen
  simp only [Build.pure, TmIn.lift_id, hr1 X (by le_chain) M, hr2 X hX M, ha, hb]
  simp only [Val.toInt, ErlangTerm.cmp_int, (int_cmp a b).1, (int_cmp a b).2]; exact ⟨rfl, rfl⟩

theorem strOrd_keeps {t : TermTable} (x y : TmIn t .str) : (strOrd t x y).Keeps fun X p =>
    ∀ M (a b : Str), X.den M x.id = .str a → X.den M y.id = .str b →
      OrdDen X M p (ErlangTerm.cmp (.bin a.1) (.bin b.1)) := by
  unfold strOrd
  refine .bind (G.slt_keeps _ _) fun h1 r1 hr1 => .bind (G.eq_keeps _ _) fun h2 r2 hr2 =>
    .bind (G.or_keeps _ _) fun h3 r3 hr3 X hX M a b ha hb => ?_
  unfold OrdDen
  simp only [Build.pure, TmIn.lift_id, hr1 X (by le_chain) M,
    hr3 X hX M (hr1 X (by le_chain) M) fun _ => hr2 X (by le_chain) M, ha, hb]
  simp only [Val.toStr, ErlangTerm.cmp_bin, (string_cmp a.1 b.1).1, (string_cmp a.1 b.1).2, val_str_beq]
  refine ⟨rfl, ?_⟩
  congr 1

section
variable {s : SmtSort} {isK : {u : TermTable} → Nat → TmIn u s → Build u (TmIn · .bool)} {Q : Val → Prop} {κ : Val → Nat}
  {n : Nat} (hK : ∀ {u : TermTable} (z : TmIn u s) (k : Nat), k < n → (isK k z).Keeps fun X c =>
    ∀ M, Q (X.den M z.id) → X.den M c.id = .bool (k == κ (X.den M z.id)))
include hK

theorem byVariantT_keeps : {t : TermTable} → (z : TmIn t s) → (ns : List Int) → (rs : List (Tm .int)) →
    (h : AllIn (@Tm.Valid .int) t rs) → (k : Nat) → k + ns.length ≤ n →
    (∀ X, t.Le X → Forall2 (fun m r => ∀ M, X.den M r.id = .int m) ns rs) →
    (byVariantT isK z rs h k).Keeps fun X r => ∀ M, Q (X.den M z.id) → k ≤ κ (X.den M z.id) →
      ∀ m, ns[κ (X.den M z.id) - k]? = some m → X.den M r.id = .int m
  | _, _, [], [], _, _, _, _ => fun _ _ _ _ _ _ h => by simp at h
  | _, _, [m], [r], _, _, _, hrs => fun X hX M _ _ m' h => by
      have := List.mem_of_getElem? h
      obtain rfl := List.mem_singleton.1 this
      exact (hrs X hX).1 M
  | t, z, m :: m' :: ms, r :: r' :: rs, h, k, hn, hrs => by
    simp only [byVariantT]
    simp only [List.length_cons] at hn
    refine .bind (hK z k (by omega)) fun h1 c hc => ?_
    refine .bind (byVariantT_keeps _ (m' :: ms) (r' :: rs) _ (k + 1) (by simp; omega)
      fun X hX => (hrs X (by le_chain)).2) fun h2 b hb => ?_
    refine (G.ite_keeps _ _ _).mono fun X hX hx M hQ hk m0 hm => ?_
    have lX := (Build.le _).trans hX
    rw [hx M]
    simp only [TmIn.lift_id, hc X (by le_chain) M hQ]
    by_cases e : k = κ (X.den M z.id)
    · rw [← e] at hm
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hm
      subst hm
      simpa [← e, Val.toBool] using (hrs X (by le_chain)).1 M
    · have hne : (k == κ (X.den M z.id)) = false := by simpa using e
      simp only [hne, Val.toBool, Bool.false_eq_true, ite_false]
      refine hb X lX M hQ (by simp only [TmIn.lift_id]; omega) m0 ?_
      have hj : κ (X.den M z.id) - k = κ (X.den M z.id) - (k + 1) + 1 := by omega
      rw [hj, List.getElem?_cons_succ] at hm
      exact hm
  | _, _, [], _ :: _, _, _, _, hrs => (hrs _ (.refl _)).elim
  | _, _, _ :: _, [], _, _, _, hrs => (hrs _ (.refl _)).elim
  | _, _, [_], _ :: _ :: _, _, _, _, hrs => (hrs _ (.refl _)).2.elim
  | _, _, _ :: _ :: _, [_], _, _, _, hrs => (hrs _ (.refl _)).2.elim

theorem variantRankT_keeps (ats : List String) (hn : ats.length ≤ n) {t : TermTable} (z : TmIn t s) :
    (variantRankT isK ats z).Keeps fun X r => ∀ M, Q (X.den M z.id) → (h : κ (X.den M z.id) < ats.length) →
      X.den M r.id = .int (rank ats ats[κ (X.den M z.id)]) :=
  .bind (G.mapT_keeps (R := fun a X r => ∀ M, X.den M r.id = .int (rank ats a)) _ _ fun _ _ _ _ => G.int_keeps _)
    fun _ rs hrs => (byVariantT_keeps hK _ (ats.map (rank ats)) rs.val rs.valid 0 (by simpa using hn)
      fun X hX => forall2_map_left_iff.2 (hrs X hX)).mono fun X _ h M hQ hk =>
      h M hQ (Nat.zero_le _) _ (by simp [List.getElem?_eq_getElem hk])

/-- An enumeration's order: the order of the variants' names. -/
theorem enumOrd_keeps (ats : List String) (hn : ats.length ≤ n) {t : TermTable} (x y : TmIn t s) :
    (enumOrd isK ats t x y).Keeps fun X p => ∀ M, Q (X.den M x.id) → Q (X.den M y.id) →
      (hx : κ (X.den M x.id) < ats.length) → (hy : κ (X.den M y.id) < ats.length) →
      OrdDen X M p (compare ats[κ (X.den M x.id)] ats[κ (X.den M y.id)]) := by
  unfold enumOrd
  refine .bind (variantRankT_keeps hK ats hn _) fun h1 rx hrx => .bind (variantRankT_keeps hK ats hn _)
    fun h2 ry hry => (intOrd_keeps _ _).mono fun X hX hp M qx qy hkx hky => ?_
  have lX := (Build.le _).trans hX
  have hp := hp M _ _ (hrx X (by le_chain) M qx hkx) (hry X lX M qy hky)
  have mx := List.getElem_mem hkx
  have my := List.getElem_mem hky
  have e : ErlangTerm.cmp (.int (rank ats ats[κ (X.den M x.id)])) (.int (rank ats ats[κ (X.den M y.id)])) =
      compare ats[κ (X.den M x.id)] ats[κ (X.den M y.id)] := by
    simp only [ErlangTerm.cmp_int, compare, String.compare, compareOfLessAndEq, rank_lt_iff mx my]
    by_cases h : ats[κ (X.den M x.id)] = ats[κ (X.den M y.id)]
    · simp [h]
    · have : rank ats ats[κ (X.den M x.id)] ≠ rank ats ats[κ (X.den M y.id)] := fun e => h (rank_inj mx my e)
      simp only [h, this]
  exact e ▸ hp

end

theorem idOrd_keeps {d : Nat} {t : TermTable} (x y : TmIn t (.dt d)) : (idOrd d t x y).Keeps fun X p =>
    ∀ M (a b : IdV), X.den M x.id = idVal d a → X.den M y.id = idVal d b → OrdDen X M p (Ty.cmp (T := T) .id a b) := by
  unfold idOrd
  refine .bind (G.lit_keeps _) fun h1 t ht => ?_
  refine .bind (G.lit_keeps _) fun h2 f hf => ?_
  refine .bind (G.is_keeps _) fun h3 fx hfx => ?_
  refine .bind (G.is_keeps _) fun h4 fy hfy => ?_
  refine .bind (G.sel_keeps _) fun h5 sx hsx => ?_
  refine .bind (G.sel_keeps _) fun h6 sy hsy => ?_
  refine .bind (intOrd_keeps _ _) fun h7 io hio => ?_
  refine .bind (G.sel_keeps _) fun h8 ix hix => ?_
  refine .bind (G.sel_keeps _) fun h9 iy hiy => ?_
  refine .bind (strOrd_keeps _ _) fun h10 so hso => ?_
  refine .bind (lexT_keeps _ _) fun h11 fr hfr => ?_
  refine .bind (G.sel_keeps _) fun h12 nx hnx => ?_
  refine .bind (G.sel_keeps _) fun h13 ny hny => ?_
  refine .bind (strOrd_keeps _ _) fun h14 nr hnr => ?_
  refine .bind (G.ite_keeps _ _ _) fun h15 a1 ha1 => ?_
  refine .bind (G.ite_keeps _ _ _) fun h16 a2 ha2 => ?_
  refine .bind (G.ite_keeps _ _ _) fun h17 p1 hp1 => ?_
  refine .bind (G.ite_keeps _ _ _) fun h18 b1 hb1 => ?_
  refine .bind (G.ite_keeps _ _ _) fun h19 b2 hb2 => ?_
  refine .bind (G.ite_keeps _ _ _) fun h20 p2 hp2 X hX M a b ha hb => ?_
  have hsx := hsx X (by le_chain) M
  have hsy := hsy X (by le_chain) M
  have hix := hix X (by le_chain) M
  have hiy := hiy X (by le_chain) M
  have hnx := hnx X (by le_chain) M
  have hny := hny X (by le_chain) M
  simp only [TmIn.lift_id, ha, hb] at hsx hsy hix hiy hnx hny
  unfold OrdDen
  simp only [Build.pure, TmIn.lift_id, hp1 X (by le_chain) M, hp2 X hX M, ha1 X (by le_chain) M, ha2 X (by le_chain) M,
    hb1 X (by le_chain) M, hb2 X (by le_chain) M, hfx X (by le_chain) M, hfy X (by le_chain) M,
    ht X (by le_chain) M, hf X (by le_chain) M, ha, hb]
  cases a with
  | fresh s i =>
    cases b with
    | fresh s' i' =>
      have e := hfr X (by le_chain) M _ _
        (hio X (by le_chain) M s s' (hsx.trans (by simp [idVal])) (hsy.trans (by simp [idVal])))
        (hso X (by le_chain) M i i' (hix.trans (by simp [idVal])) (hiy.trans (by simp [idVal])))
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
      have e := hnr X (by le_chain) M n n' (hnx.trans (by simp [idVal])) (hny.trans (by simp [idVal]))
      simp only [idVal, Val.is, beq_self_eq_true, Val.toBool, e.1, e.2]
      simp [Ty.cmp, Ty.erl, erl_compare, ErlangTerm.cmp_bin]

theorem enum_rel (L : Layout T) (d : Nat) : (k0 : Nat) → (vs : List (Alt Ty)) →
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
/-- An order's tests of any two terms are, for values related to them, those of the values' order. -/
def OrdOk (L : Layout T) (t : Ty) (o : OrdT (L.sort t)) : Prop :=
  ∀ (u : TermTable) (x y : TmIn u (L.sort t)), (o u x y).Keeps fun X p =>
    ∀ M (ht : t.isStructureFree T = true) (a b : t.den0 T),
      RelV (T := T) L t (Ty.up t ht a) (X.den M x.id) → RelV (T := T) L t (Ty.up t ht b) (X.den M y.id) →
      OrdDen X M p (Ty.cmp t a b)

theorem ordFieldsBy_keeps (L : Layout T) (d : Nat) : (ts : List Ty) → (o : (t : Ty) → t ∈ ts → Option (OrdT (L.sort t))) →
    (∀ t (ht : t ∈ ts) f, o t ht = some f → OrdOk T L t f) →
    (j : Nat) → (f : OrdT (.dt d)) → ordFieldsBy L d ts o j = some f → {u : TermTable} → (x y : TmIn u (.dt d)) →
    (f u x y).Keeps fun X p => ∀ M (hts : (Ty.tuple ts).isStructureFree T = true)
      (a b : (Ty.tuple ts).den0 T) (xv yv : List Val), RelVs (T := T) L ts (Ty.up _ hts a) xv →
      RelVs (T := T) L ts (Ty.up _ hts b) yv →
      (∀ i (hi : i < xv.length), M.sel d 0 (j + i) (X.den M x.id) = xv[i]) →
      (∀ i (hi : i < yv.length), M.sel d 0 (j + i) (X.den M y.id) = yv[i]) →
      OrdDen X M p (ErlangTerm.cmps (Dens.mapMem ts a fun t _ z => Ty.erl t z)
        (Dens.mapMem ts b fun t _ z => Ty.erl t z))
  | [], _, _, _, p, h, _, _, _ => by
    simp only [ordFieldsBy, Option.some.injEq] at h; subst h
    exact .bind (G.lit_keeps _) fun h1 a ha => .bind (G.lit_keeps _) fun h2 b hb X hX M _ _ _ _ _ _ _ _ _ =>
      ⟨ha X (by le_chain) M, hb X hX M⟩
  | t :: ts, o, ih, j, p, h, _, x, y => by
    simp only [ordFieldsBy] at h
    obtain ⟨p1, hp1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p2, hp2, h⟩ := Option.bind_eq_some_iff.1 h
    have h := Option.some.inj h
    subst h
    refine .bind (G.sel_keeps _) fun g1 sx hsx => ?_
    refine .bind (G.sel_keeps _) fun g2 sy hsy => ?_
    refine .bind (ih t List.mem_cons_self p1 hp1 _ _ _) fun g3 q1 hq1 => ?_
    refine .bind (ordFieldsBy_keeps L d ts _ (fun u hu => ih u (List.mem_cons_of_mem _ hu)) (j + 1) p2 hp2 _ _)
      fun g4 q2 hq2 => ?_
    refine (lexT_keeps _ _).mono fun X hX hp M hts a b xv yv ha hb hxs hys => ?_
    have lX := (Build.le _).trans hX
    have ht : t.isStructureFree T = true := by
      simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Bool.and_eq_true] at hts; exact hts.1
    have hts' : (Ty.tuple ts).isStructureFree T = true := by
      simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Bool.and_eq_true] at hts ⊢; exact hts.2
    obtain ⟨a1, as⟩ := a
    obtain ⟨b1, bs⟩ := b
    erw [Ty.up_tuple t ts hts ht hts'] at ha hb
    obtain ⟨v, vs, rfl, hav, has⟩ := ha
    obtain ⟨w, ws, rfl, hbw, hbs⟩ := hb
    have r1 := hq1 X (g4.trans lX) M ht a1 b1
      (by rw [TmIn.lift_id, hsx X (g2.trans (g3.trans (g4.trans lX))) M, ← Nat.add_zero j, hxs 0 (by simp)]; exact hav)
      (by rw [hsy X (g3.trans (g4.trans lX)) M, TmIn.lift_id, ← Nat.add_zero j, hys 0 (by simp)]; exact hbw)
    have r2 := hq2 X lX M hts' as bs vs ws has hbs
      (fun i hi => by have := hxs (i + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
      (fun i hi => by have := hys (i + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
    rw [Dens.mapMem_cons, Dens.mapMem_cons]
    exact hp M _ _ r1 r2

theorem ctor_sel {M : SolverModel} {d k : Nat} {v : Val} {xv : List Val} (h : v = .ctor d k xv) :
    ∀ i (hi : i < xv.length), M.sel d k (0 + i) v = xv[i] := fun i hi => by
  rw [h, Nat.zero_add, SolverModel.sel_self _ hi]

/-- The index of a constructor value's variant. -/
def ctorIdx : Val → Nat
  | .ctor _ k _ => k
  | _ => 0

/-- An enumeration's order on constructor values without fields: the order of their variants' names. -/
theorem enumAdt_keeps (d : Nat) (ats : List String) {t : TermTable} (x y : TmIn t (.dt d)) :
    (enumOrd (G.is d) ats t x y).Keeps fun X p => ∀ M kx ky,
      X.den M x.id = .ctor d kx [] → X.den M y.id = .ctor d ky [] → (hkx : kx < ats.length) →
      (hky : ky < ats.length) → OrdDen X M p (compare ats[kx] ats[ky]) :=
  (enumOrd_keeps (Q := fun v => ∃ j, v = .ctor d j []) (κ := ctorIdx) (fun z k _ => (G.is_keeps z).mono
    fun X _ hc M ⟨j, hj⟩ => by
      rw [hc M, hj]; simp only [Val.is, ctorIdx, beq_self_eq_true, Bool.true_and]; rw [Bool.beq_comm])
    ats (Nat.le_refl _) x y).mono fun X _ hp M kx ky ex ey hkx hky => by
      have := hp M ⟨_, ex⟩ ⟨_, ey⟩ (by simp only [ex, ctorIdx]; exact hkx) (by simp only [ey, ctorIdx]; exact hky)
      simpa only [ex, ey, ctorIdx] using this

theorem ordAltsBy_keeps (L : Layout T) (d : Nat) (vs : List (Alt Ty))
    (o : (v : Alt Ty) → v ∈ vs → (t : Ty) → t ∈ v.tys → Option (OrdT (L.sort t)))
    (ih : ∀ v (hv : v ∈ vs) t (ht : t ∈ v.tys) f, o v hv t ht = some f → OrdOk T L t f)
    (f : OrdT (.dt d)) (hf : ordAltsBy L d vs o = some f) {u : TermTable}
    (x y : TmIn u (.dt d)) : (f u x y).Keeps fun X p => ∀ M (h : Ty.isStructureFreess T vs = true)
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
    exact (enumAdt_keeps d _ x y).mono fun _ _ _ _ _ a => nomatch a
  | [v], o, ih, hf =>
    simp only [ordAltsBy] at hf
    refine (ordFieldsBy_keeps L d v.tys _ (ih v List.mem_cons_self) 0 f hf x y).mono
      fun X _ hp M h a b ha hb => ?_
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
      have hfo := hp M hv a b xv yv ha hb (ctor_sel hxv) (ctor_sel hyv)
      show OrdDen X M _ (compare (ErlangTerm.variant (atomName v.name) (Dens.mapMem v.tys a fun t _ z => Ty.erl t z))
        (ErlangTerm.variant (atomName v.name) (Dens.mapMem v.tys b fun t _ z => Ty.erl t z)))
      rw [variant_cmp_same _ _ _ ((Dens.length_mapMem _ _ _).trans (Dens.length_mapMem _ _ _).symm)]
      exact hfo
  | v1 :: v2 :: vs, o, ih, hf =>
    simp only [ordAltsBy] at hf
    split at hf
    · rename_i he
      have hf := Option.some.inj hf
      subst hf
      refine (enumAdt_keeps d _ x y).mono fun X _ hp M h a b ha hb => ?_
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
      have := hp M _ _ ex ey (by rw [hlen]; exact (Alts.view a).1.2) (by rw [hlen]; exact (Alts.view b).1.2)
      simp only [List.getElem_map] at this
      show OrdDen X M _ (ErlangTerm.cmp (.atom _) (.atom _))
      rw [ErlangTerm.cmp_atom]; exact this
    · cases hf

theorem boolIs_keeps {t : TermTable} (x : TmIn t .bool) (k : Nat) (hk : k < 2) : (boolIs k x).Keeps fun X c =>
    ∀ M, (∃ u, X.den M x.id = .bool u) → X.den M c.id = .bool (k == cond (X.den M x.id).toBool 0 1) := by
  match k, hk with
  | 0, _ => exact fun X _ M ⟨u, hu⟩ => by show X.den M x.id = _; rw [hu]; cases u <;> rfl
  | 1, _ => exact (G.not_keeps x).mono fun X _ hc M ⟨u, hu⟩ => by rw [hc M, hu]; cases u <;> rfl

theorem ordOf_keeps (L : Layout T) : (t : Ty) → (f : OrdT (L.sort t)) → ordOf? L T t = some f → OrdOk T L t f
  | .int, f, h => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    exact fun _ x y => (intOrd_keeps x y).mono fun X _ hp M _ a b ha hb => by
      simp only [Ty.cmp, Ty.erl]
      exact hp M a b ((RelWith_int (D := Dsl.val T) L).1 ha) ((RelWith_int (D := Dsl.val T) L).1 hb)
  | .span, f, h => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    exact fun _ x y => (intOrd_keeps x y).mono fun X _ hp M _ a b ha hb => by
      simp only [Ty.cmp, Ty.erl]
      exact hp M a b ((RelWith_span (D := Dsl.val T) L).1 ha) ((RelWith_span (D := Dsl.val T) L).1 hb)
  | .point _, f, h => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    exact fun _ x y => (intOrd_keeps x y).mono fun X _ hp M _ a b ha hb => by
      simp only [Ty.cmp, Ty.erl]
      exact hp M a b ((RelWith_point (D := Dsl.val T) L).1 ha) ((RelWith_point (D := Dsl.val T) L).1 hb)
  | .str, f, h => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    exact fun _ x y => (strOrd_keeps x y).mono fun X _ hp M _ a b ha hb => by
      simp only [Ty.cmp, Ty.erl]
      exact hp M _ _ ((RelWith_str (D := Dsl.val T) L).1 ha) ((RelWith_str (D := Dsl.val T) L).1 hb)
  | .id, f, h => by
    simp only [ordOf?] at h
    obtain ⟨_, hfind, rfl⟩ := Option.map_eq_some_iff.1 h
    exact fun _ x y => (idOrd_keeps x y).mono fun X _ hp M _ a b ha hb => by
      obtain ⟨d, n, hf, ha⟩ := (RelWith_id L).1 ha
      obtain ⟨d', n', hf', hb⟩ := (RelWith_id L).1 hb
      rw [hf] at hf'; cases hf'
      rw [← LayoutTypes.dtOf_eq hf] at ha hb
      exact hp M a b ha hb
  | .tuple ts, f, h => by
    rw [ordOf?] at h
    obtain ⟨⟨d0, n0⟩, hfind, h⟩ := Option.bind_eq_some_iff.1 h
    exact fun _ x y => (ordFieldsBy_keeps L _ ts _ (fun u _ g hg => ordOf_keeps L u g hg) 0 f h x y).mono
      fun X _ hp M ht a b ha hb => by
        obtain ⟨d, n, xv, hf, hxv, ha⟩ := (RelWith_tuple L).1 ha
        obtain ⟨d', n', yv, hf', hyv, hb⟩ := (RelWith_tuple L).1 hb
        rw [hf] at hf'; cases hf'
        rw [← LayoutTypes.dtOf_eq hf] at hxv hyv
        have hfo := hp M ht a b xv yv ha hb (ctor_sel hxv) (ctor_sel hyv)
        simp only [Ty.cmp]; rw [Ty.erl, Ty.erl]
        show OrdDen X M _ (ErlangTerm.cmp _ _)
        have hl := (Dens.length_mapMem (D := Dsl.base) ts a fun t _ z => Ty.erl t z).trans
          (Dens.length_mapMem (D := Dsl.base) ts b fun t _ z => Ty.erl t z).symm
        rw [ErlangTerm.cmp_tuple, ite_eq_left_of_eq_true _ _ (eq_true hl)]
        exact hfo
  | .bool, f, h => by
    simp only [ordOf?, Option.some.injEq] at h; subst h
    refine fun _ x y => (enumOrd_keeps (Q := fun v => ∃ u, v = .bool u) (κ := fun v => cond v.toBool 0 1) boolIs_keeps
      ["true", "false"] (Nat.le_refl _) x y).mono fun X _ hp M _ a b ha hb => ?_
    have hsx : X.den M x.id = .bool a := (RelWith_bool (D := Dsl.val T) L).1 ha
    have hsy : X.den M y.id = .bool b := (RelWith_bool (D := Dsl.val T) L).1 hb
    have := hp M ⟨a, hsx⟩ ⟨b, hsy⟩ (by simp only [hsx, Val.toBool]; cases a <;> decide)
      (by simp only [hsy, Val.toBool]; cases b <;> decide)
    simp only [hsx, hsy, Val.toBool] at this
    simp only [Ty.cmp]
    cases a <;> cases b <;> (simp only [Ty.erl]; rw [erl_compare, ErlangTerm.cmp_atom]; exact this)
  | .adt i args, f, h => by
    rw [ordOf?] at h
    obtain ⟨⟨d0, n0⟩, hfind, h⟩ := Option.bind_eq_some_iff.1 h
    exact fun _ x y => (ordAltsBy_keeps L _ _ _ (fun _ _ u _ g hg => ordOf_keeps L u g hg) f h x y).mono
      fun X _ hp M ht a b ha hb => by
        obtain ⟨d, n, hf, ha⟩ := (RelWith_adt L).1 ha
        obtain ⟨d', n', hf', hb⟩ := (RelWith_adt L).1 hb
        rw [hf] at hf'; cases hf'
        rw [← LayoutTypes.dtOf_eq hf] at ha hb
        rw [Ty.up_adt _ _ ht a, Adt.toAlts_ofAlts] at ha
        rw [Ty.up_adt _ _ ht b, Adt.toAlts_ofAlts] at hb
        have hfo := hp M _ _ _ ha hb
        simp only [Ty.cmp]; rw [Ty.erl, Ty.erl]
        exact hfo
  | .list _, _, h | .bag _, _, h | .table .., _, h | .fn .., _, h | .param _, _, h | .dsl .., _, h => by
    simp [ordOf?] at h
termination_by t => t.size T

end

end Tazuna.Smt
