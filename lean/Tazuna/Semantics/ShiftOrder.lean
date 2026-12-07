import Tazuna.Semantics.Rename

namespace Tazuna.Ir

namespace ErlangTerm

theorem cmp_list_nil_cons (y : ErlangTerm) (ys : List ErlangTerm) : cmp (.list []) (.list (y :: ys)) = .lt := by
  simp [cmp, ser, serl, List.compareLex_cons_cons, Tok.cmp]; rfl

theorem cmp_list_cons_nil (x : ErlangTerm) (xs : List ErlangTerm) : cmp (.list (x :: xs)) (.list []) = .gt := by
  simp [cmp, ser, serl, List.compareLex_cons_cons, Tok.cmp]; rfl

theorem cmp_list_cons (x y : ErlangTerm) (xs ys : List ErlangTerm) :
    cmp (.list (x :: xs)) (.list (y :: ys)) = (cmp x y).then (cmp (.list xs) (.list ys)) := by
  have e : ∀ a : Int, Tok.cmp (.num a) (.num a) = .eq := fun a => by
    unfold Tok.cmp; exact Std.ReflCmp.compare_self (cmp := (compare : Int → Int → Ordering))
  simp only [cmp, ser, serl, List.compareLex_cons_cons, e, Ordering.then]
  exact ser_then x y _ _

theorem cmp_map (ks vs ks' vs' : List ErlangTerm) (h : ks.length = vs.length) (h' : ks'.length = vs'.length) :
    cmp (.map ks vs) (.map ks' vs') =
      if ks.length = ks'.length then (cmps ks ks').then (cmps vs vs') else compare ks.length ks'.length := by
  simp only [cmp, ser, List.compareLex_cons_cons, Tok.cmp]
  split
  · rename_i hl
    have hv : vs.length = vs'.length := h.symm.trans (hl.trans h')
    have cs : ∀ a : Int, compare a a = .eq := fun _ => Std.ReflCmp.compare_self (cmp := (compare : Int → Int → Ordering))
    rw [hl, sers_then ks ks' hl, hv]
    simp only [List.compareLex_cons_cons, Tok.cmp, cs, Ordering.then]
    have := sers_then vs vs' hv [] []
    simp only [List.append_nil, List.compareLex_nil_nil] at this
    rw [this]
    cases cmps ks ks' <;> cases cmps vs vs' <;> rfl
  · rename_i hl
    have hc : compare (ks.length : Int) ks'.length = compare ks.length ks'.length := by
      simp only [compare, compareOfLessAndEq]
      split <;> split <;> (try split) <;> (try split) <;> first | rfl | omega
    have h' : compare (ks.length : Int) ks'.length ≠ .eq := by
      intro e; exact hl (by have := Std.LawfulEqCmp.eq_of_compare e; omega)
    simp only [Ordering.then]
    rw [← hc]
    cases compare (ks.length : Int) ks'.length <;> simp_all

def SameHead (e e' : ErlangTerm) : Prop :=
  (∃ a, e = .atom a ∧ e' = .atom a) ∨ ∃ a xs xs', e = .tuple (.atom a :: xs) ∧ e' = .tuple (.atom a :: xs') ∧
    xs.length = xs'.length

theorem then_of_ne {o : Ordering} (h : o ≠ .eq) (o' : Ordering) : o.then o' = o := by
  cases o <;> first | rfl | exact absurd rfl h

theorem cmp_heads {e1 e1' e2 e2' : ErlangTerm} (h1 : SameHead e1 e1') (h2 : SameHead e2 e2') (ht : e1.tag ≠ e2.tag) :
    cmp e1 e2 = cmp e1' e2' := by
  rcases h1 with ⟨a, rfl, rfl⟩ | ⟨a, xs, xs', rfl, rfl, hx⟩ <;>
    rcases h2 with ⟨b, rfl, rfl⟩ | ⟨b, ys, ys', rfl, rfl, hy⟩
  · rfl
  · simp [cmp, ser, List.compareLex_cons_cons, Tok.cmp]
  · simp [cmp, ser, List.compareLex_cons_cons, Tok.cmp]
  · have hab : a ≠ b := fun e => ht (by simp [tag, e])
    have hne : cmp (.atom a) (.atom b) ≠ .eq := by
      rw [cmp_atom]; exact fun e => hab (Std.LawfulEqCmp.eq_of_compare e)
    rw [cmp_tuple, cmp_tuple]
    simp only [List.length_cons, hx, hy]
    split
    · simp only [cmps, then_of_ne hne]
    · rfl

theorem cmp_list_congr {E : ErlangTerm → ErlangTerm → Prop} (hE : ∀ a a' b b', E a a' → E b b' → cmp a b = cmp a' b') :
    {xs xs' ys ys' : List ErlangTerm} → Forall2 E xs xs' → Forall2 E ys ys' →
      cmp (.list xs) (.list ys) = cmp (.list xs') (.list ys')
  | [], [], [], [], _, _ => rfl
  | [], [], _ :: _, _ :: _, _, _ => by rw [cmp_list_nil_cons, cmp_list_nil_cons]
  | _ :: _, _ :: _, [], [], _, _ => by rw [cmp_list_cons_nil, cmp_list_cons_nil]
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨hx, hxs⟩, ⟨hy, hys⟩ => by
    rw [cmp_list_cons, cmp_list_cons, hE _ _ _ _ hx hy, cmp_list_congr hE hxs hys]
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ | _, _, [], _ :: _, _, h | _, _, _ :: _, [], _, h => h.elim

theorem cmps_congr {E : ErlangTerm → ErlangTerm → Prop} (hE : ∀ a a' b b', E a a' → E b b' → cmp a b = cmp a' b') :
    {xs xs' ys ys' : List ErlangTerm} → Forall2 E xs xs' → Forall2 E ys ys' → cmps xs ys = cmps xs' ys'
  | [], [], _, _, _, _ => by cases ‹List ErlangTerm› <;> cases ‹List ErlangTerm› <;> rfl
  | _ :: _, _ :: _, [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨hx, hxs⟩, ⟨hy, hys⟩ => by
    simp only [cmps, hE _ _ _ _ hx hy, cmps_congr hE hxs hys]
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ | _ :: _, _ :: _, [], _ :: _, _, h
  | _ :: _, _ :: _, _ :: _, [], _, h => h.elim

theorem sort_forall2 {α : Type} [Ord α] {E : α → α → Prop}
    (hE : ∀ a a' b b', E a a' → E b b' → compare a b = compare a' b') {xs xs' : List α} (h : Forall2 E xs xs') :
    Forall2 E (sort xs) (sort xs') :=
  forall2_mergeSort h fun a b a' b' ha hb => by rw [hE a a' b b' ha hb]

end ErlangTerm

section
variable {R : ValRen}
attribute [local instance] lexOrd

def ErlRel (R : ValRen) (t : Ty) (e e' : ErlangTerm) : Prop := ∃ a a', Ty.rel0 R t a a' ∧ e = t.erl a ∧ e' = t.erl a'

theorem erls_length : (ts : List Ty) → (x : (Ty.semsWith Dsl.base ts).1) → (Ty.erls ts x).length = ts.length
  | [], () => rfl
  | _ :: ts, (_, xs) => by simp only [Ty.erls, List.length_cons, erls_length ts xs]

theorem erlFields_length : (fs : List (Field Ty)) → (x : (Ty.semFieldsWith Dsl.base fs).1) →
    (Ty.erlFields fs x).length = fs.length
  | [], () => rfl
  | ⟨_, _⟩ :: fs, (_, xs) => by simp only [Ty.erlFields, List.length_cons, erlFields_length fs xs]

theorem Ty.erlAlts_sameHead : (vs : List (Alt Ty)) →
    {x x' : (Ty.semAltsWith Dsl.base vs).1} → Ty.relAltsWith Dsl.base (Dsl.rel0 R) R vs x x' →
    ErlangTerm.SameHead (Ty.erlAlts vs x) (Ty.erlAlts vs x')
  | [], x, _, _ => nomatch x
  | ⟨_, []⟩ :: _, .inl (), .inl (), _ => .inl ⟨_, rfl, rfl⟩
  | ⟨_, f :: fs⟩ :: _, .inl x, .inl x', _ =>
    .inr ⟨_, _, _, rfl, rfl, by rw [erlFields_length, erlFields_length]⟩
  | _ :: vs, .inr _, .inr _, h => by simp only [Ty.erlAlts]; exact Ty.erlAlts_sameHead vs h
  | _ :: _, .inl _, .inr _, h | _ :: _, .inr _, .inl _, h => h.elim

theorem cmp_int_add (a b d : Int) : ErlangTerm.cmp (.int (a + d)) (.int (b + d)) = ErlangTerm.cmp (.int a) (.int b) := by
  rw [ErlangTerm.cmp_int, ErlangTerm.cmp_int]
  simp only [compare, compareOfLessAndEq]
  split <;> split <;> (try split) <;> (try split) <;> first | rfl | omega

def _root_.Tazuna.Ir.PartialBijection.Mono (R : PartialBijection) : Prop := ∀ {a b a' b'}, R.rel a b → R.rel a' b' → compare a a' = compare b b'

theorem _root_.Tazuna.Ir.PartialBijection.mono_of_eq {R : PartialBijection} (hR : ∀ {a b}, R.rel a b → a = b) : R.Mono := by
  intro a b a' b' h h'
  obtain rfl := hR h
  obtain rfl := hR h'
  rfl

theorem cmp_nat_mono (hR : R.Mono) {a b a' b' : Nat} (h : R.rel a b) (h' : R.rel a' b') :
    ErlangTerm.cmp (.int a) (.int a') = ErlangTerm.cmp (.int b) (.int b') := by
  rw [ErlangTerm.cmp_int, ErlangTerm.cmp_int, ErlangTerm.compare_int_nat, ErlangTerm.compare_int_nat, hR h h']

mutual
theorem Ty.cmp_shift (hR : R.Mono) : (t : Ty) → t.ordered = true → {x x' y y' : t.den0} → Ty.rel0 R t x x' →
    Ty.rel0 R t y y' → ErlangTerm.cmp (t.erl x) (t.erl y) = ErlangTerm.cmp (t.erl x') (t.erl y')
  | .int, _, _, _, _, _, hx, hy | .str, _, _, _, _, _, hx, hy | .span, _, _, _, _, _, hx, hy
  | .bool, _, _, _, _, _, hx, hy => by
    have hx : _ = _ := hx; have hy : _ = _ := hy; subst hx hy; rfl
  | .point .day, _, _, _, _, _, hx, hy => by
    have hx : _ = _ := hx; have hy : _ = _ := hy; subst hx hy; rfl
  | .point .ms, _, x, x', y, y', hx, hy => by
    show ErlangTerm.cmp (.int x) (.int y) = ErlangTerm.cmp (.int x') (.int y')
    rw [ValRen.point_ms_eq hx, ValRen.point_ms_eq hy]
    exact (cmp_int_add x y R.shift).symm
  | .id, _, _, _, _, _, hx, hy => by
    rcases hx with ⟨s, rfl, rfl⟩ | ⟨c, c', i, hc, rfl, rfl⟩ <;>
      rcases hy with ⟨s', rfl, rfl⟩ | ⟨e, e', j, he, rfl, rfl⟩
    · rfl
    · show ErlangTerm.cmp (.bin _) (.tuple _) = ErlangTerm.cmp (.bin _) (.tuple _)
      rw [ErlangTerm.cmp_bin_tuple, ErlangTerm.cmp_bin_tuple]
    · show ErlangTerm.cmp (.tuple _) (.bin _) = ErlangTerm.cmp (.tuple _) (.bin _)
      rw [ErlangTerm.cmp_tuple_bin, ErlangTerm.cmp_tuple_bin]
    · show ErlangTerm.cmp (.tuple [.int c, .bin i.1]) (.tuple [.int e, .bin j.1]) =
        ErlangTerm.cmp (.tuple [.int c', .bin i.1]) (.tuple [.int e', .bin j.1])
      rw [ErlangTerm.cmp_pair, ErlangTerm.cmp_pair, cmp_nat_mono hR hc he]
  | .param _, _, _, _, _, _, _, _ => rfl
  | .dsl k _, h, x, x', y, y', hx, hy => by
    cases k <;> simp [Ty.ordered] at h
    exact cmp_nat_mono hR hx hy
  | .fn .., h, _, _, _, _, _, _ => by simp [Ty.ordered] at h
  | .list t, h, xs, xs', ys, ys', hx, hy => by
    have hE : ∀ a a' b b', ErlRel R t a a' → ErlRel R t b b' → ErlangTerm.cmp a b = ErlangTerm.cmp a' b' := by
      rintro _ _ _ _ ⟨a, a', ha, rfl, rfl⟩ ⟨b, b', hb, rfl, rfl⟩
      exact Ty.cmp_shift hR t h ha hb
    have rel : ∀ {l l'}, Forall2 (Ty.rel0 R t) l l' → Forall2 (ErlRel R t) (l.map (t.erl)) (l'.map (t.erl)) :=
      fun hl => forall2_map2 (fun a a' ha => ⟨a, a', ha, rfl, rfl⟩) hl
    exact ErlangTerm.cmp_list_congr hE (rel hx) (rel hy)
  | .bag t, h, xs, xs', ys, ys', hx, hy => by
    have hE : ∀ a a' b b', ErlRel R t a a' → ErlRel R t b b' → ErlangTerm.cmp a b = ErlangTerm.cmp a' b' := by
      rintro _ _ _ _ ⟨a, a', ha, rfl, rfl⟩ ⟨b, b', hb, rfl, rfl⟩
      exact Ty.cmp_shift hR t h ha hb
    have rel : ∀ {l l'}, Multi (Ty.rel0 R t) l l' →
        Forall2 (ErlRel R t) (ErlangTerm.sort (l.map (t.erl))) (ErlangTerm.sort (l'.map (t.erl))) := by
      rintro l l' ⟨zs, hz, hp⟩
      rw [← (ErlangTerm.sort_eq_iff _ _).2 (hp.map (t.erl))]
      exact ErlangTerm.sort_forall2 hE (forall2_map2 (fun a a' ha => ⟨a, a', ha, rfl, rfl⟩) hz)
    exact ErlangTerm.cmp_list_congr hE (rel hx) (rel hy)
  | .table k v, h, x, x', y, y', hx, hy => by
    simp only [Ty.ordered, Bool.and_eq_true] at h
    let P (e e' : ErlangTerm × ErlangTerm) : Prop := ErlRel R k e.1 e'.1 ∧ ErlRel R v e.2 e'.2
    have hEk : ∀ a a' b b', ErlRel R k a a' → ErlRel R k b b' → ErlangTerm.cmp a b = ErlangTerm.cmp a' b' := by
      rintro _ _ _ _ ⟨a, a', ha, rfl, rfl⟩ ⟨b, b', hb, rfl, rfl⟩
      exact Ty.cmp_shift hR k h.1 ha hb
    have hEv : ∀ a a' b b', ErlRel R v a a' → ErlRel R v b b' → ErlangTerm.cmp a b = ErlangTerm.cmp a' b' := by
      rintro _ _ _ _ ⟨a, a', ha, rfl, rfl⟩ ⟨b, b', hb, rfl, rfl⟩
      exact Ty.cmp_shift hR v h.2 ha hb
    have hP : ∀ p p' q q', P p p' → P q q' → compare p q = compare p' q' := by
      intro p p' q q' hp hq
      show (ErlangTerm.cmp p.1 q.1).then (ErlangTerm.cmp p.2 q.2) = (ErlangTerm.cmp p'.1 q'.1).then (ErlangTerm.cmp p'.2 q'.2)
      rw [hEk _ _ _ _ hp.1 hq.1, hEv _ _ _ _ hp.2 hq.2]
    let pairs (z : (Ty.table k v).den0) : List (ErlangTerm × ErlangTerm) := z.1.map fun e => (k.erl e.1, v.erl e.2)
    have rel : ∀ {z z' : (Ty.table k v).den0}, Ty.rel0 R (.table k v) z z' →
        Forall2 P (ErlangTerm.sort (pairs z)) (ErlangTerm.sort (pairs z')) := by
      rintro z z' ⟨zs, hz, hp⟩
      show Forall2 P (ErlangTerm.sort (z.1.map _)) (ErlangTerm.sort (z'.1.map _))
      rw [← (ErlangTerm.sort_eq_iff _ _).2 (hp.map (fun e => (k.erl e.1, v.erl e.2)))]
      exact ErlangTerm.sort_forall2 hP (forall2_map2 (fun a a' ha => ⟨⟨a.1, a'.1, ha.1, rfl, rfl⟩, ⟨a.2, a'.2, ha.2, rfl, rfl⟩⟩) hz)
    have hrx := rel hx
    have hry := rel hy
    show ErlangTerm.cmp (.map ((ErlangTerm.sort (pairs x)).map (·.1)) ((ErlangTerm.sort (pairs x)).map (·.2)))
        (.map ((ErlangTerm.sort (pairs y)).map (·.1)) ((ErlangTerm.sort (pairs y)).map (·.2))) =
      ErlangTerm.cmp (.map ((ErlangTerm.sort (pairs x')).map (·.1)) ((ErlangTerm.sort (pairs x')).map (·.2)))
        (.map ((ErlangTerm.sort (pairs y')).map (·.1)) ((ErlangTerm.sort (pairs y')).map (·.2)))
    rw [ErlangTerm.cmp_map _ _ _ _ (by simp) (by simp), ErlangTerm.cmp_map _ _ _ _ (by simp) (by simp)]
    simp only [List.length_map, forall2_length hrx, forall2_length hry]
    split
    · rw [ErlangTerm.cmps_congr hEk (forall2_map2 (fun _ _ h => h.1) hrx) (forall2_map2 (fun _ _ h => h.1) hry),
        ErlangTerm.cmps_congr hEv (forall2_map2 (fun _ _ h => h.2) hrx) (forall2_map2 (fun _ _ h => h.2) hry)]
    · rfl
  | .tuple ts, h, x, x', y, y', hx, hy => by
    show ErlangTerm.cmp (.tuple (Ty.erls ts x)) (.tuple (Ty.erls ts y)) =
      ErlangTerm.cmp (.tuple (Ty.erls ts x')) (.tuple (Ty.erls ts y'))
    rw [ErlangTerm.cmp_tuple, ErlangTerm.cmp_tuple,
      ite_eq_left_of_eq_true _ _ (eq_true ((erls_length ts x).trans (erls_length ts y).symm)),
      ite_eq_left_of_eq_true _ _ (eq_true ((erls_length ts x').trans (erls_length ts y').symm))]
    exact Ty.cmps_shift hR ts h hx hy
  | .adt _ _ vs, h, x, x', y, y', hx, hy => by
    simp only [Ty.ordered, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Ty.cmpAlts_shift hR vs h.2 h.1 hx hy
theorem Ty.cmps_shift (hR : R.Mono) : (ts : List Ty) → Ty.ordereds ts = true → {x x' y y' : (Ty.semsWith Dsl.base ts).1} →
    Ty.relsWith Dsl.base (Dsl.rel0 R) R ts x x' → Ty.relsWith Dsl.base (Dsl.rel0 R) R ts y y' →
    ErlangTerm.cmps (Ty.erls ts x) (Ty.erls ts y) = ErlangTerm.cmps (Ty.erls ts x') (Ty.erls ts y')
  | [], _, _, _, _, _, _, _ => rfl
  | t :: ts, h, (_, _), (_, _), (_, _), (_, _), ⟨hx, hxs⟩, ⟨hy, hys⟩ => by
    simp only [Ty.ordereds, Bool.and_eq_true] at h
    simp only [Ty.erls, ErlangTerm.cmps, Ty.cmp_shift hR t h.1 hx hy, Ty.cmps_shift hR ts h.2 hxs hys]
theorem Ty.cmpAlts_shift (hR : R.Mono) : (vs : List (Alt Ty)) → Ty.orderedss vs = true →
    (vs.map (atomName ·.name)).Nodup →
    {x x' y y' : (Ty.semAltsWith Dsl.base vs).1} → Ty.relAltsWith Dsl.base (Dsl.rel0 R) R vs x x' →
    Ty.relAltsWith Dsl.base (Dsl.rel0 R) R vs y y' →
    ErlangTerm.cmp (Ty.erlAlts vs x) (Ty.erlAlts vs y) = ErlangTerm.cmp (Ty.erlAlts vs x') (Ty.erlAlts vs y')
  | [], _, _, x, _, _, _, _, _ => nomatch x
  | ⟨_, []⟩ :: _, _, _, .inl (), .inl (), .inl (), .inl (), _, _ => rfl
  | ⟨n, f :: fs⟩ :: _, h, _, .inl x, .inl x', .inl y, .inl y', hx, hy => by
    simp only [Ty.orderedss, Bool.and_eq_true] at h
    show ErlangTerm.cmp (.tuple (.atom _ :: Ty.erlFields (f :: fs) x)) (.tuple (.atom _ :: Ty.erlFields (f :: fs) y)) =
      ErlangTerm.cmp (.tuple (.atom _ :: Ty.erlFields (f :: fs) x')) (.tuple (.atom _ :: Ty.erlFields (f :: fs) y'))
    have lx : (ErlangTerm.atom (atomName n) :: Ty.erlFields (f :: fs) x).length =
        (ErlangTerm.atom (atomName n) :: Ty.erlFields (f :: fs) y).length := by
      simp only [List.length_cons]; rw [erlFields_length, erlFields_length]
    have lx' : (ErlangTerm.atom (atomName n) :: Ty.erlFields (f :: fs) x').length =
        (ErlangTerm.atom (atomName n) :: Ty.erlFields (f :: fs) y').length := by
      simp only [List.length_cons]; rw [erlFields_length, erlFields_length]
    rw [ErlangTerm.cmp_tuple, ErlangTerm.cmp_tuple, ite_eq_left_of_eq_true _ _ (eq_true lx), ite_eq_left_of_eq_true _ _ (eq_true lx')]
    simp only [ErlangTerm.cmps]
    rw [Ty.cmpFields_shift hR (f :: fs) h.1 hx hy]
  | _ :: vs, h, hd, .inr _, .inr _, .inr _, .inr _, hx, hy => by
    simp only [Ty.orderedss, Bool.and_eq_true] at h
    rw [List.map_cons, List.nodup_cons] at hd
    simp only [Ty.erlAlts]
    exact Ty.cmpAlts_shift hR vs h.2 hd.2 hx hy
  | ⟨n, fs⟩ :: vs, _, hd, .inl x, .inl x', .inr y, .inr y', hx, hy => by
    refine ErlangTerm.cmp_heads (Ty.erlAlts_sameHead (⟨n, fs⟩ :: vs) (x := .inl x) (x' := .inl x') hx)
      (Ty.erlAlts_sameHead (⟨n, fs⟩ :: vs) (x := .inr y) (x' := .inr y') hy) fun e => ?_
    rw [List.map_cons, List.nodup_cons] at hd
    obtain ⟨a, ha, ht⟩ := Ty.erlAlts_tag vs y
    rw [Ty.erlAlts_tag_inl] at e
    cases fs <;>
      (simp only [Ty.erlAlts] at e; rw [ht, Option.some.injEq] at e; exact hd.1 (List.mem_map.2 ⟨a, ha, e.symm⟩))
  | ⟨n, fs⟩ :: vs, _, hd, .inr x, .inr x', .inl y, .inl y', hx, hy => by
    refine ErlangTerm.cmp_heads (Ty.erlAlts_sameHead (⟨n, fs⟩ :: vs) (x := .inr x) (x' := .inr x') hx)
      (Ty.erlAlts_sameHead (⟨n, fs⟩ :: vs) (x := .inl y) (x' := .inl y') hy) fun e => ?_
    rw [List.map_cons, List.nodup_cons] at hd
    obtain ⟨a, ha, ht⟩ := Ty.erlAlts_tag vs x
    rw [Ty.erlAlts_tag_inl] at e
    cases fs <;> (simp only [Ty.erlAlts] at e; rw [ht, Option.some.injEq] at e; exact hd.1 (List.mem_map.2 ⟨a, ha, e⟩))
  | _ :: _, _, _, .inl _, .inr _, _, _, hx, _ | _ :: _, _, _, .inr _, .inl _, _, _, hx, _
  | _ :: _, _, _, _, _, .inl _, .inr _, _, hy | _ :: _, _, _, _, _, .inr _, .inl _, _, hy => by
    first | exact hx.elim | exact hy.elim
theorem Ty.cmpFields_shift (hR : R.Mono) : (ts : List (Field Ty)) → Ty.orderedFields ts = true → {x x' y y' : (Ty.semFieldsWith Dsl.base ts).1} →
    Ty.relFieldsWith Dsl.base (Dsl.rel0 R) R ts x x' → Ty.relFieldsWith Dsl.base (Dsl.rel0 R) R ts y y' →
    ErlangTerm.cmps (Ty.erlFields ts x) (Ty.erlFields ts y) = ErlangTerm.cmps (Ty.erlFields ts x') (Ty.erlFields ts y')
  | [], _, _, _, _, _, _, _ => rfl
  | ⟨_, t⟩ :: ts, h, (_, _), (_, _), (_, _), (_, _), ⟨hx, hxs⟩, ⟨hy, hys⟩ => by
    simp only [Ty.orderedFields, Bool.and_eq_true] at h
    simp only [Ty.erlFields, ErlangTerm.cmps, Ty.cmp_shift hR t h.1 hx hy, Ty.cmpFields_shift hR ts h.2 hxs hys]
end

end

end Tazuna.Ir
