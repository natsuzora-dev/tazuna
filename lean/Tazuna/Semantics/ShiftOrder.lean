import Tazuna.Semantics.Rename

namespace Tazuna.Ir

variable {T T' : Signatures}

namespace ErlangTerm

theorem cmp_list_nil_cons (y : ErlangTerm) (ys : List ErlangTerm) : cmp (.list []) (.list (y :: ys)) = .lt := by
  simp only [cmp, cmpl]

theorem cmp_list_cons_nil (x : ErlangTerm) (xs : List ErlangTerm) : cmp (.list (x :: xs)) (.list []) = .gt := by
  simp only [cmp, cmpl]

theorem cmp_list_cons (x y : ErlangTerm) (xs ys : List ErlangTerm) :
    cmp (.list (x :: xs)) (.list (y :: ys)) = (cmp x y).then (cmp (.list xs) (.list ys)) := by
  simp only [cmp, cmpl]

theorem cmp_map (ks vs ks' vs' : List ErlangTerm) (h : ks.length = vs.length) (h' : ks'.length = vs'.length) :
    cmp (.map ks vs) (.map ks' vs') =
      if ks.length = ks'.length then (cmps ks ks').then (cmps vs vs') else compare ks.length ks'.length := by
  simp only [cmp]
  split
  · rename_i hl
    simp only [show vs.length = vs'.length from h.symm.trans (hl.trans h'), ↓reduceIte]
  · rfl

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
  · simp only [cmp, rank]
  · simp only [cmp, rank]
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

theorem sameHead_variant (a : String) {fs gs : List ErlangTerm} (h : fs.length = gs.length) :
    SameHead (variant a fs) (variant a gs) := by
  cases fs with
  | nil => cases gs with
    | nil => exact .inl ⟨a, rfl, rfl⟩
    | cons => simp at h
  | cons f fs => cases gs with
    | nil => simp at h
    | cons g gs => exact .inr ⟨a, _, _, rfl, rfl, h⟩

/-- Variants of one atom compare as their fields, given equally many. -/
theorem cmp_variant_congr (a : String) {f1 f2 f1' f2' : List ErlangTerm} (h1 : f1.length = f2.length)
    (h1' : f1'.length = f2'.length) (h11 : f1.length = f1'.length) (h : cmps f1 f2 = cmps f1' f2') :
    cmp (variant a f1) (variant a f2) = cmp (variant a f1') (variant a f2') := by
  cases f1 with
  | nil =>
    obtain rfl : f2 = [] := List.eq_nil_of_length_eq_zero h1.symm
    obtain rfl : f1' = [] := List.eq_nil_of_length_eq_zero h11.symm
    obtain rfl : f2' = [] := List.eq_nil_of_length_eq_zero (h1'.symm.trans h11.symm)
    rfl
  | cons x xs =>
    cases f2 with
    | nil => simp at h1
    | cons y ys =>
    cases f1' with
    | nil => simp at h11
    | cons x' xs' =>
    cases f2' with
    | nil => simp at h1'
    | cons y' ys' =>
    show cmp (.tuple (.atom a :: x :: xs)) (.tuple (.atom a :: y :: ys)) =
      cmp (.tuple (.atom a :: x' :: xs')) (.tuple (.atom a :: y' :: ys'))
    rw [cmp_tuple, cmp_tuple, ite_eq_left_of_eq_true _ _ (eq_true (by simpa using h1)),
      ite_eq_left_of_eq_true _ _ (eq_true (by simpa using h1'))]
    show (cmp (.atom a) (.atom a)).then (cmps (x :: xs) (y :: ys)) =
      (cmp (.atom a) (.atom a)).then (cmps (x' :: xs') (y' :: ys'))
    rw [h]

end ErlangTerm

section
variable {R : ValRen}
attribute [local instance] lexOrd

def ErlRel (T T' : Signatures) (R : ValRen) (t : Ty) (e e' : ErlangTerm) : Prop :=
  ∃ (a : t.den0 T) (a' : t.den0 T'), Ty.rel0 R t a a' ∧ e = t.erl a ∧ e' = t.erl a'

/-- The Erlang term of a value of variants (`Ty.erl` of a declared type, read on its variants). -/
abbrev altErl (vs : List (Alt Ty)) (x : (Ty.semAltsWith Dsl.base T vs).1) : ErlangTerm :=
  ErlangTerm.variant (atomName (vs.get (Alts.view x).1).name) (Dens.mapMem _ (Alts.view x).2 fun t _ z => Ty.erl t z)

theorem erl_adt {n : TypeName} {args : List Ty} (x : (Ty.adt n args).den0 T) :
    Ty.erl (.adt n args) x = altErl _ (Adt.toAlts x) := by
  rw [Ty.erl]

theorem altErl_cast {vs ws : List (Alt Ty)} (h : ws = vs) (x : (Ty.semAltsWith Dsl.base T ws).1) :
    altErl vs (cast (congrArg (fun vs => (Ty.semAltsWith Dsl.base T vs).1) h) x) = altErl ws x := by
  subst h; rfl

theorem altErl_sameHead : {vs : List (Alt Ty)} →
    {r : (v : Fin vs.length) → (Ty.semsWith Dsl.base T (vs.get v).tys).1 → (Ty.semsWith Dsl.base T' (vs.get v).tys).1 → Prop} →
    {x : (Ty.semAltsWith Dsl.base T vs).1} → {x' : (Ty.semAltsWith Dsl.base T' vs).1} → Alts.Rel2 r x x' →
        ErlangTerm.SameHead (altErl vs x) (altErl vs x')
  | [], _, x, _, _ => nomatch x
  | _ :: _, _, .inl x, .inl x', _ => ErlangTerm.sameHead_variant _
      ((Dens.length_mapMem _ x _).trans (Dens.length_mapMem _ x' _).symm)
  | _ :: _, r, .inr _, .inr _, h => altErl_sameHead (r := fun v => r v.succ) h
  | _ :: _, _, .inl _, .inr _, h | _ :: _, _, .inr _, .inl _, h => h.elim

/-- Tuples whose values compare alike pairwise compare alike. -/
theorem cmps_mapMem_shift : {ts : List Ty} →
    {r : (t : Ty) → t ∈ ts → (Ty.semWith Dsl.base T t).1 → (Ty.semWith Dsl.base T' t).1 → Prop} →
    (∀ t m a a' b b', r t m a a' → r t m b b' → ErlangTerm.cmp (Ty.erl t a) (Ty.erl t b) = ErlangTerm.cmp (Ty.erl t a') (Ty.erl t b')) →
    {x : (Ty.semsWith Dsl.base T ts).1} → {x' : (Ty.semsWith Dsl.base T' ts).1} → {y : (Ty.semsWith Dsl.base T ts).1} →
    {y' : (Ty.semsWith Dsl.base T' ts).1} → Dens.Rel2 ts r x x' → Dens.Rel2 ts r y y' →
    ErlangTerm.cmps (Dens.mapMem ts x fun t _ z => Ty.erl t z) (Dens.mapMem ts y fun t _ z => Ty.erl t z) =
      ErlangTerm.cmps (Dens.mapMem ts x' fun t _ z => Ty.erl t z) (Dens.mapMem ts y' fun t _ z => Ty.erl t z)
  | [], _, _, (), (), (), (), _, _ => rfl
  | _ :: _, _, h, (_, _), (_, _), (_, _), (_, _), ⟨hx, hxs⟩, ⟨hy, hys⟩ => by
    simp only [Dens.mapMem_cons, ErlangTerm.cmps]
    rw [h _ _ _ _ _ _ hx hy, cmps_mapMem_shift (fun t' m => h t' (List.mem_cons_of_mem _ m)) hxs hys]

/-- Values of variants related pairwise compare alike, given that related fields do. -/
theorem altErl_shift : {vs : List (Alt Ty)} → (vs.map (atomName ·.name)).Nodup →
    {r : (v : Fin vs.length) → (Ty.semsWith Dsl.base T (vs.get v).tys).1 → (Ty.semsWith Dsl.base T' (vs.get v).tys).1 → Prop} →
    (∀ v a a' b b', r v a a' → r v b b' →
      ErlangTerm.cmps (Dens.mapMem _ a fun t _ z => Ty.erl t z) (Dens.mapMem _ b fun t _ z => Ty.erl t z) =
        ErlangTerm.cmps (Dens.mapMem _ a' fun t _ z => Ty.erl t z) (Dens.mapMem _ b' fun t _ z => Ty.erl t z)) →
    {x : (Ty.semAltsWith Dsl.base T vs).1} → {x' : (Ty.semAltsWith Dsl.base T' vs).1} →
    {y : (Ty.semAltsWith Dsl.base T vs).1} → {y' : (Ty.semAltsWith Dsl.base T' vs).1} → Alts.Rel2 r x x' → Alts.Rel2 r y y' →
    ErlangTerm.cmp (altErl vs x) (altErl vs y) = ErlangTerm.cmp (altErl vs x') (altErl vs y')
  | [], _, _, _, x, _, _, _, _, _ => nomatch x
  | _ :: _, _, _, hf, .inl x, .inl x', .inl y, .inl y', hx, hy =>
    ErlangTerm.cmp_variant_congr _
      ((Dens.length_mapMem _ x _).trans (Dens.length_mapMem _ y _).symm)
      ((Dens.length_mapMem _ x' _).trans (Dens.length_mapMem _ y' _).symm)
      ((Dens.length_mapMem _ x _).trans (Dens.length_mapMem _ x' _).symm)
      (hf ⟨0, by simp⟩ _ _ _ _ hx hy)
  | _ :: _, hd, r, hf, .inr _, .inr _, .inr _, .inr _, hx, hy => by
    rw [List.map_cons, List.nodup_cons] at hd
    exact altErl_shift hd.2 (r := fun v => r v.succ) (fun v => hf v.succ) hx hy
  | a :: vs, hd, _, _, .inl x, .inl x', .inr y, .inr y', hx, hy => by
    rw [List.map_cons, List.nodup_cons] at hd
    refine ErlangTerm.cmp_heads (altErl_sameHead (vs := a :: vs) (x := Sum.inl x) (x' := Sum.inl x') hx)
      (altErl_sameHead (vs := a :: vs) (x := Sum.inr y) (x' := Sum.inr y') hy) ?_
    rw [ErlangTerm.tag_variant, ErlangTerm.tag_variant]
    intro e
    have e : atomName a.name = atomName (vs.get (Alts.view y).1).name := Option.some.inj e
    exact hd.1 (by rw [e]; exact List.mem_map_of_mem (f := fun b : Alt Ty => atomName b.name) (List.get_mem _ _))
  | a :: vs, hd, _, _, .inr x, .inr x', .inl y, .inl y', hx, hy => by
    rw [List.map_cons, List.nodup_cons] at hd
    refine ErlangTerm.cmp_heads (altErl_sameHead (vs := a :: vs) (x := Sum.inr x) (x' := Sum.inr x') hx)
      (altErl_sameHead (vs := a :: vs) (x := Sum.inl y) (x' := Sum.inl y') hy) ?_
    rw [ErlangTerm.tag_variant, ErlangTerm.tag_variant]
    intro e
    have e : atomName (vs.get (Alts.view x).1).name = atomName a.name := Option.some.inj e
    exact hd.1 (by rw [← e]; exact List.mem_map_of_mem (f := fun b : Alt Ty => atomName b.name) (List.get_mem _ _))
  | _ :: _, _, _, _, .inl _, .inr _, _, _, hx, _ | _ :: _, _, _, _, .inr _, .inl _, _, _, hx, _
  | _ :: _, _, _, _, _, _, .inl _, .inr _, _, hy | _ :: _, _, _, _, _, _, .inr _, .inl _, _, hy => by
    first | exact hx.elim | exact hy.elim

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

theorem Ty.cmp_shift (hR : R.Mono) : (t : Ty) → t.comparable T = true → {x : t.den0 T} → {x' : t.den0 T'} → {y : t.den0 T} →
    {y' : t.den0 T'} → Ty.rel0 R t x x' → Ty.rel0 R t y y' → ErlangTerm.cmp (t.erl x) (t.erl y) = ErlangTerm.cmp (t.erl x') (t.erl y')
  | .int, _, _, _, _, _, hx, hy => by
    simp only [Ty.erl]
    exact congr (congrArg ErlangTerm.cmp (congrArg ErlangTerm.int (Ty.relWith_int.1 hx))) (congrArg ErlangTerm.int (Ty.relWith_int.1 hy))
  | .str, _, x, x', y, y', hx, hy => by
    have hx : x = x' := Ty.relWith_str.1 hx
    have hy : y = y' := Ty.relWith_str.1 hy
    simp only [Ty.erl]
    exact congr (congrArg (fun s : Str => ErlangTerm.cmp (.bin s.1)) hx) (congrArg (fun s : Str => ErlangTerm.bin s.1) hy)
  | .span, _, _, _, _, _, hx, hy => by
    simp only [Ty.erl]
    exact congr (congrArg ErlangTerm.cmp (congrArg ErlangTerm.int (Ty.relWith_span.1 hx))) (congrArg ErlangTerm.int (Ty.relWith_span.1 hy))
  | .bool, _, x, x', y, y', hx, hy => by
    have hx : x = x' := Ty.relWith_bool.1 hx
    have hy : y = y' := Ty.relWith_bool.1 hy
    cases x <;> cases x' <;> cases y <;> cases y' <;>
      first | (simp only [Ty.erl]; done) | exact Bool.noConfusion hx | exact Bool.noConfusion hy
  | .point .day, _, _, _, _, _, hx, hy => by
    simp only [Ty.erl]
    exact congr (congrArg ErlangTerm.cmp (congrArg ErlangTerm.int (Ty.relWith_point.1 hx))) (congrArg ErlangTerm.int (Ty.relWith_point.1 hy))
  | .point .ms, _, x, x', y, y', hx, hy => by
    simp only [Ty.erl]
    rw [ValRen.point_ms_eq (Ty.relWith_point.1 hx), ValRen.point_ms_eq (Ty.relWith_point.1 hy)]
    exact (cmp_int_add x y R.shift).symm
  | .id, _, _, _, _, _, hx, hy => by
    rcases Ty.relWith_id.1 hx with ⟨s, rfl, rfl⟩ | ⟨c, c', i, hc, rfl, rfl⟩ <;>
      rcases Ty.relWith_id.1 hy with ⟨s', rfl, rfl⟩ | ⟨e, e', j, he, rfl, rfl⟩
    · simp only [Ty.erl]
    · simp only [Ty.erl]
      rw [ErlangTerm.cmp_bin_tuple, ErlangTerm.cmp_bin_tuple]
    · simp only [Ty.erl]
      rw [ErlangTerm.cmp_tuple_bin, ErlangTerm.cmp_tuple_bin]
    · simp only [Ty.erl]
      rw [ErlangTerm.cmp_pair, ErlangTerm.cmp_pair, cmp_nat_mono hR hc he]
  | .param _, _, _, _, _, _, _, _ => by simp only [Ty.erl]
  | .dsl k _, h, x, x', y, y', hx, hy => by
    cases k <;> simp at h
    simp only [Ty.erl]
    exact cmp_nat_mono hR (Ty.relWith_dsl.1 hx) (Ty.relWith_dsl.1 hy)
  | .fn .., h, _, _, _, _, _, _ => by simp at h
  | .list t, h, xs, xs', ys, ys', hx, hy => by
    have hE : ∀ a a' b b', ErlRel T T' R t a a' → ErlRel T T' R t b b' → ErlangTerm.cmp a b = ErlangTerm.cmp a' b' := by
      rintro _ _ _ _ ⟨a, a', ha, rfl, rfl⟩ ⟨b, b', hb, rfl, rfl⟩
      exact Ty.cmp_shift hR t h ha hb
    have rel : ∀ {l : List (t.den0 T)} {l' : List (t.den0 T')}, Forall2 (Ty.rel0 R t) l l' → Forall2 (ErlRel T T' R t)
        (l.map (t.erl)) (l'.map (t.erl)) :=
      fun hl => forall2_map2 (fun a a' ha => ⟨a, a', ha, rfl, rfl⟩) hl
    simp only [Ty.erl]
    exact ErlangTerm.cmp_list_congr hE (rel (Ty.relWith_list.1 hx)) (rel (Ty.relWith_list.1 hy))
  | .bag t, h, xs, xs', ys, ys', hx, hy => by
    have hE : ∀ a a' b b', ErlRel T T' R t a a' → ErlRel T T' R t b b' → ErlangTerm.cmp a b = ErlangTerm.cmp a' b' := by
      rintro _ _ _ _ ⟨a, a', ha, rfl, rfl⟩ ⟨b, b', hb, rfl, rfl⟩
      exact Ty.cmp_shift hR t h ha hb
    have rel : ∀ {l : List (t.den0 T)} {l' : List (t.den0 T')}, Multi (Ty.rel0 R t) l l' →
        Forall2 (ErlRel T T' R t) (ErlangTerm.sort (l.map (t.erl))) (ErlangTerm.sort (l'.map (t.erl))) := by
      rintro l l' ⟨zs, hz, hp⟩
      rw [← (ErlangTerm.sort_eq_iff _ _).2 (hp.map (t.erl))]
      exact ErlangTerm.sort_forall2 hE (forall2_map2 (fun a a' ha => ⟨a, a', ha, rfl, rfl⟩) hz)
    simp only [Ty.erl]
    exact ErlangTerm.cmp_list_congr hE (rel (Ty.relWith_bag.1 hx)) (rel (Ty.relWith_bag.1 hy))
  | .table k v, h, x, x', y, y', hx, hy => by
    simp only [Ty.comparable_table, Bool.and_eq_true] at h
    let P (e e' : ErlangTerm × ErlangTerm) : Prop := ErlRel T T' R k e.1 e'.1 ∧ ErlRel T T' R v e.2 e'.2
    have hEk : ∀ a a' b b', ErlRel T T' R k a a' → ErlRel T T' R k b b' → ErlangTerm.cmp a b = ErlangTerm.cmp a' b' := by
      rintro _ _ _ _ ⟨a, a', ha, rfl, rfl⟩ ⟨b, b', hb, rfl, rfl⟩
      exact Ty.cmp_shift hR k h.1 ha hb
    have hEv : ∀ a a' b b', ErlRel T T' R v a a' → ErlRel T T' R v b b' → ErlangTerm.cmp a b = ErlangTerm.cmp a' b' := by
      rintro _ _ _ _ ⟨a, a', ha, rfl, rfl⟩ ⟨b, b', hb, rfl, rfl⟩
      exact Ty.cmp_shift hR v h.2 ha hb
    have hP : ∀ p p' q q', P p p' → P q q' → compare p q = compare p' q' := by
      intro p p' q q' hp hq
      show (ErlangTerm.cmp p.1 q.1).then (ErlangTerm.cmp p.2 q.2) = (ErlangTerm.cmp p'.1 q'.1).then (ErlangTerm.cmp p'.2 q'.2)
      rw [hEk _ _ _ _ hp.1 hq.1, hEv _ _ _ _ hp.2 hq.2]
    have rel : ∀ {z : (Ty.table k v).den0 T} {z' : (Ty.table k v).den0 T'}, Ty.rel0 R (.table k v) z z' →
        Forall2 P (ErlangTerm.sort (z.1.map fun e => (k.erl e.1, v.erl e.2)))
          (ErlangTerm.sort (z'.1.map fun e => (k.erl e.1, v.erl e.2))) := by
      intro z z' hz'
      obtain ⟨zs, hz, hp⟩ := Ty.relWith_table.1 hz'
      rw [← (ErlangTerm.sort_eq_iff _ _).2 (hp.map (fun e => (k.erl e.1, v.erl e.2)))]
      exact ErlangTerm.sort_forall2 hP (forall2_map2 (fun a a' ha => ⟨⟨a.1, a'.1, ha.1, rfl, rfl⟩, ⟨a.2, a'.2, ha.2, rfl, rfl⟩⟩) hz)
    have hrx := rel hx
    have hry := rel hy
    simp only [Ty.erl]
    rw [ErlangTerm.cmp_map _ _ _ _ (by simp) (by simp), ErlangTerm.cmp_map _ _ _ _ (by simp) (by simp)]
    simp only [List.length_map, forall2_length hrx, forall2_length hry]
    split
    · rw [ErlangTerm.cmps_congr hEk (forall2_map2 (fun _ _ h => h.1) hrx) (forall2_map2 (fun _ _ h => h.1) hry),
        ErlangTerm.cmps_congr hEv (forall2_map2 (fun _ _ h => h.2) hrx) (forall2_map2 (fun _ _ h => h.2) hry)]
    · rfl
  | .tuple ts, h, x, x', y, y', hx, hy => by
    simp only [Ty.erl]
    rw [ErlangTerm.cmp_tuple, ErlangTerm.cmp_tuple,
      ite_eq_left_of_eq_true _ _ (eq_true ((Dens.length_mapMem ts x _).trans (Dens.length_mapMem ts y _).symm)),
      ite_eq_left_of_eq_true _ _ (eq_true ((Dens.length_mapMem ts x' _).trans (Dens.length_mapMem ts y' _).symm))]
    exact cmps_mapMem_shift (fun t m _ _ _ _ ha hb => Ty.cmp_shift hR t (Ty.comparables_iff.1 h t m) ha hb)
      (Ty.relWith_tuple.1 hx) (Ty.relWith_tuple.1 hy)
  | .adt i args, h, x, x', y, y', hx, hy => by
    have hd := T.atoms_nodup i args
    have ho := Ty.comparable_adt_iff.1 h
    simp only [Ty.rel0, Ty.relWith] at hx hy
    obtain ⟨e, hx⟩ := hx
    obtain ⟨_, hy⟩ := hy
    rw [erl_adt x, erl_adt x', erl_adt y, erl_adt y', ← altErl_cast e, ← altErl_cast e]
    exact altErl_shift hd (fun _ _ _ _ _ ha hb => cmps_mapMem_shift
      (fun t m _ _ _ _ h1 h2 => Ty.cmp_shift hR t (ho _ (List.get_mem _ _) t m) h1 h2) ha hb) hx hy
termination_by t => t.size T

end

end Tazuna.Ir
