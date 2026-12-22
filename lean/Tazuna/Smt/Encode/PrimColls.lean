import Tazuna.Smt.Encode.PrimCodeThm

/-! The claims of the built-ins over a collection's items. -/

namespace Tazuna.Smt

open Tazuna.Ir BuildE G
variable {T : TypeTable} {M : SolverModel} {L : Layout} {t : TermTable}

/-- Whether a function fits every item of a bag. -/
def bagFits {a r : Ty} (xs : (Ty.bag a).den T) (ψ : Fitting T (.fn [a] r)) : Prop := allFit xs fun x : a.den T => (ψ (x, ()) (Fitting.dflt _, ())).1

/-- Whether a function fits every entry of a table. -/
def tableFits {k w r : Ty} (x : (Ty.table k w).den T) (ψ : Fitting T (.fn [k, w] r)) : Prop :=
  allFit x.1 fun e : k.den T × w.den T => (ψ (e.1, e.2, ()) (Fitting.dflt _, Fitting.dflt _, ())).1

section
variable {r o : Ty} {ho : o.termCoded = true} {X : TermTable}

theorem bagOver_ok {a : Ty} {f : (Ty.fn [.bag a, .fn [a] r] o).den T} {φ : Fitting T (.fn [.bag a, .fn [a] r] o)}
    (hφ : ∀ x g φs, (φ (x, g, ()) φs).1 ↔ bagFits x φs.2.1)
    {use : Nat → {u : TermTable} → SlotsIn u [L.sort a] → TmsIn (L.sort r) u → Build u (TmIn · (L.sort o))}
    (huse : ∀ {u} (xs : (Ty.bag a).den T) (g : (Ty.fn [a] r).den T) d dt (S : SlotsIn u [L.sort a]) (qs : TmsIn (L.sort r) u),
      collD L T (.bag a) [a] = .ok (d, S.val.length, dt) →
      (use dt S qs).Keeps fun X x => ∀ sv ys, (∀ p ∈ sv, p.2.length = 1) → ys.Perm xs →
        AlignedV X M (EBag L a) (fun y v => RelV L r (g (y, ())) v) S.val qs.val sv ys → RelV L o (f (xs, g, ())) (X.den M x.id)) :
    Rel M L X (.fn [.bag a, .fn [a] r] o) f (closed (fun xs => bagOver T a r o use xs ho) (t := t)).val ∧
      FRel M L X (.fn [.bag a, .fn [a] r] o) f φ (closed (fun xs => bagOver T a r o use xs ho) (t := t)).val :=
  rel_closed (ps := [.bag a, .fn [a] r]) (Ty.notFn_of_termCoded ho) fun xs (x, g, _) ⟨hx, hg, _⟩ =>
    onBag_keeps (Rel.here (c := xs.hd) hx) fun h1 d dt S hc hS =>
      (overSlots_keeps (ps := [a]) (α := a.den T) (fun y => (y, ())) (Fitting.dflt _, ()) eBag_rels (Rel.le h1 hg) hS
        fun h2 qs => huse x g d dt _ qs hc).mono fun _ _ _ h =>
          ⟨h.1, fun φs hs => (h.2 φs.2.1 (FRel.le h1 hs.2.1)).trans (hφ x g φs).symm⟩

theorem tableOver_ok {k w : Ty} {f : (Ty.fn [.table k w, .fn [k, w] r] o).den T} {φ : Fitting T (.fn [.table k w, .fn [k, w] r] o)}
    (hφ : ∀ x g φs, (φ (x, g, ()) φs).1 ↔ tableFits x φs.2.1)
    {use : Nat → {u : TermTable} → SlotsIn u [L.sort k, L.sort w] → TmsIn (L.sort r) u → Build u (TmIn · (L.sort o))}
    (huse : ∀ {u} (x : (Ty.table k w).den T) (g : (Ty.fn [k, w] r).den T) d dt (S : SlotsIn u [L.sort k, L.sort w]) (qs : TmsIn (L.sort r) u),
      collD L T (.table k w) [k, w] = .ok (d, S.val.length, dt) →
      (use dt S qs).Keeps fun X c => ∀ sv ys, (∀ p ∈ sv, p.2.length = 2) → ys.Perm x.1 →
        AlignedV X M (ETab L k w) (fun e v => RelV L r (g (e.1, e.2, ())) v) S.val qs.val sv ys → RelV L o (f (x, g, ())) (X.den M c.id)) :
    Rel M L X (.fn [.table k w, .fn [k, w] r] o) f (closed (fun xs => tableOver T k w r o use xs ho) (t := t)).val ∧
      FRel M L X (.fn [.table k w, .fn [k, w] r] o) f φ (closed (fun xs => tableOver T k w r o use xs ho) (t := t)).val :=
  rel_closed (ps := [.table k w, .fn [k, w] r]) (Ty.notFn_of_termCoded ho) fun xs (x, g, _) ⟨hx, hg, _⟩ =>
    onTable_keeps (Rel.here (c := xs.hd) hx) fun h1 d dt S hc hS =>
      (overSlots_keeps (ps := [k, w]) (α := k.den T × w.den T) (fun e => (e.1, e.2, ())) (Fitting.dflt _, Fitting.dflt _, ()) eTab_rels
        (Rel.le h1 hg) hS fun h2 qs => huse x g d dt _ qs hc).mono fun _ _ _ h =>
          ⟨h.1, fun φs hs => (h.2 φs.2.1 (FRel.le h1 hs.2.1)).trans (hφ x g φs).symm⟩
end

/-- Slots aligned with a predicate's results, read as the predicate. -/
theorem aligned_pred {α : Type} {ss : List SmtSort} {X : TermTable} {E : α → List Val → Prop} {p : α → Ty.bool.den T} {S : List (Slot ss)}
    {qs : List (Tm .bool)} {sv : List (Bool × List Val)} {ys : List α} (h : AlignedV X M E (fun y v => RelV L .bool (p y) v) S qs sv ys) :
    Aligned X M E (fun y => Ty.toBool (p y)) S qs sv ys := alignedV_mono (fun _ v h => (relV_bool _ v).1 h) h

theorem alignedV_length {α : Type} {ss : List SmtSort} {s : SmtSort} {X : TermTable} {E : α → List Val → Prop} {V : α → Val → Prop} :
    {S : List (Slot ss)} → {qs : List (Tm s)} → {sv : List (Bool × List Val)} → {ys : List α} → AlignedV X M E V S qs sv ys → S.length = sv.length
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, (false, _) :: _, _, ⟨_, _, h⟩ | _ :: _, _ :: _, (true, _) :: _, _ :: _, ⟨_, _, _, _, h⟩ => congrArg (· + 1) (alignedV_length h)

/-- What the kept slots hold: the items `P` keeps, at the collection's own size. -/
theorem keptT_keeps {ss : List SmtSort} {d dt : Nat} {S : SlotsIn t ss} {qs : TmsIn .bool t} :
    (keptT d dt S qs).Keeps fun X r => ∀ {α : Type} {E : α → List Val → Prop} {P : α → Bool} sv ys, Aligned X M E P S.val qs.val sv ys →
      ∃ sv', X.den M r.id = slotsVal d dt sv' ∧ sv'.length = S.val.length ∧ Holds2 E (ys.filter P) sv' ∧ sv'.map (·.2) = sv.map (·.2) :=
  .bind (filterSlots_keeps _ _ _ _) fun h1 S' hS' => (slotsTerm_keeps _).mono fun X hX hr α E P sv ys hA => by
    obtain ⟨sv', h1', h2', h3'⟩ := (hS' X ((Build.le _).trans hX)).2 M sv ys hA
    refine ⟨sv', hr M sv' h1', ?_, h2', h3'⟩
    have hl : sv'.length = sv.length := by simpa using congrArg List.length h3'
    exact hl.trans (alignedV_length hA).symm

theorem map_snd_widths {sv sv' : List (Bool × List Val)} (h : sv'.map (·.2) = sv.map (·.2)) {w : Nat} (hw : ∀ p ∈ sv, p.2.length = w) :
    ∀ p ∈ sv', p.2.length = w := fun p hp => by
  obtain ⟨q, hq, e⟩ := List.mem_map.1 (h ▸ List.mem_map_of_mem hp : p.2 ∈ sv.map (·.2))
  exact e ▸ hw q hq

theorem bagSize_ok : PrimOk T M L .bagSize := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine fun xs (x, _) ⟨hx, _⟩ => onBag_keeps (Rel.here (c := xs.hd) hx) fun h1 d dt S hc hS => one_keeps ((sizeT_keeps _).mono fun X hX h => ?_)
  obtain ⟨sv, ys, hSd, -, hp, hh⟩ := hS X ((Build.le _).trans hX)
  exact (RelWith_int L).2 ((h M sv hSd).trans (by rw [← holds2_length hh, hp.length_eq]; rfl))

theorem tableSize_ok : PrimOk T M L .tableSize := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine fun xs (x, _) ⟨hx, _⟩ => onTable_keeps (Rel.here (c := xs.hd) hx) fun h1 d dt S hc hS => one_keeps ((sizeT_keeps _).mono fun X hX h => ?_)
  obtain ⟨sv, ys, hSd, -, hp, hh⟩ := hS X ((Build.le _).trans hX)
  exact (RelWith_int L).2 ((h M sv hSd).trans (by rw [← holds2_length hh, hp.length_eq]; rfl))

theorem bagCount_ok : PrimOk T M L .bagCount := by
  intro pl args hp t s h X; cases h
  refine bagOver_ok (a := argOf args 0) (r := .bool) (o := .int) ?_ ?_; · exact fun _ _ _ => Iff.rfl
  exact fun xs g d dt S qs hc => (countT_keeps _).mono fun X hX h sv ys hw hp hA =>
    (RelWith_int L).2 ((h M sv ys (aligned_pred hA)).trans (by rw [(hp.filter _).length_eq]; rfl))

theorem bagAny_ok : PrimOk T M L .bagAny := by
  intro pl args hp t s h X; cases h
  refine bagOver_ok (a := argOf args 0) (r := .bool) (o := .bool) ?_ ?_; · exact fun _ _ _ => Iff.rfl
  exact fun xs g d dt S qs hc => (anySlotT_keeps _).mono fun X hX h sv ys hw hp hA =>
    (relV_bool _ _).2 ((h M sv ys (aligned_pred hA)).trans (by rw [hp.any_eq]; exact congrArg Val.bool (toBool_ofBool (T := T) _).symm))

theorem bagAll_ok : PrimOk T M L .bagAll := by
  intro pl args hp t s h X; cases h
  refine bagOver_ok (a := argOf args 0) (r := .bool) (o := .bool) ?_ ?_; · exact fun _ _ _ => Iff.rfl
  exact fun xs g d dt S qs hc => (allSlotT_keeps _).mono fun X hX h sv ys hw hp hA =>
    (relV_bool _ _).2 ((h M sv ys (aligned_pred hA)).trans (by rw [hp.all_eq]; exact congrArg Val.bool (toBool_ofBool (T := T) _).symm))

theorem bagSum_ok : PrimOk T M L .bagSum := by
  intro pl args hp t s h X; cases h
  refine bagOver_ok (a := argOf args 0) (r := .int) (o := .int) ?_ ?_; · exact fun _ _ _ => Iff.rfl
  exact fun xs g d dt S qs hc => (sumSlotT_keeps _).mono fun X hX h sv ys hw hp hA =>
    (RelWith_int L).2 ((h M sv ys (alignedV_mono (V' := fun y v => v = .int (g (y, ()))) (fun _ _ h => (RelWith_int L).1 h) hA)).trans (by
      simp only [Prim.den, Builtin.sumBy, foldl_add, Int.zero_add]; exact congrArg Val.int (sum_perm (hp.map fun y => g (y, ())))))

theorem bagFilter_ok : PrimOk T M L .bagFilter := by
  intro pl args hp t s h X; cases h
  refine bagOver_ok (a := argOf args 0) (r := .bool) (o := (.bag (argOf args 0))) ?_ ?_; · exact fun _ _ _ => Iff.rfl
  exact fun xs g d dt S qs hc => keptT_keeps.mono fun X hX h sv ys hw hp hA =>
    let ⟨sv', e, hl, hh, hs⟩ := h sv ys (aligned_pred hA)
    CollAt.bag ⟨d, _, dt, sv', _, hc, e, hl, map_snd_widths hs hw, hp.filter _, hh⟩

theorem tableCount_ok : PrimOk T M L .tableCount := by
  intro pl args hp t s h X; cases h
  refine tableOver_ok (k := argOf args 0) (w := argOf args 1) (r := .bool) (o := .int) ?_ ?_; · exact fun _ _ _ => Iff.rfl
  exact fun x g d dt S qs hc => (countT_keeps _).mono fun X hX h sv ys hw hp hA =>
    (RelWith_int L).2 ((h M sv ys (aligned_pred hA)).trans (by rw [(hp.filter _).length_eq]; rfl))

theorem tableAny_ok : PrimOk T M L .tableAny := by
  intro pl args hp t s h X; cases h
  refine tableOver_ok (k := argOf args 0) (w := argOf args 1) (r := .bool) (o := .bool) ?_ ?_; · exact fun _ _ _ => Iff.rfl
  exact fun x g d dt S qs hc => (anySlotT_keeps _).mono fun X hX h sv ys hw hp hA =>
    (relV_bool _ _).2 ((h M sv ys (aligned_pred hA)).trans (by rw [hp.any_eq]; exact congrArg Val.bool (toBool_ofBool (T := T) _).symm))

theorem tableAll_ok : PrimOk T M L .tableAll := by
  intro pl args hp t s h X; cases h
  refine tableOver_ok (k := argOf args 0) (w := argOf args 1) (r := .bool) (o := .bool) ?_ ?_; · exact fun _ _ _ => Iff.rfl
  exact fun x g d dt S qs hc => (allSlotT_keeps _).mono fun X hX h sv ys hw hp hA =>
    (relV_bool _ _).2 ((h M sv ys (aligned_pred hA)).trans (by rw [hp.all_eq]; exact congrArg Val.bool (toBool_ofBool (T := T) _).symm))

theorem tableFilter_ok : PrimOk T M L .tableFilter := by
  intro pl args hp t s h X; cases h
  refine tableOver_ok (k := argOf args 0) (w := argOf args 1) (r := .bool) (o := (.table (argOf args 0) (argOf args 1))) ?_ ?_; · exact fun _ _ _ => Iff.rfl
  exact fun x g d dt S qs hc => keptT_keeps.mono fun X hX h sv ys hw hp hA =>
    let ⟨sv', e, hl, hh, hs⟩ := h sv ys (aligned_pred hA)
    CollAt.table ⟨d, _, dt, sv', _, hc, e, hl, map_snd_widths hs hw, hp.filter _, hh⟩

end Tazuna.Smt
