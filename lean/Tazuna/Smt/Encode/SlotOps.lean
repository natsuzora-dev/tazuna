import Tazuna.Smt.SlotBuild

/-! The slot builders on typed handles. -/

namespace Tazuna.Smt

open Tazuna.Ir (Forall2)


namespace G
variable {ss : List SmtSort} {t : TermTable} {s r : SmtSort} {β : Type}

def countT (S : SlotsIn t ss) (qs : TmsIn .bool t) : Grown t (TmIn · .int) :=
  foldSlots (fun f q => (and f q).bind fun _ c => oneIf c) add (int 0) S qs

/-- Each occupied slot's `q` holds. -/
def allSlotT (S : SlotsIn t ss) (qs : TmsIn .bool t) : Grown t (TmIn · .bool) :=
  foldSlots (fun f q => (not f).bind fun h nf => or nf (q.lift h)) and (lit true) S qs

def sumSlotT (S : SlotsIn t ss) (qs : TmsIn .int t) : Grown t (TmIn · .int) :=
  foldSlots (fun f q => (int 0).bind fun h z => ite (f.lift h) (q.lift h) z) add (int 0) S qs

section
variable {S : SlotsIn t ss}

theorem countT_keeps (qs : TmsIn .bool t) : (countT S qs).Keeps fun X r => ∀ {α : Type} {E : α → List Val → Prop} {P : α → Bool} M sv ys,
    Aligned X M E P S.val qs.val sv ys → X.den M r.id = .int (ys.filter P).length := fun X hX _ E P M sv ys hA =>
  (foldSlots_keeps (E := E) (V := fun y v => v = .bool (P y)) (oneV := fun f q => .int (if (f.toBool && q.toBool) then 1 else 0))
    (opV := fun a b => .int (a.toInt + b.toInt)) (φ := fun n : Nat => .int n) (fun y n => if P y then n + 1 else n) 0
    (fun f q => .bind (and_keeps f q) fun h c hc X hX M => by
      rw [oneIf_keeps c X hX M, hc X ((Grown.le _).trans hX) M]; rfl)
    add_keeps (int_keeps 0) (fun _ _ => by simp [Val.toBool, Val.toInt])
    (fun y q n h => by subst h; cases P y <;> simp [Val.toBool, Val.toInt]; omega) S qs X hX M sv ys hA).trans
    (congrArg (fun n : Nat => Val.int n) (by
        clear hA; induction ys with
        | nil => rfl
        | cons y ys ih => simp only [List.foldr_cons, List.filter_cons, ih]; split <;> rfl))

theorem allSlotT_keeps (qs : TmsIn .bool t) : (allSlotT S qs).Keeps fun X r => ∀ {α : Type} {E : α → List Val → Prop} {P : α → Bool} M sv ys,
    Aligned X M E P S.val qs.val sv ys → X.den M r.id = .bool (ys.all P) := fun X hX _ E P M sv ys hA =>
  (foldSlots_keeps (E := E) (one := fun f q => (not f).bind fun h nf => or nf (q.lift h)) (V := fun y v => v = .bool (P y))
    (oneV := fun f q => .bool (!f.toBool || q.toBool)) (opV := fun a b => .bool (a.toBool && b.toBool)) (φ := .bool)
    (fun y b => P y && b) true
    (fun f q => .bind (not_keeps f) fun h c hc X hX M => by
      rw [or_keeps _ _ X hX M, hc X ((Grown.le _).trans hX) M]; rfl)
    and_keeps (lit_keeps true) (fun _ _ => rfl) (fun y q n h => by subst h; rfl) S qs X hX M sv ys hA).trans
    (congrArg _ (by clear hA; induction ys with
        | nil => rfl
        | cons y ys ih => rw [List.foldr_cons, ih, List.all_cons]))

theorem sumSlotT_keeps (qs : TmsIn .int t) : (sumSlotT S qs).Keeps fun X r =>
    ∀ {α : Type} {E : α → List Val → Prop} {g : α → Int} M sv ys,
    AlignedV X M E (fun y v => v = .int (g y)) S.val qs.val sv ys → X.den M r.id = .int (ys.map g).sum := fun X hX _ E g M sv ys hA =>
  (foldSlots_keeps (E := E) (V := fun y v => v = .int (g y)) (oneV := fun f q => if f.toBool then q else .int 0) (opV := fun a b => .int (a.toInt + b.toInt)) (φ := .int) (fun y n => g y + n) 0
    (fun f q => .bind (int_keeps 0) fun h z hz X hX M => by
      rw [ite_keeps _ _ _ X hX M, hz X ((Grown.le _).trans hX) M]; rfl)
    add_keeps (int_keeps 0) (fun _ _ => by simp [Val.toBool, Val.toInt])
    (fun y q n h => by subst h; simp [Val.toBool, Val.toInt]) S qs X hX M sv ys hA).trans
    (by rw [List.sum, List.foldr_map])
end

/-- `allSlotT` holds where each occupied slot's guard does. -/
theorem allSlotT_holds (S : SlotsIn t ss) (qs : TmsIn .bool t) : (allSlotT S qs).Keeps fun X r => ∀ M,
    X.Holds M r.tm ↔ GuardsHold X M S.val qs.val :=
  (foldT_keeps (V := BothIn (SlotOf fun sl : Slot ss => sl) (@Tm.Valid .bool))
    (one := fun x => (not ⟨x.val.1.1.id, x.valid.1.1⟩).bind fun h nf => or nf (TmIn.lift ⟨x.val.2.id, x.valid.2⟩ h))
    (oneV := fun X M p => .bool (!(X.den M p.1.1.id).toBool || (X.den M p.2.id).toBool))
    (opV := fun a b => .bool (a.toBool && b.toBool))
    (fun x => .bind (not_keeps _) fun h c hc X hX M => by
      rw [or_keeps _ _ X hX M, hc X ((Grown.le _).trans hX) M]; rfl)
    and_keeps (lit_keeps true) _ (zip_valid S.valid qs.valid)).mono fun X _ h M => by
      refine (iff_of_eq (congrArg (Val.toBool · = true) (h M))).trans ?_
      generalize S.val = S; generalize qs.val = qs
      induction S generalizing qs with
      | nil => simp [GuardsHold, Val.toBool]
      | cons sl S ih => cases qs with
        | nil => simp [GuardsHold, Val.toBool]
        | cons q qs =>
          simp only [List.zip_cons_cons, List.foldr_cons, GuardsHold, toBool_bool, Bool.and_eq_true, ← ih qs]
          refine and_congr ?_ Iff.rfl
          cases (X.den M sl.1.id).toBool <;> cases (X.den M q.id).toBool <;> simp

/-- The slots, occupied where they were and their `q` holds. -/
def filterSlots : {t : TermTable} → (S : List (Slot ss)) → (qs : List (Tm .bool)) → SlotsValid t S → QsValid t qs →
    Grown t (SlotsIn · ss)
  | _, sl :: S, q :: qs, hS, hq =>
    have hS' := slotsValid_cons.1 hS
    (and ⟨sl.1.id, hS'.1.1⟩ ⟨q.id, hq q (.head _)⟩).bind fun h1 c =>
    (filterSlots S qs (hS'.2.le h1) (QsValid.le (fun q' h => hq q' (.tail _ h)) h1)).bind fun h2 r =>
    .pure ⟨(c.tm, sl.2) :: r.val, slotsValid_cons.2 ⟨⟨c.valid.le h2, hS'.1.2.le (h1.trans h2)⟩, r.valid⟩⟩
  | _, [], _, _, _ | _, _ :: _, [], _, _ => .pure ⟨[], slotsValid_nil⟩

theorem filterSlots_keeps : {t : TermTable} → (S : List (Slot ss)) →
    (qs : List (Tm .bool)) → (hS : SlotsValid t S) → (hq : QsValid t qs) → (filterSlots S qs hS hq).Keeps fun X r => (qs.length = S.length → r.val.length = S.length) ∧
      ∀ {α : Type} {E : α → List Val → Prop} {P : α → Bool} M sv ys,
      Aligned X M E P S qs sv ys → ∃ sv', SlotsDen X M r.val sv' ∧ Holds2 E (ys.filter P) sv' ∧ sv'.map (·.2) = sv.map (·.2)
  | _, sl :: S, q :: qs, hS, hq => by
    rw [filterSlots]
    refine .bind (and_keeps _ _) fun h1 c hc => .bind (filterSlots_keeps S qs _ _) fun h2 r hr X hX => ?_
    replace hX := (Grown.le _).trans hX
    refine ⟨fun h => congrArg (· + 1) ((hr X hX).1 (by simpa using h)), fun {α E P} M sv ys hA => ?_⟩
    have ec := hc X (h2.trans hX) M
    match sv, ys, hA with
    | (false, vs) :: sv, ys, ⟨hf, hx, hA⟩ =>
      obtain ⟨sv', h1', h2', h3'⟩ := (hr X hX).2 M sv ys hA
      exact ⟨(false, vs) :: sv', ⟨by rw [show X.den M c.tm.id = _ from ec, hf]; rfl, hx, h1'⟩, by simpa [Holds2, occupied] using h2', by simp [h3']⟩
    | (true, vs) :: sv, y :: ys, ⟨hf, hx, he, hqy, hA⟩ =>
      obtain ⟨sv', h1', h2', h3'⟩ := (hr X hX).2 M sv ys hA
      refine ⟨(P y, vs) :: sv', ⟨by rw [show X.den M c.tm.id = _ from ec, hf, hqy]; rfl, hx, h1'⟩, ?_, by simp [h3']⟩
      cases hP : P y <;> simp only [Holds2, occupied, List.filter_cons, hP] at h2' ⊢
      · simpa using h2'
      · simpa [Ir.Forall2] using ⟨he, h2'⟩
  | _, [], qs, _, _ => fun X _ => ⟨fun _ => rfl, fun {α E P} M sv ys hA => by
      match qs, sv, ys, hA with
      | [], [], [], _ => exact ⟨[], trivial, by simp [Holds2, occupied, Ir.Forall2], rfl⟩⟩
  | _, _ :: _, [], _, _ => fun X _ => ⟨fun h => (nomatch h), fun {α E P} M sv ys hA => by
      match sv, hA with
      | [], h => exact h.elim
      | (false, _) :: _, h => exact h.elim
      | (true, _) :: _, h => exact (by cases ys <;> exact h.elim)⟩

/-- The slots with `x` in the first free one, after the pending flag `p` (whether `x` still waits for a slot); the
second result is whether it still waits after the last slot. Each slot's flag holds every earlier slot's, and its
`here` guards every item. -/
def insertSlots : {t : TermTable} → ItemsIn t ss → TmIn t .bool → (S : List (Slot ss)) → SlotsValid t S →
    Grown t fun u => SlotsIn u ss × TmIn u .bool
  | _, _, p, [], _ => .pure (⟨[], slotsValid_nil⟩, p)
  | _, x, p, sl :: S, hS =>
    have hS' := slotsValid_cons.1 hS
    (not ⟨sl.1.id, hS'.1.1⟩).bind fun h1 nf =>
    (and (p.lift h1) nf).bind fun h2 here =>
    (and (p.lift (by le_chain)) ⟨sl.1.id, hS'.1.1.le (by le_chain)⟩).bind fun h3 pf =>
    (insertSlots (x.lift (by le_chain)) pf S (hS'.2.le (by le_chain))).bind fun h4 r =>
    (or ⟨sl.1.id, hS'.1.1.le (by le_chain)⟩ (here.lift (by le_chain))).bind fun h5 f =>
    (itemsIte (here.lift (by le_chain)) (x.lift (by le_chain)) ⟨sl.2, hS'.1.2.le (by le_chain)⟩).bind fun h6 ys =>
    .pure (⟨(f.tm, ys.items) :: r.1.val, slotsValid_cons.2 ⟨⟨f.valid.le h6, ys.valid⟩, r.1.valid.le (by le_chain)⟩⟩,
      r.2.lift (by le_chain))

theorem itemsIte_keeps (c : TmIn t .bool) (xs ys : ItemsIn t ss) : (itemsIte c xs ys).Keeps fun X r => ∀ M,
    r.items.dens X M = if (X.den M c.id).toBool then xs.items.dens X M else ys.items.dens X M := fun X hX M => by
  have hle := (itemsIte c xs ys).le.trans hX
  have h := itemsIte_sat c M xs ys
  unfold Grown.Sat ItemsIn.dens at h
  rw [SlotItems.dens_le hX M (itemsIte c xs ys).val.valid, h, TmIn.den_at c hle, SlotItems.dens_le hle M xs.valid,
    SlotItems.dens_le hle M ys.valid]

theorem insertSlots_keeps : {t : TermTable} → (x : ItemsIn t ss) → (p : TmIn t .bool) → (S : List (Slot ss)) →
    (hS : SlotsValid t S) → (insertSlots x p S hS).Keeps fun X r => r.1.val.length = S.length ∧
      ∀ M sv pb, X.den M p.id = .bool pb → SlotsDen X M S sv →
        SlotsDen X M r.1.val (insertVals (x.items.dens X M) pb sv).1 ∧
          X.den M r.2.id = .bool (insertVals (x.items.dens X M) pb sv).2
  | _, _, _, [], _ => fun X _ => ⟨rfl, fun M sv pb hpb hS => match sv, hS with | [], _ => ⟨trivial, hpb⟩⟩
  | _, x, p, sl :: S, hS => by
    rw [insertSlots]
    refine .bind (not_keeps _) fun h1 nf hnf => .bind (and_keeps _ _) fun h2 here hhere => .bind (and_keeps _ _)
      fun h3 pf hpf => .bind (insertSlots_keeps _ _ S _) fun h4 r hr => .bind (or_keeps _ _) fun h5 f hf' =>
      .bind (itemsIte_keeps _ _ _) fun h6 ys hys X hX => ?_
    have hr := hr X (by le_chain)
    refine ⟨congrArg (· + 1) hr.1, fun M sv pb hpb hSd => ?_⟩
    match sv, hSd with
    | (b, vs) :: sv, ⟨hf, hy, hSd⟩ =>
      have e1 := hnf X (by le_chain) M
      have e2 := hhere X (by le_chain) M
      have e3 := hpf X (by le_chain) M
      have e4 := hf' X (by le_chain) M
      have e5 := hys X (by le_chain) M
      dsimp only [TmIn.lift_id, ItemsIn.lift] at e1 e2 e3 e4 e5 hr
      rw [hf] at e1 e3 e4; rw [hpb] at e2 e3; rw [e1] at e2; rw [e2] at e4; simp only [e2, hy] at e5
      obtain ⟨r1, r2⟩ := hr.2 M sv (pb && b) e3 hSd
      exact ⟨⟨e4, e5, r1⟩, r2⟩

/-- The slots `U` with the items of each occupied slot of `S` in the first free slot in turn, read again from the
collection after each insertion; the second result is that each found one. -/
def moveAll (d dt : Nat) : {t : TermTable} → SlotsIn t ss → (S : List (Slot ss)) → SlotsValid t S →
    Grown t fun u => SlotsIn u ss × TmIn u .bool
  | _, U, [], _ => (lit true).bind fun h1 c => .pure (U.lift h1, c)
  | _, U, sl :: S, hS =>
    have hS' := slotsValid_cons.1 hS
    (insertSlots ⟨sl.2, hS'.1.2⟩ ⟨sl.1.id, hS'.1.1⟩ U.val U.valid).bind fun h1 r =>
    (slotsTerm d dt r.1).bind fun h2 c =>
    (slotsOf d dt r.1.val.length ss c).bind fun h3 U =>
    (moveAll d dt U S (hS'.2.le (by le_chain))).bind fun h4 q =>
    (not (r.2.lift (by le_chain))).bind fun h5 np =>
    (and np (q.2.lift h5)).bind fun h6 o => .pure (q.1.lift (by le_chain), o)

/-- The slots `S` carried into `n` slots of the collection datatype `d`: padded with free slots holding `dflt` when
they fit, else moved one by one into `n` free slots, with the condition that the occupied ones fit. -/
def resizeSlots (d dt : Nat) (dflt : ItemsIn t ss) (n : Nat) (S : SlotsIn t ss) :
    Grown t fun u => SlotsIn u ss × TmIn u .bool :=
  (lit false).bind fun h1 ff =>
  have hf : (ff.tm, dflt.items).1.Valid _ ∧ (ff.tm, dflt.items).2.Valid _ := ⟨ff.valid, dflt.valid.le h1⟩
  if S.val.length ≤ n then
    (lit true).bind fun h2 tr => .pure (⟨S.val ++ List.replicate (n - S.val.length) (ff.tm, dflt.items),
      slotsValid_append.2 ⟨S.valid.le (h1.trans h2), (slotsValid_replicate hf _).le h2⟩⟩, tr)
  else moveAll d dt ⟨List.replicate n (ff.tm, dflt.items), slotsValid_replicate hf n⟩ S.val (S.valid.le h1)

/-- What `insertVals` leaves waiting, on slots of one width: whether it waits after the last slot is whether none is
free, and one that found a slot adds to the occupied ones. -/
theorem insertVals_true {vs : List Val} (tv : List (Bool × List Val)) :
    ((insertVals vs true tv).2 = false ↔ (occupied tv).length < tv.length) ∧
      ((occupied tv).length < tv.length → (occupied (insertVals vs true tv).1).length = (occupied tv).length + 1) := by
  obtain ⟨hocc, hp⟩ := insertVals_occupied vs true tv
  have hnot : (insertVals vs true tv).2 = false ↔ (occupied tv).length < tv.length := by
    rw [occupied_lt_iff, hp]; simp
  refine ⟨hnot, fun hlt => ?_⟩
  rw [hnot.2 hlt] at hocc
  simp only [and_self, ite_true, List.singleton_append] at hocc
  rw [hocc.length_eq]; rfl

/-- What moving the occupied slots of `S` into `U` claims at `X`: `n` slots that stand for both lists' items where the
condition holds, which is where they fit. -/
def Moved {α : Type} (E : α → List Val → Prop) (X : TermTable) (S U : List (Slot ss)) {u : TermTable}
    (r : SlotsIn u ss × TmIn u .bool) : Prop :=
  (∀ M sv ys tv zs, SlotsDen X M S sv → (∀ p ∈ sv, p.2.length = ss.length) → Holds2 E ys sv →
      SlotsDen X M U tv → (∀ p ∈ tv, p.2.length = ss.length) → Holds2 E zs tv → X.Holds M r.2.tm →
      ∃ tv' zs', SlotsDen X M r.1.val tv' ∧ tv'.length = tv.length ∧ (∀ p ∈ tv', p.2.length = ss.length) ∧
        zs'.Perm (ys ++ zs) ∧ Holds2 E zs' tv') ∧
  ∀ M sv tv, SlotsDen X M S sv → (∀ p ∈ sv, p.2.length = ss.length) → SlotsDen X M U tv →
    (∀ p ∈ tv, p.2.length = ss.length) → (X.Holds M r.2.tm ↔ (occupied sv).length + (occupied tv).length ≤ tv.length)

theorem moveAll_keeps {α : Type} (E : α → List Val → Prop) (d dt : Nat) : {t : TermTable} → (U : SlotsIn t ss) →
    (S : List (Slot ss)) → (hS : SlotsValid t S) → (moveAll d dt U S hS).Keeps fun X r => Moved E X S U.val r
  | _, U, [], _ => .bind (lit_keeps true) fun h1 c hc X hX => by
    refine ⟨fun M sv ys tv zs hS _ hy hT htw hz _ => ?_, fun M sv tv hS _ _ _ => ?_⟩ <;> match sv, hS with | [], _ => ?_
    · obtain rfl : ys = [] := by cases ys <;> simp_all [Holds2, occupied, Forall2]
      exact ⟨tv, zs, hT, rfl, htw, .refl _, hz⟩
    · have := occupied_length_le tv
      exact ⟨fun _ => by simpa [occupied] using this, fun _ => congrArg Val.toBool (hc X hX M)⟩
  | _, U, sl :: S, hS => by
    rw [moveAll]
    refine .bind (insertSlots_keeps _ _ _ _) fun h1 r hr => .bind (slotsTerm_keeps _) fun h2 c hc =>
      .bind (slotsOf_keeps _) fun h3 U2 hU2 => .bind (moveAll_keeps E d dt _ S _) fun h4 q hq =>
      .bind (not_keeps _) fun h5 np hnp => .bind (and_keeps _ _) fun h6 o ho X hX => ?_
    obtain ⟨hl, hr⟩ := hr X (by le_chain)
    have hq := hq X (by le_chain)
    have key : ∀ M b vs tv, X.den M sl.1.id = .bool b → sl.2.dens X M = vs → SlotsDen X M U.val tv →
        vs.length = ss.length → (∀ p ∈ tv, p.2.length = ss.length) →
        (insertVals vs b tv).1.length = tv.length ∧ (∀ p ∈ (insertVals vs b tv).1, p.2.length = ss.length) ∧
        SlotsDen X M U2.val (insertVals vs b tv).1 ∧
        (X.Holds M o.tm ↔ (insertVals vs b tv).2 = false ∧ X.Holds M q.2.tm) := fun M b vs tv hf hx hT hvs htw => by
      obtain ⟨e1, e2⟩ := hr M tv b hf hT
      dsimp only at e1 e2
      rw [hx] at e1 e2
      obtain ⟨hl1, hw1⟩ := insertVals_length vs ss.length hvs b tv htw
      refine ⟨hl1, hw1, (hU2 X (by le_chain)).2 M _ (hc X (by le_chain) M _ e1) (by rw [hl1, ← slotsDen_length hT, hl]) hw1, ?_⟩
      have ho := ho X (by le_chain) M
      rw [hnp X (by le_chain) M, TmIn.lift_id, e2] at ho
      simp only [TermTable.Holds, TmIn.tm, ho, TmIn.lift_id, Val.toBool, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨fun M sv ys tv zs hSd hw hy hT htw hz ho => ?_, fun M sv tv hSd hw hT htw => ?_⟩ <;>
      match sv, hSd with | (b, vs) :: sv, ⟨hf, hx, hSd⟩ => ?_
    all_goals
      have hvs : vs.length = ss.length := hw (b, vs) (by simp)
      have hw' : ∀ p ∈ sv, p.2.length = ss.length := fun q hq => hw q (by simp [hq])
      obtain ⟨hl1, hw1, hT1, hiff⟩ := key M b vs tv hf hx hT hvs htw
    · obtain ⟨hp, hcc⟩ := hiff.1 ho
      cases b with
      | false =>
        simp only [insertVals_false] at hT1 hw1
        exact hq.1 M sv ys tv zs hSd hw' (by simpa [Holds2, occupied] using hy) hT1 hw1 hz hcc
      | true =>
        match ys, hy with
        | [], hy => simp [Holds2, occupied, Forall2] at hy
        | y :: ys', hy =>
          simp only [Holds2, occupied, ite_true, List.filterMap_cons, Forall2] at hy
          obtain ⟨zs1, -, -, hp1, hh1⟩ := insertVals_rel htw hz hvs hy.1 hp
          obtain ⟨tv2, zs2, r1, r2, r3, r4, r5⟩ := hq.1 M sv ys' _ zs1 hSd hw' hy.2 hT1 hw1 hh1 hcc
          exact ⟨tv2, zs2, r1, r2.trans hl1, r3, r4.trans ((List.Perm.append_left ys' hp1).trans List.perm_middle), r5⟩
    · refine hiff.trans ?_
      rw [hq.2 M sv _ hSd hw' hT1 hw1, hl1]
      have hle := occupied_length_le tv
      cases b with
      | false => simp [insertVals_false, occupied]
      | true =>
        obtain ⟨hnot, hfit⟩ := insertVals_true (vs := vs) tv
        have hc : (occupied ((true, vs) :: sv)).length = (occupied sv).length + 1 := by simp [occupied]
        rw [hnot, hc]
        exact ⟨fun ⟨hlt, h⟩ => by rw [hfit hlt] at h; omega, fun h => by
          have hlt : (occupied tv).length < tv.length := by omega
          exact ⟨hlt, by rw [hfit hlt]; omega⟩⟩

/-- What carrying `S` into `n` slots claims at `X`. -/
def Resized {α : Type} (E : α → List Val → Prop) (n : Nat) (X : TermTable) (S : List (Slot ss)) {u : TermTable}
    (r : SlotsIn u ss × TmIn u .bool) : Prop :=
  (∀ M sv ys, SlotsDen X M S sv → (∀ p ∈ sv, p.2.length = ss.length) → Holds2 E ys sv → X.Holds M r.2.tm →
      ∃ sv' ys', SlotsDen X M r.1.val sv' ∧ sv'.length = n ∧ (∀ p ∈ sv', p.2.length = ss.length) ∧ ys'.Perm ys ∧
        Holds2 E ys' sv') ∧
  ∀ M sv, SlotsDen X M S sv → (∀ p ∈ sv, p.2.length = ss.length) → (X.Holds M r.2.tm ↔ (occupied sv).length ≤ n)

theorem resizeSlots_keeps {α : Type} (E : α → List Val → Prop) (d dt : Nat) (dflt : ItemsIn t ss) (n : Nat)
    (S : SlotsIn t ss) : (resizeSlots d dt dflt n S).Keeps fun X r => Resized E n X S.val r := by
  have hfree : ∀ (X : TermTable) M m, ∀ p ∈ List.replicate m (false, dflt.items.dens X M), p.2.length = ss.length := by
    intro X M m p hp
    rw [(List.mem_replicate.1 hp).2, SlotItems.length_dens]
  refine .bind (lit_keeps false) fun h1 ff hff => ?_
  split
  · rename_i hle
    refine .bind (lit_keeps true) fun h2 tr htr X hX => ⟨fun M sv ys hSd hw hy _ => ?_, fun M sv hSd _ => ?_⟩
    · refine ⟨sv ++ List.replicate (n - S.val.length) (false, dflt.items.dens X M), ys,
        slotsDen_append hSd (empty_den (fun M => hff X (by le_chain) M) _ _), ?_, ?_, .refl _, ?_⟩
      · rw [List.length_append, List.length_replicate, ← slotsDen_length hSd]; omega
      · intro p hp
        exact (List.mem_append.1 hp).elim (hw p) (hfree X M _ p)
      · simpa [Holds2, occupied_append, occupied_empty] using hy
    · have := occupied_length_le sv
      rw [← slotsDen_length hSd] at this
      exact ⟨fun _ => by omega, fun _ => congrArg Val.toBool (htr X (by le_chain) M)⟩
  · refine (moveAll_keeps E d dt _ _ _).mono fun X hX h => ⟨fun M sv ys hSd hw hy hc => ?_, fun M sv hSd hw => ?_⟩
    all_goals have he := empty_den (T := X) (M := ‹SolverModel›) (ff := ff.tm) (fun M => hff X ((Grown.le _).trans hX) M) dflt.items n
    · obtain ⟨tv, zs, r1, r2, r3, r4, r5⟩ := h.1 M sv ys _ [] hSd hw hy he (hfree X M n)
        (by simp [Holds2, occupied_empty, Forall2]) hc
      exact ⟨tv, zs, r1, by simpa using r2, r3, by simpa using r4, r5⟩
    · rw [h.2 M sv _ hSd hw he (hfree X M n), occupied_empty]; simp
end G
end Tazuna.Smt
