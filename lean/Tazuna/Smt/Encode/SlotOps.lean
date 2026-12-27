import Tazuna.Smt.SlotBuild

namespace Tazuna.Smt

open Tazuna.Ir (Forall2)


namespace G
variable {ss : List SmtSort} {t : TermTable} {s r : SmtSort} {β : Type}

def countT (S : SlotsIn t ss) (qs : TmsIn .bool t) : Build t (TmIn · .int) :=
  foldSlots (fun f q => (and f q).bind fun _ c => oneIf c) add (int 0) S qs

/-- Each occupied slot's `q` holds. -/
def allSlotT (S : SlotsIn t ss) (qs : TmsIn .bool t) : Build t (TmIn · .bool) :=
  foldSlots (fun f q => (not f).bind fun h nf => or nf (q.lift h)) and (lit true) S qs

def sumSlotT (S : SlotsIn t ss) (qs : TmsIn .int t) : Build t (TmIn · .int) :=
  foldSlots (fun f q => (int 0).bind fun h z => ite (f.lift h) (q.lift h) z) add (int 0) S qs

section
variable {S : SlotsIn t ss}

theorem countT_keeps (qs : TmsIn .bool t) : (countT S qs).Keeps fun X r => ∀ {α : Type} {E : α → List Val → Prop} {P : α → Bool} M sv ys,
    Aligned X M E P S.val qs.val sv ys → X.den M r.id = .int (ys.filter P).length := fun X hX _ E P M sv ys hA =>
  (foldSlots_keeps (E := E) (V := fun y v => v = .bool (P y)) (φ := fun n : Nat => .int n)
    (fun o => .int (if o.any P then 1 else 0)) (fun y n => if P y then n + 1 else n) 0
    (fun f q => .bind (and_keeps f q) fun h c hc X hX M hf => by
      rw [oneIf_keeps c X hX M, hc X ((Build.le _).trans hX) M (q := false) hf (nomatch ·)]; rfl)
    (fun f q => .bind (and_keeps f q) fun h c hc X hX M y hf hq => by
      rw [oneIf_keeps c X hX M, hc X ((Build.le _).trans hX) M hf fun _ => hq]; rfl)
    (fun _ _ X hX M o n ha hb => by
      rw [add_keeps _ _ X hX M, ha, hb]; rcases o with _ | y
      · simp [Val.toInt]
      · cases h : P y <;> simp [Val.toInt, h]; omega)
    (int_keeps 0) S qs X hX M sv ys hA).trans
    (congrArg (fun n : Nat => Val.int n) (by
        clear hA; induction ys with
        | nil => rfl
        | cons y ys ih => simp only [List.foldr_cons, List.filter_cons, ih]; split <;> rfl))

theorem allSlotT_keeps (qs : TmsIn .bool t) : (allSlotT S qs).Keeps fun X r => ∀ {α : Type} {E : α → List Val → Prop} {P : α → Bool} M sv ys,
    Aligned X M E P S.val qs.val sv ys → X.den M r.id = .bool (ys.all P) := fun X hX _ E P M sv ys hA =>
  (foldSlots_keeps (E := E) (one := fun f q => (not f).bind fun h nf => or nf (q.lift h)) (V := fun y v => v = .bool (P y))
    (φ := .bool) (fun o => .bool (o.all P)) (fun y b => P y && b) true
    (fun f q => .bind (not_keeps f) fun h c hc X hX M hf =>
      or_keeps _ _ X hX M (p := true) (q := false) ((hc X ((Build.le _).trans hX) M).trans (by rw [hf]; rfl)) (nomatch ·))
    (fun f q => .bind (not_keeps f) fun h c hc X hX M y hf hq =>
      or_keeps _ _ X hX M (p := false) ((hc X ((Build.le _).trans hX) M).trans (by rw [hf]; rfl)) fun _ => hq)
    (fun _ _ X hX M o n ha hb => (and_keeps _ _ X hX M ha fun _ => hb).trans (by cases o <;> rfl))
    (lit_keeps true) S qs X hX M sv ys hA).trans
    (congrArg _ (by clear hA; induction ys with
        | nil => rfl
        | cons y ys ih => rw [List.foldr_cons, ih, List.all_cons]))

theorem sumSlotT_keeps (qs : TmsIn .int t) : (sumSlotT S qs).Keeps fun X r =>
    ∀ {α : Type} {E : α → List Val → Prop} {g : α → Int} M sv ys,
    AlignedV X M E (fun y v => v = .int (g y)) S.val qs.val sv ys → X.den M r.id = .int (ys.map g).sum := fun X hX _ E g M sv ys hA =>
  (foldSlots_keeps (E := E) (V := fun y v => v = .int (g y)) (φ := .int) (fun o => .int (o.elim 0 g)) (fun y n => g y + n) 0
    (fun f q => .bind (int_keeps 0) fun h z hz X hX M hf => by
      rw [ite_keeps _ _ _ X hX M, hz X ((Build.le _).trans hX) M, TmIn.lift_id, hf]; rfl)
    (fun f q => .bind (int_keeps 0) fun h z hz X hX M y hf hq => by
      rw [ite_keeps _ _ _ X hX M, TmIn.lift_id, TmIn.lift_id, hf, hq]; rfl)
    (fun _ _ X hX M o n ha hb => by rw [add_keeps _ _ X hX M, ha, hb]; cases o <;> simp [Val.toInt])
    (int_keeps 0) S qs X hX M sv ys hA).trans
    (by rw [List.sum, List.foldr_map])
end

theorem allSlotT_holds (S : SlotsIn t ss) (qs : TmsIn .bool t) : (allSlotT S qs).Keeps fun X r => ∀ M,
    X.Holds M r.tm ↔ GuardsHold X M S.val qs.val :=
  (foldT_keeps (V := BothIn (SlotValid) (@Tm.Valid .bool))
    (one := fun x => (not ⟨x.val.1.1.id, x.valid.1.1⟩).bind fun h nf => or nf (TmIn.lift ⟨x.val.2.id, x.valid.2⟩ h))
    (One := fun X M p b => (!(X.den M p.1.1.id).toBool || (X.den M p.2.id).toBool) = b) (Z := fun v b => v.toBool = b)
    (A := fun v b => v.toBool = b) (c := (· && ·)) (k := true)
    (fun x => .bind (not_keeps _) fun h c hc X hX M b hb => by
      rw [← hb, Bool.eq_iff_iff, Bool.or_eq_true, ← toBool_bool (!_), ← hc X ((Build.le _).trans hX) M]
      exact or_holds _ _ X hX M)
    (fun _ _ X hX M b c hb hc => by
      rw [← hb, ← hc, Bool.eq_iff_iff, Bool.and_eq_true]; exact and_holds _ _ X hX M)
    ((lit_keeps true).mono fun _ _ h M => congrArg Val.toBool (h M)) _ (zip_valid S.valid qs.valid)).mono fun X _ h M => by
      refine (iff_of_eq (congrArg (· = true) (h M _ (Ir.forall2_map_right (R := Eq)
        (fun p => !(X.den M p.1.1.id).toBool || (X.den M p.2.id).toBool) (fun _ _ h => h ▸ rfl)
        (Ir.forall2_refl_of fun _ _ => rfl))))).trans ?_
      generalize S.val = S; generalize qs.val = qs
      induction S generalizing qs with
      | nil => simp [GuardsHold, Val.toBool]
      | cons sl S ih => cases qs with
        | nil => simp [GuardsHold, Val.toBool]
        | cons q qs =>
          simp only [List.zip_cons_cons, List.foldr_cons, GuardsHold, List.map_cons, Bool.and_eq_true, ← ih qs]
          refine and_congr ?_ Iff.rfl
          cases (X.den M sl.1.id).toBool <;> cases (X.den M q.id).toBool <;> simp

/-- The slots, occupied where they were and their `q` holds. -/
def filterSlots : {t : TermTable} → (S : List (Slot ss)) → (qs : List (Tm .bool)) → SlotsValid t S → AllIn Tm.Valid t qs →
    Build t (SlotsIn · ss)
  | _, sl :: S, q :: qs, hS, hq =>
    have hS' := AllIn.cons_iff.1 hS
    (and ⟨sl.1.id, hS'.1.1⟩ ⟨q.id, hq q (.head _)⟩).bind fun h1 c =>
    (filterSlots S qs (hS'.2.le h1) (Stays.le (V := AllIn Tm.Valid) (fun q' h => hq q' (.tail _ h)) h1)).bind fun h2 r =>
    .pure ⟨(c.tm, sl.2) :: r.val, AllIn.cons_iff.2 ⟨⟨c.valid.le h2, hS'.1.2.le (by le_chain)⟩, r.valid⟩⟩
  | _, [], _, _, _ | _, _ :: _, [], _, _ => .pure ⟨[], AllIn.nil⟩

theorem filterSlots_keeps : {t : TermTable} → (S : List (Slot ss)) →
    (qs : List (Tm .bool)) → (hS : SlotsValid t S) → (hq : AllIn Tm.Valid t qs) → (filterSlots S qs hS hq).Keeps fun X r => (qs.length = S.length → r.val.length = S.length) ∧
      ∀ {α : Type} {E : α → List Val → Prop} {P : α → Bool} M sv ys,
      Aligned X M E P S qs sv ys → ∃ sv', SlotsDen X M r.val sv' ∧ Holds2 E (ys.filter P) sv' ∧ sv'.map (·.2) = sv.map (·.2)
  | _, sl :: S, q :: qs, hS, hq => by
    rw [filterSlots]
    refine .bind (and_keeps _ _) fun h1 c hc => .bind (filterSlots_keeps S qs _ _) fun h2 r hr X hX => ?_
    replace hX := (Build.le _).trans hX
    refine ⟨fun h => congrArg (· + 1) ((hr X hX).1 (by simpa using h)), fun {α E P} M sv ys hA => ?_⟩
    have ec := @hc X (by le_chain) M
    match sv, ys, hA with
    | (false, vs) :: sv, ys, ⟨hf, hx, hA⟩ =>
      obtain ⟨sv', h1', h2', h3'⟩ := (hr X hX).2 M sv ys hA
      exact ⟨(false, vs) :: sv', ⟨ec (q := false) hf (nomatch ·), hx, h1'⟩, by simpa [Holds2, occupied] using h2', by simp [h3']⟩
    | (true, vs) :: sv, y :: ys, ⟨hf, hx, he, hqy, hA⟩ =>
      obtain ⟨sv', h1', h2', h3'⟩ := (hr X hX).2 M sv ys hA
      refine ⟨(P y, vs) :: sv', ⟨ec hf fun _ => hqy, hx, h1'⟩, ?_, by simp [h3']⟩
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
    Build t fun u => SlotsIn u ss × TmIn u .bool
  | _, _, p, [], _ => .pure (⟨[], AllIn.nil⟩, p)
  | _, x, p, sl :: S, hS =>
    have hS' := AllIn.cons_iff.1 hS
    (not ⟨sl.1.id, hS'.1.1⟩).bind fun h1 nf =>
    (and (p.lift h1) nf).bind fun h2 here =>
    (and (p.lift (by le_chain)) ⟨sl.1.id, hS'.1.1.le (by le_chain)⟩).bind fun h3 pf =>
    (insertSlots (x.lift (by le_chain)) pf S (hS'.2.le (by le_chain))).bind fun h4 r =>
    (or ⟨sl.1.id, hS'.1.1.le (by le_chain)⟩ (here.lift (by le_chain))).bind fun h5 f =>
    (itemsIte (here.lift (by le_chain)) (x.lift (by le_chain)) ⟨sl.2, hS'.1.2.le (by le_chain)⟩).bind fun h6 ys =>
    .pure (⟨(f.tm, ys.val) :: r.1.val, AllIn.cons_iff.2 ⟨⟨f.valid.le h6, ys.valid⟩, r.1.valid.le (by le_chain)⟩⟩,
      r.2.lift (by le_chain))

theorem insertSlots_keeps : {t : TermTable} → (x : ItemsIn t ss) → (p : TmIn t .bool) → (S : List (Slot ss)) →
    (hS : SlotsValid t S) → (insertSlots x p S hS).Keeps fun X r => r.1.val.length = S.length ∧
      ∀ M sv pb, X.den M p.id = .bool pb → SlotsDen X M S sv →
        SlotsDen X M r.1.val (insertVals (x.val.dens X M) pb sv).1 ∧
          X.den M r.2.id = .bool (insertVals (x.val.dens X M) pb sv).2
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
      rw [hf] at e1
      have e2 := hhere X (by le_chain) M hpb fun _ => e1
      have e3 := hpf X (by le_chain) M hpb fun _ => hf
      have e4 := hf' X (by le_chain) M hf fun _ => e2
      have e5 := hys X (by le_chain) M
      dsimp only [TmIn.lift_id, In.lift] at e1 e2 e3 e4 e5 hr
      simp only [e2, hy] at e5
      obtain ⟨r1, r2⟩ := hr.2 M sv (pb && b) e3 hSd
      exact ⟨⟨e4, e5, r1⟩, r2⟩

/-- The slots `U` with the items of each occupied slot of `S` in the first free slot in turn, read again from the
collection after each insertion; the second result is that each found one. -/
def moveAll (d dt : Nat) : {t : TermTable} → SlotsIn t ss → (S : List (Slot ss)) → SlotsValid t S →
    Build t fun u => SlotsIn u ss × TmIn u .bool
  | _, U, [], _ => (lit true).bind fun h1 c => .pure (U.lift h1, c)
  | _, U, sl :: S, hS =>
    have hS' := AllIn.cons_iff.1 hS
    (insertSlots ⟨sl.2, hS'.1.2⟩ ⟨sl.1.id, hS'.1.1⟩ U.val U.valid).bind fun h1 r =>
    (slotsTerm d dt r.1).bind fun h2 c =>
    (slotsOf d dt r.1.val.length ss c).bind fun h3 U =>
    (moveAll d dt U S (hS'.2.le (by le_chain))).bind fun h4 q =>
    (not (r.2.lift (by le_chain))).bind fun h5 np =>
    (and np (q.2.lift h5)).bind fun h6 o => .pure (q.1.lift (by le_chain), o)

/-- The slots `S` carried into `n` slots of the collection datatype `d`: padded with free slots holding `dflt` when
they fit, else moved one by one into `n` free slots, with the condition that the occupied ones fit. -/
def resizeSlots (d dt : Nat) (dflt : ItemsIn t ss) (n : Nat) (S : SlotsIn t ss) :
    Build t fun u => SlotsIn u ss × TmIn u .bool :=
  (lit false).bind fun h1 ff =>
  have hf : (ff.tm, dflt.val).1.Valid _ ∧ (ff.tm, dflt.val).2.Valid _ := ⟨ff.valid, dflt.valid.le h1⟩
  if S.val.length ≤ n then
    (lit true).bind fun h2 tr => .pure (⟨S.val ++ List.replicate (n - S.val.length) (ff.tm, dflt.val),
      AllIn.append_iff.2 ⟨S.valid.le (by le_chain), (slotsValid_replicate hf _).le h2⟩⟩, tr)
  else moveAll d dt ⟨List.replicate n (ff.tm, dflt.val), slotsValid_replicate hf n⟩ S.val (S.valid.le h1)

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
      .bind (not_holds _) fun h5 np hnp => .bind (and_holds _ _) fun h6 o ho X hX => ?_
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
      rw [ho X (by le_chain) M]
      refine and_congr ((hnp X (by le_chain) M).trans ?_) .rfl
      simp only [TermTable.Holds, TmIn.tm, TmIn.lift_id, e2, Val.toBool, Bool.not_eq_true]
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
  have hfree : ∀ (X : TermTable) M m, ∀ p ∈ List.replicate m (false, dflt.val.dens X M), p.2.length = ss.length := by
    intro X M m p hp
    rw [(List.mem_replicate.1 hp).2, SlotItems.length_dens]
  refine .bind (lit_keeps false) fun h1 ff hff => ?_
  split
  · rename_i hle
    refine .bind (lit_keeps true) fun h2 tr htr X hX => ⟨fun M sv ys hSd hw hy _ => ?_, fun M sv hSd _ => ?_⟩
    · refine ⟨sv ++ List.replicate (n - S.val.length) (false, dflt.val.dens X M), ys,
        slotsDen_append hSd (empty_den (fun M => hff X (by le_chain) M) _ _), ?_, ?_, .refl _, ?_⟩
      · rw [List.length_append, List.length_replicate, ← slotsDen_length hSd]; omega
      · intro p hp
        exact (List.mem_append.1 hp).elim (hw p) (hfree X M _ p)
      · simpa [Holds2, occupied_append, occupied_empty] using hy
    · have := occupied_length_le sv
      rw [← slotsDen_length hSd] at this
      exact ⟨fun _ => by omega, fun _ => congrArg Val.toBool (htr X (by le_chain) M)⟩
  · refine (moveAll_keeps E d dt _ _ _).mono fun X hX h => ⟨fun M sv ys hSd hw hy hc => ?_, fun M sv hSd hw => ?_⟩
    all_goals have he := empty_den (T := X) (M := ‹SolverModel›) (ff := ff.tm) (fun M => hff X ((Build.le _).trans hX) M) dflt.val n
    · obtain ⟨tv, zs, r1, r2, r3, r4, r5⟩ := h.1 M sv ys _ [] hSd hw hy he (hfree X M n)
        (by simp [Holds2, occupied_empty, Forall2]) hc
      exact ⟨tv, zs, r1, by simpa using r2, r3, by simpa using r4, r5⟩
    · rw [h.2 M sv _ hSd hw he (hfree X M n), occupied_empty]; simp
end G
end Tazuna.Smt
