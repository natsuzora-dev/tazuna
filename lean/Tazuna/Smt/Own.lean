import Tazuna.Smt.MachineStarts

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

def isOwnT {L : Layout} {e : Ty} (K : RequestKeys L e) (t : Term (L.sort (.dsl .request [e]))) : Term .bool :=
  anyT ((List.range K.owns.length).map fun k => .is K.d (K.externals.length + k) (t.cast (by rw [K.hd])))

structure OwnSlot (L : Layout) (e : Ty) where
  flag : Term .bool
  place : Term .int
  request : Term (L.sort (.dsl .request [e]))

def OwnSlot.slot {L : Layout} {e : Ty} (s : OwnSlot L e) : Slot [.int, L.sort (.dsl .request [e])] := (s.flag, s.place, s.request, ())

def gateOwns {L : Layout} {e : Ty} (f : Term .bool) (S : List (OwnSlot L e)) : List (OwnSlot L e) :=
  S.map fun s => { s with flag := Term.share (.and f s.flag) }

def ownSlots {L : Layout} {e : Ty} : List (Slot [L.sort (.dsl .request [e])]) → Term .int → List (OwnSlot L e) × Term .int
  | [], q => ([], q)
  | (f, x, ()) :: S, q =>
    let rest := ownSlots S (Term.share (.add q (.ite f (.int 1) (.int 0))))
    (⟨f, q, x⟩ :: rest.1, rest.2)

def gateOwn {L : Layout} {e : Ty} (K : RequestKeys L e) (own : Bool) (S : List (Slot [L.sort (.dsl .request [e])])) :
    List (Slot [L.sort (.dsl .request [e])]) :=
  S.map fun (f, x, ()) => let o := isOwnT K x; (Term.share (.and f (if own then o else .not o)), x, ())

def splitItems {L : Layout} {e : Ty} (K : RequestKeys L e) (S : List (Slot [L.sort (.dsl .request [e])])) :
    List (Slot [L.sort (.dsl .request [e])]) × List (Slot [L.sort (.dsl .request [e])]) :=
  if K.owns.isEmpty then (S, []) else (gateOwn K false S, gateOwn K true S)

def queueAt {L : Layout} {e : Ty} (dflt : Term (L.sort (.dsl .request [e]))) (S : List (OwnSlot L e)) (k : Int) :
    Term .bool × Term (L.sort (.dsl .request [e])) :=
  (anyT (S.map fun s => .and s.flag (.eq s.place (.int k))),
    Term.pickT dflt (S.map fun s => (s.flag, .eq s.place (.int k), s.request)))

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

def EOwn (L : Layout) (e : Ty) : RequestV T e × Nat → List Val → Prop :=
  fun x vs => ∃ zx, vs = [.int (x.2 : Int), zx] ∧ RelV L (.dsl .request [e]) x.1 zx

def OwnAt (M : SolverModel) (L : Layout) (S : List (OwnSlot L e)) (xs : List (RequestV T e × Nat)) : Prop :=
  ∃ sv zs, SlotsDen M (S.map OwnSlot.slot) sv ∧ (∀ p ∈ sv, p.2.length = 2) ∧ Holds2 (EOwn L e) zs sv ∧ zs.Perm xs

theorem ownAt_perm {S : List (OwnSlot L e)} {xs xs' : List (RequestV T e × Nat)} (h : OwnAt M L S xs) (hp : xs.Perm xs') :
    OwnAt M L S xs' := by
  obtain ⟨sv, zs, hS, hw, hh, hz⟩ := h
  exact ⟨sv, zs, hS, hw, hh, hz.trans hp⟩

theorem ownAt_append {S S' : List (OwnSlot L e)} {xs xs' : List (RequestV T e × Nat)} (h : OwnAt M L S xs)
    (h' : OwnAt M L S' xs') : OwnAt M L (S ++ S') (xs ++ xs') := by
  obtain ⟨sv, zs, hS, hw, hh, hp⟩ := h
  obtain ⟨sv', zs', hS', hw', hh', hp'⟩ := h'
  refine ⟨sv ++ sv', zs ++ zs', by rw [List.map_append]; exact slotsDen_append hS hS', ?_, ?_, hp.append hp'⟩
  · intro p hp; rcases List.mem_append.1 hp with hp | hp
    · exact hw p hp
    · exact hw' p hp
  · unfold Holds2 at *; rw [occupied_append]; exact forall2_append hh hh'

theorem ownAt_coded {S : List (OwnSlot L e)} {os : List (RequestV T e)} {q0 : Nat} (h : OwnAt M L S (os.zipIdx q0)) :
    ∀ y ∈ os, ∃ z, RelV L (.dsl .request [e]) y z := by
  intro y hy
  obtain ⟨sv, zs, -, -, hh, hp⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have hm : (os[i], q0 + i) ∈ zs := hp.symm.mem_iff.1 (List.mem_iff_getElem.2 ⟨i, by simpa using hi,
    by simp [List.getElem_zipIdx]⟩)
  obtain ⟨vs, -, zx, -, hz⟩ := forall2_mem_left hh _ hm
  exact ⟨zx, hz⟩

theorem isOwn_den (K : RequestKeys L e) {dE nE : Nat} (hE : L.find? (.dsl .request [e]) = some (dE, nE)) {x : RequestV T e}
    {t : Term (L.sort (.dsl .request [e]))} (h : RelV L (.dsl .request [e]) x (t.denote M)) :
    (isOwnT K t).denote M = .bool (!x.isExternal) := by
  obtain ⟨_, rfl, _, rfl, _, rfl⟩ := K
  obtain ⟨d, n, hd, h⟩ : RequestRel L x (t.denote M) := (RelWith_dsl L).1 h
  obtain rfl : dE = d := find_det hE hd
  rw [isOwnT, anyT_denote]
  simp only [List.any_map, Function.comp_def]
  cases x with
  | external =>
    obtain ⟨k, key, vals, hk, hz, -⟩ := h
    have hlt : k < (L.externalsOf e).length := (List.getElem?_eq_some_iff.1 hk).1
    simp only [Term.denote, Term.denote_cast, hz, Val.toBool, RequestV.isExternal, Bool.not_true, Layout.dtOf_eq hE]
    congr 1
    rw [List.any_eq_false]
    intro j _
    simp only [beq_self_eq_true, Bool.true_and, beq_iff_eq]
    omega
  | own =>
    obtain ⟨k, key, vals, hk, hz, -⟩ := h
    have hlt : k < (L.ownsOf e).length := (List.getElem?_eq_some_iff.1 hk).1
    simp only [Term.denote, Term.denote_cast, hz, Val.toBool, RequestV.isExternal, Bool.not_false, Layout.dtOf_eq hE]
    congr 1
    rw [List.any_eq_true]
    exact ⟨k, List.mem_range.2 hlt, by simp⟩

theorem external_of_rel (ho : L.ownsOf e = []) {x : RequestV T e} {z : Val} (h : RelV L (.dsl .request [e]) x z) :
    x.isExternal = true := by
  cases x with
  | external => rfl
  | own o =>
    have h : RequestRel L (RequestV.own o) z := (RelWith_dsl L).1 h
    obtain ⟨d, n, hd, k, key, vals, hk, -, -⟩ := h
    rw [ho] at hk; cases hk


theorem gateOwn_rel (K : RequestKeys L e) {dE nE : Nat} (hE : L.find? (.dsl .request [e]) = some (dE, nE)) (own : Bool) :
    (S : List (Slot [L.sort (.dsl .request [e])])) → (sv : List (Bool × List Val)) → (reqs : List (RequestV T e)) →
    SlotsDen M S sv → Holds2 (EBag L (.dsl .request [e])) reqs sv →
    ∃ sv', SlotsDen M (gateOwn K own S) sv' ∧
      Holds2 (EBag L (.dsl .request [e])) (reqs.filter fun x => own == !x.isExternal) sv'
  | [], [], reqs, _, hh => by
    cases reqs with
    | nil => exact ⟨[], trivial, trivial⟩
    | cons _ _ => exact hh.elim
  | (f, t, ()) :: S, (b, vs) :: sv, reqs, ⟨hf, hx, hS⟩, hh => by
    cases b with
    | false =>
      obtain ⟨sv', h1, h2⟩ := gateOwn_rel K hE own S sv reqs hS (by simpa [Holds2, occupied] using hh)
      refine ⟨(false, vs) :: sv', ⟨by simp [Term.denote, hf, Val.toBool], hx, h1⟩, by simpa [Holds2, occupied] using h2⟩
    | true =>
      match reqs, hh with
      | x :: reqs, ⟨⟨z, hz, hxz⟩, hh⟩ =>
        obtain ⟨sv', h1, h2⟩ := gateOwn_rel K hE own S sv reqs hS hh
        rw [hz] at hx
        have ht : t.denote M = z := by simpa [Term.denotes] using hx
        have ho := isOwn_den (M := M) K hE (t := t) (by rw [ht]; exact hxz)
        refine ⟨(own == !x.isExternal, [z]) :: sv', ⟨?_, by simp [ht], h1⟩, ?_⟩
        · cases own <;> simp [Term.denote, hf, ho, Val.toBool]
        · cases hp : (own == !x.isExternal)
          · have hfl : (x :: reqs).filter (fun x => own == !x.isExternal) = reqs.filter (fun x => own == !x.isExternal) :=
              List.filter_cons_of_neg (by simp [hp])
            show Forall2 _ ((x :: reqs).filter (fun x => own == !x.isExternal)) _
            rw [hfl]
            exact h2
          · have hfl : (x :: reqs).filter (fun x => own == !x.isExternal) =
                x :: reqs.filter (fun x => own == !x.isExternal) := List.filter_cons_of_pos (by simp [hp])
            show Forall2 _ ((x :: reqs).filter (fun x => own == !x.isExternal)) _
            rw [hfl]
            exact ⟨⟨z, rfl, hxz⟩, h2⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim

theorem ownSlots_at : (S : List (Slot [L.sort (.dsl .request [e])])) → (sv : List (Bool × List Val)) →
    (os : List (RequestV T e)) → SlotsDen M S sv →
    Holds2 (EBag L (.dsl .request [e])) os sv → {q : Term .int} → {q0 : Nat} → q.denote M = .int q0 →
    (ownSlots S q).2.denote M = .int ((q0 + os.length : Nat) : Int) ∧ OwnAt M L (ownSlots S q).1 (os.zipIdx q0)
  | [], [], os, _, hh, q, q0, hq => by
    cases os with
    | nil => exact ⟨by simpa [ownSlots] using hq, ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], by simp⟩⟩
    | cons _ _ => exact hh.elim
  | (f, t, ()) :: S, (b, vs) :: sv, os, ⟨hf, hx, hS⟩, hh, q, q0, hq => by
    have hl : ([q.denote M, t.denote M]).length = 2 := rfl
    cases b with
    | false =>
      have hq' : (Term.share (.add q (.ite f (.int 1) (.int 0)))).denote M = .int q0 := by
        simp [Term.denote_share, Term.denote, hq, hf, Val.toInt, Val.toBool]
      obtain ⟨h1, sv', zs, hS', hw, hh', hp⟩ := ownSlots_at S sv os hS (by simpa [Holds2, occupied] using hh) hq'
      refine ⟨h1, (false, _) :: sv', zs, ⟨hf, rfl, hS'⟩, ?_, by simpa [Holds2, occupied] using hh', hp⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hl, hw⟩
    | true =>
      match os, hh with
      | x :: os, ⟨⟨z, hz, hxz⟩, hh⟩ =>
        have hq' : (Term.share (.add q (.ite f (.int 1) (.int 0)))).denote M = .int ((q0 + 1 : Nat) : Int) := by
          simp [Term.denote_share, Term.denote, hq, hf, Val.toInt, Val.toBool]
        obtain ⟨h1, sv', zs, hS', hw, hh', hp⟩ := ownSlots_at S sv os hS hh hq'
        rw [hz] at hx
        have ht : t.denote M = z := by simpa [Term.denotes] using hx
        refine ⟨by show (ownSlots S _).2.denote M = _; rw [h1]; simp; omega, (true, _) :: sv', (x, q0) :: zs,
          ⟨hf, rfl, hS'⟩, ?_, ⟨⟨z, by simp [hq, ht], hxz⟩, hh'⟩, ?_⟩
        · simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨hl, hw⟩
        · simp only [List.zipIdx_cons]
          exact hp.cons _
  | [], _ :: _, _, h, _, _, _, _ | _ :: _, [], _, h, _, _, _, _ => h.elim

theorem queueAt_slots (dflt : Term (L.sort (.dsl .request [e]))) {k : Term .int} {K : Int} (hk : k.denote M = .int K) :
    (S : List (OwnSlot L e)) → (sv : List (Bool × List Val)) → (zs : List (RequestV T e × Nat)) →
    SlotsDen M (S.map OwnSlot.slot) sv → Holds2 (EOwn L e) zs sv →
    ((S.map fun s => Term.and s.flag (.eq s.place k)).any fun t => (t.denote M).toBool) =
        (zs.any fun z => (z.2 : Int) == K) ∧
      ∀ z, zs.find? (fun z => (z.2 : Int) == K) = some z →
        RelV L (.dsl .request [e]) z.1 ((Term.pickT dflt (S.map fun s => (s.flag, .eq s.place k, s.request))).denote M)
  | [], [], zs, _, hh => by
    cases zs with
    | nil => exact ⟨rfl, fun z h => by simp at h⟩
    | cons _ _ => exact hh.elim
  | ⟨f, a, c⟩ :: S, (b, vs) :: sv, zs, ⟨hf, hx, hS⟩, hh => by
    change f.denote M = .bool b at hf
    change [a.denote M, c.denote M] = vs at hx
    have hand : ∀ h : Term .bool, (Term.and f h).denote M = .bool (b && (h.denote M).toBool) := fun h => by
      show Val.bool ((f.denote M).toBool && (h.denote M).toBool) = _
      rw [hf]; rfl
    have hpick : ∀ h d rest, (Term.pickT dflt ((f, h, d) :: rest)).denote M =
        if b && (h.denote M).toBool then d.denote M else (Term.pickT dflt rest).denote M := fun h d rest => by
      show (if ((Term.and f h).denote M).toBool then _ else _) = _
      rw [hand]; rfl
    cases b with
    | false =>
      obtain ⟨h1, h2⟩ := queueAt_slots dflt hk S sv zs hS (by simpa [Holds2, occupied] using hh)
      refine ⟨?_, fun z hz => ?_⟩
      · simp only [List.map_cons, List.any_cons, hand, Val.toBool, Bool.false_and, Bool.false_or]
        exact h1
      · simp only [List.map_cons, hpick, Bool.false_and]
        exact h2 z hz
    | true =>
      match zs, hh with
      | z :: zs, ⟨⟨zx, hz, hzx⟩, hh⟩ =>
        obtain ⟨h1, h2⟩ := queueAt_slots dflt hk S sv zs hS hh
        rw [← hx] at hz
        simp only [List.cons.injEq, and_true] at hz
        obtain ⟨ha, hc⟩ := hz
        have hhit : (Term.eq a k).denote M = .bool ((z.2 : Int) == K) := by
          show Val.bool (a.denote M == k.denote M) = _
          rw [ha, hk]; rfl
        refine ⟨?_, fun z' hz' => ?_⟩
        · have hhit' : (Term.eq a k).denote M = .bool ((z.2 : Int) == K) := hhit
          simp only [List.map_cons, List.any_cons, hand, hhit', Val.toBool, Bool.true_and]
          congr 1
        · simp only [List.map_cons, hpick, hhit, Val.toBool, Bool.true_and]
          cases hq : ((z.2 : Int) == K)
          · simp only [List.find?_cons, hq] at hz'
            exact h2 z' hz'
          · simp only [List.find?_cons, hq, Option.some.injEq] at hz'
            subst hz'
            simp only [ite_true, hc]
            exact hzx
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim

theorem queueAt_at (dflt : Term (L.sort (.dsl .request [e]))) {S : List (OwnSlot L e)} {os : List (RequestV T e)} {q0 : Nat} (h : OwnAt M L S (os.zipIdx q0))
    {k : Int} (i : Nat) (hk : k = ((q0 + i : Nat) : Int)) :
    (queueAt dflt S k).1.denote M = .bool (decide (i < os.length)) ∧
      ∀ hi : i < os.length, RelV L (.dsl .request [e]) os[i] ((queueAt dflt S k).2.denote M) := by
  obtain ⟨sv, zs, hS, -, hh, hp⟩ := h
  obtain ⟨h1, h2⟩ := queueAt_slots dflt (k := .int k) (K := ((q0 + i : Nat) : Int)) (by simp [Term.denote, hk]) S sv zs hS hh
  have h1' : (queueAt dflt S k).1.denote M = .bool (zs.any fun z => (z.2 : Int) == ((q0 + i : Nat) : Int)) := by
    rw [← h1]; exact anyT_denote _
  have hplace : ∀ z ∈ zs, (z.2 : Int) = ((q0 + i : Nat) : Int) → ∃ hi : i < os.length, z = (os[i], q0 + i) := by
    intro z hz he
    have hm := hp.mem_iff.1 hz
    obtain ⟨x, j⟩ := z
    have he' : j = q0 + i := by exact_mod_cast he
    subst he'
    obtain ⟨-, hlt, hx⟩ := List.mem_zipIdx hm
    refine ⟨by omega, ?_⟩
    rw [hx]
    simp
  refine ⟨?_, fun hi => ?_⟩
  · rw [h1']
    congr 1
    by_cases hi : i < os.length
    · rw [decide_eq_true hi, List.any_eq_true]
      refine ⟨(os[i], q0 + i), hp.symm.mem_iff.1 ?_, by simp⟩
      exact List.mk_mem_zipIdx_iff_le_and_getElem?_sub.2 ⟨by omega, by simp [List.getElem?_eq_getElem hi]⟩
    · rw [decide_eq_false hi, List.any_eq_false]
      intro z hz he
      obtain ⟨hi', -⟩ := hplace z hz (by simpa using he)
      exact hi hi'
  · have hin : (os[i], q0 + i) ∈ zs := hp.symm.mem_iff.1
      (List.mk_mem_zipIdx_iff_le_and_getElem?_sub.2 ⟨by omega, by simp [List.getElem?_eq_getElem hi]⟩)
    obtain ⟨z, hz⟩ : ∃ z, zs.find? (fun z => (z.2 : Int) == ((q0 + i : Nat) : Int)) = some z :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hin, by simp⟩)
    obtain ⟨_, hzeq⟩ := hplace z (List.mem_of_find?_eq_some hz) (by simpa using List.find?_some hz)
    have := h2 z hz
    rw [hzeq] at this
    exact this

abbrev OwnRel (M : SolverModel) (L : Layout) (S : List (OwnSlot L e)) (os : List (OwnRequestV T e)) (q0 : Nat) : Prop :=
  OwnAt M L S ((os.map RequestV.own).zipIdx q0)

theorem ownRel_coded {S : List (OwnSlot L e)} {os : List (OwnRequestV T e)} {q0 : Nat} (h : OwnRel M L S os q0) :
    ∀ y ∈ os, ∃ z, RelV L (.dsl .request [e]) (RequestV.own y) z :=
  fun _ hy => ownAt_coded h _ (List.mem_map_of_mem hy)

theorem ownRel_nil (q0 : Nat) : OwnRel M L [] ([] : List (OwnRequestV T e)) q0 :=
  ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], by simp⟩

theorem ownRel_append {S S' : List (OwnSlot L e)} {os os' : List (OwnRequestV T e)} {q0 : Nat} (h : OwnRel M L S os q0)
    (h' : OwnRel M L S' os' (q0 + os.length)) : OwnRel M L (S ++ S') (os ++ os') q0 := by
  unfold OwnRel; rw [List.map_append, List.zipIdx_append]; exact ownAt_append h (by simpa using h')

theorem ownSlots_rel (S : List (Slot [L.sort (.dsl .request [e])])) (sv : List (Bool × List Val))
    (os : List (OwnRequestV T e)) (hS : SlotsDen M S sv)
    (hh : Holds2 (EBag L (.dsl .request [e])) (os.map RequestV.own) sv) {q : Term .int} {q0 : Nat}
    (hq : q.denote M = .int q0) :
    (ownSlots S q).2.denote M = .int ((q0 + os.length : Nat) : Int) ∧ OwnRel M L (ownSlots S q).1 os q0 := by
  obtain ⟨h1, h2⟩ := ownSlots_at S sv _ hS hh hq
  exact ⟨by rw [h1]; congr 3; exact List.length_map (as := os) RequestV.own, h2⟩

theorem queueAt_rel (dflt : Term (L.sort (.dsl .request [e]))) {S : List (OwnSlot L e)} {os : List (OwnRequestV T e)} {q0 : Nat} (h : OwnRel M L S os q0)
    {k : Int} (i : Nat) (hk : k = ((q0 + i : Nat) : Int)) :
    (queueAt dflt S k).1.denote M = .bool (decide (i < os.length)) ∧
      ∀ hi : i < os.length, RelV L (.dsl .request [e]) (RequestV.own os[i]) ((queueAt dflt S k).2.denote M) := by
  obtain ⟨h1, h2⟩ := queueAt_at dflt h i hk
  rw [List.length_map] at h1
  refine ⟨h1, fun hi => ?_⟩
  have h3 := h2 (by rw [List.length_map]; exact hi)
  rwa [List.getElem_map] at h3

end

end Tazuna.Smt
