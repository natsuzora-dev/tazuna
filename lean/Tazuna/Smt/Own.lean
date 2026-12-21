import Tazuna.Smt.MachineStarts

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

def isOwnT {L : Layout} {e : Ty} (K : RequestKeys L e) (t : Tm (L.sort (.dsl .request [e]))) : B (Tm .bool) := do
  B.anyT (← (List.range K.owns.length).mapM fun k => B.is K.d (K.externals.length + k) (t.cast (by rw [K.hd])))

structure OwnSlot (L : Layout) (e : Ty) where
  flag : Tm .bool
  place : Tm .int
  request : Tm (L.sort (.dsl .request [e]))

def OwnSlot.slot {L : Layout} {e : Ty} (s : OwnSlot L e) : Slot [.int, L.sort (.dsl .request [e])] := (s.flag, s.place, s.request, ())

/-- Own requests' slots whose terms are in `u`: the plain slots with one proof. -/
structure OwnsIn (L : Layout) (e : Ty) (u : TermTable) where
  val : List (OwnSlot L e)
  valid : SlotsValid u (val.map OwnSlot.slot)

def gateOwns {L : Layout} {e : Ty} (f : Tm .bool) (S : List (OwnSlot L e)) : B (List (OwnSlot L e)) :=
  S.mapM fun s => do pure { s with flag := ← B.and f s.flag }

def ownSlots {L : Layout} {e : Ty} : List (Slot [L.sort (.dsl .request [e])]) → Tm .int → B (List (OwnSlot L e) × Tm .int)
  | [], q => pure ([], q)
  | (f, x, ()) :: S, q => do
    let q' ← B.add q (← B.ite f (← B.int 1) (← B.int 0))
    let rest ← ownSlots S q'
    pure (⟨f, q, x⟩ :: rest.1, rest.2)

def gateOwn {L : Layout} {e : Ty} (K : RequestKeys L e) (own : Bool) (S : List (Slot [L.sort (.dsl .request [e])])) :
    B (List (Slot [L.sort (.dsl .request [e])])) :=
  S.mapM fun (f, x, ()) => do
    let o ← isOwnT K x
    pure (← B.and f (← if own then pure o else B.not o), x, ())

def splitItems {L : Layout} {e : Ty} (K : RequestKeys L e) (S : List (Slot [L.sort (.dsl .request [e])])) :
    B (List (Slot [L.sort (.dsl .request [e])]) × List (Slot [L.sort (.dsl .request [e])])) :=
  if K.owns.isEmpty then pure (S, []) else do pure (← gateOwn K false S, ← gateOwn K true S)

def queueAt {L : Layout} {e : Ty} (dflt : Tm (L.sort (.dsl .request [e]))) (S : List (OwnSlot L e)) (k : Int) :
    B (Tm .bool × Tm (L.sort (.dsl .request [e]))) := do
  let kt ← B.int k
  let hs ← S.mapM fun s => do pure (s.flag, ← B.eq s.place kt, s.request)
  pure (← B.anyT (← hs.mapM fun (f, h, _) => B.and f h), ← pickT dflt hs)

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

def EOwn (L : Layout) (e : Ty) : RequestV T e × Nat → List Val → Prop :=
  fun x vs => ∃ zx, vs = [.int (x.2 : Int), zx] ∧ RelV L (.dsl .request [e]) x.1 zx

/-- The own requests `xs`, each with its queue place, are those of the slots `S` in `X`. -/
def OwnAt (X : TermTable) (M : SolverModel) (L : Layout) (S : List (OwnSlot L e)) (xs : List (RequestV T e × Nat)) :
    Prop :=
  ∃ sv zs, SlotsDen X M (S.map OwnSlot.slot) sv ∧ (∀ p ∈ sv, p.2.length = 2) ∧ Holds2 (EOwn L e) zs sv ∧ zs.Perm xs

section
variable {X : TermTable}

theorem ownAt_perm {S : List (OwnSlot L e)} {xs xs' : List (RequestV T e × Nat)} (h : OwnAt X M L S xs)
    (hp : xs.Perm xs') : OwnAt X M L S xs' := by
  obtain ⟨sv, zs, hS, hw, hh, hz⟩ := h
  exact ⟨sv, zs, hS, hw, hh, hz.trans hp⟩

theorem ownAt_append {S S' : List (OwnSlot L e)} {xs xs' : List (RequestV T e × Nat)} (h : OwnAt X M L S xs)
    (h' : OwnAt X M L S' xs') : OwnAt X M L (S ++ S') (xs ++ xs') := by
  obtain ⟨sv, zs, hS, hw, hh, hp⟩ := h
  obtain ⟨sv', zs', hS', hw', hh', hp'⟩ := h'
  refine ⟨sv ++ sv', zs ++ zs', by rw [List.map_append]; exact slotsDen_append hS hS', ?_, ?_, hp.append hp'⟩
  · intro p hp; rcases List.mem_append.1 hp with hp | hp
    · exact hw p hp
    · exact hw' p hp
  · unfold Holds2 at *; rw [occupied_append]; exact forall2_append hh hh'

theorem ownAt_coded {S : List (OwnSlot L e)} {os : List (RequestV T e)} {q0 : Nat} (h : OwnAt X M L S (os.zipIdx q0)) :
    ∀ y ∈ os, ∃ z, RelV L (.dsl .request [e]) y z := by
  intro y hy
  obtain ⟨sv, zs, -, -, hh, hp⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have hm : (os[i], q0 + i) ∈ zs := hp.symm.mem_iff.1 (List.mem_iff_getElem.2 ⟨i, by simpa using hi,
    by simp [List.getElem_zipIdx]⟩)
  obtain ⟨vs, -, zx, -, hz⟩ := forall2_mem_left hh _ hm
  exact ⟨zx, hz⟩

end

/-- Whether a request is the service's own: the value of `isOwnT` at a request related to it. -/
theorem isOwn_den (K : RequestKeys L e) {dE nE : Nat} (hE : L.find? (.dsl .request [e]) = some (dE, nE))
    {x : RequestV T e} {z : Val} (h : RelV L (.dsl .request [e]) x z) :
    ((List.range K.owns.length).any fun k => z.is K.d (K.externals.length + k)) = !x.isExternal := by
  obtain ⟨_, rfl, _, rfl, _, rfl⟩ := K
  obtain ⟨d, n, hd, h⟩ : RequestRel L x z := (RelWith_dsl L).1 h
  obtain rfl : dE = d := find_det hE hd
  cases x with
  | external =>
    obtain ⟨k, key, vals, hk, hz, -⟩ := h
    have hlt : k < (L.externalsOf e).length := (List.getElem?_eq_some_iff.1 hk).1
    subst hz
    simp only [RequestV.isExternal, Bool.not_true, Layout.dtOf_eq hE, Val.is]
    rw [List.any_eq_false]
    intro j _
    simp only [beq_self_eq_true, Bool.true_and, beq_iff_eq]
    omega
  | own =>
    obtain ⟨k, key, vals, hk, hz, -⟩ := h
    have hlt : k < (L.ownsOf e).length := (List.getElem?_eq_some_iff.1 hk).1
    subst hz
    simp only [RequestV.isExternal, Bool.not_false, Layout.dtOf_eq hE, Val.is]
    rw [List.any_eq_true]
    exact ⟨k, List.mem_range.2 hlt, by simp⟩

theorem isOwn_made (K : RequestKeys L e) {dE nE : Nat} (hE : L.find? (.dsl .request [e]) = some (dE, nE))
    {t : Tm (L.sort (.dsl .request [e]))} {st : TermTable} (ht : t.Valid st) :
    Made st (isOwnT K t st) fun X r => r.Valid X ∧ ∀ M (x : RequestV T e),
      RelV L (.dsl .request [e]) x (X.den M t.id) → X.den M r.id = .bool !x.isExternal := by
  unfold isOwnT
  refine Made.bind' (Made.mapM (R := fun k X (a : Tm .bool) => a.Valid X ∧ ∀ M,
      X.den M a.id = .bool ((X.den M t.id).is K.d (K.externals.length + k))) _
    fun k _ st' h' => (B.is_made ((ht.cast _).le h')).mono fun X a _ ha => ⟨ha.1, fun M => by
      rw [ha.2 M, Tm.cast_id]⟩) fun as st1 h1 has => ?_
  refine (B.anyT_made fun a ha => ?_).mono fun X r hX hr => ⟨hr.1, fun M x hx => ?_⟩
  · obtain ⟨k, -, hk⟩ := forall2_mem_right (has _ (TermTable.Le.refl _)) a ha
    exact hk.1
  · rw [hr.2 M, ← isOwn_den K hE hx]
    congr 1
    refine (forall2_any (fun k a hk => ?_) (has X (Made.le (B.anyT_made fun a ha => ?_) |>.trans hX))).symm
    · rw [hk.2 M]; rfl
    · obtain ⟨k, -, hk⟩ := forall2_mem_right (has _ (TermTable.Le.refl _)) a ha
      exact hk.1

/-- A slot gated by whether its request is the service's own (`own`) or external: the same request, its flag
the old flag and-ed with whether the request is of the side `own` names. -/
def GateOk (X : TermTable) (own : Bool) (sl sl' : Slot [L.sort (.dsl .request [e])]) : Prop :=
  sl'.2 = sl.2 ∧ sl'.1.Valid X ∧ ∀ M, ∃ b, X.den M sl'.1.id = .bool ((X.den M sl.1.id).toBool && b) ∧
    ∀ x : RequestV T e, RelV L (.dsl .request [e]) x (X.den M sl.2.1.id) → b = (own == !x.isExternal)

theorem gate_den {X : TermTable} {own : Bool} : {S S' : List (Slot [L.sort (.dsl .request [e])])} →
    Forall2 (GateOk (T := T) X own) S S' → {sv : List (Bool × List Val)} → {reqs : List (RequestV T e)} →
    SlotsDen X M S sv → Holds2 (EBag L (.dsl .request [e])) reqs sv →
    ∃ sv', SlotsDen X M S' sv' ∧ Holds2 (EBag L (.dsl .request [e])) (reqs.filter fun x => own == !x.isExternal) sv'
  | [], [], _, [], reqs, _, hh => by
    cases reqs with
    | nil => exact ⟨[], trivial, trivial⟩
    | cons _ _ => exact hh.elim
  | (f, t, ()) :: S, (f', t', ()) :: S', ⟨hg, hr⟩, (b, vs) :: sv, reqs, ⟨hf, hx, hS⟩, hh => by
    obtain ⟨ht, -, hb⟩ := hg
    obtain ⟨c, hc, hcx⟩ := hb M
    have ht' : t' = t := by simpa using ht
    subst t'
    simp only at hc hcx
    cases b with
    | false =>
      obtain ⟨sv', h1, h2⟩ := gate_den hr hS (by simpa [Holds2, occupied] using hh)
      refine ⟨(false, vs) :: sv', ⟨by simp [hc, hf, Val.toBool], hx, h1⟩, by simpa [Holds2, occupied] using h2⟩
    | true =>
      match reqs, hh with
      | x :: reqs, ⟨⟨z, hz, hxz⟩, hh⟩ =>
        obtain ⟨sv', h1, h2⟩ := gate_den hr hS hh
        rw [hz] at hx
        have htz : X.den M t.id = z := by simpa [SlotItems.dens] using hx
        have hcb := hcx x (htz ▸ hxz)
        refine ⟨(own == !x.isExternal, [z]) :: sv', ⟨by simp [hc, hf, hcb, Val.toBool], by simp [SlotItems.dens, htz], h1⟩, ?_⟩
        cases hp : (own == !x.isExternal)
        · have hfl : (x :: reqs).filter (fun x => own == !x.isExternal) = reqs.filter (fun x => own == !x.isExternal) :=
            List.filter_cons_of_neg (by simp [hp])
          show Forall2 _ ((x :: reqs).filter (fun x => own == !x.isExternal)) _
          rw [hfl]
          simp only [Holds2, occupied, List.filterMap_cons, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
          exact h2
        · have hfl : (x :: reqs).filter (fun x => own == !x.isExternal) =
              x :: reqs.filter (fun x => own == !x.isExternal) := List.filter_cons_of_pos (by simp [hp])
          show Forall2 _ ((x :: reqs).filter (fun x => own == !x.isExternal)) _
          rw [hfl]
          simp only [Holds2, occupied, ite_true, List.filterMap_cons] at h2 ⊢
          exact ⟨⟨z, rfl, hxz⟩, h2⟩
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => h.elim
  | [], [], _, _ :: _, _, h, _ | _ :: _, _ :: _, _, [], _, h, _ => h.elim

theorem gateOwn_made (K : RequestKeys L e) {dE nE : Nat} (hE : L.find? (.dsl .request [e]) = some (dE, nE)) (own : Bool)
    {st : TermTable} {S : List (Slot [L.sort (.dsl .request [e])])} (hS : SlotsValid st S) :
    Made st (gateOwn K own S st) fun X S' => SlotsValid X S' ∧ Forall2 (GateOk (T := T) X own) S S' := by
  refine (Made.mapM (R := fun sl X sl' => sl'.1.Valid X ∧ sl'.2.Valid X ∧ GateOk (T := T) X own sl sl') S
    fun sl hsl st' h' => ?_).mono fun X S' _ h => ⟨fun sl' hsl' => ?_, forall2_imp (fun _ _ h => h.2.2) h⟩
  · obtain ⟨f, t, ⟨⟩⟩ := sl
    have hv := slotsValid_cons.1 (show SlotsValid st [(f, t, ())] from fun x hx => hS x (by simp at hx; exact hx ▸ hsl))
    have hf : f.Valid st' := hv.1.1.le h'
    have ht : t.Valid st' := hv.1.2.1.le h'
    refine Made.bind' (isOwn_made (T := T) K hE ht) fun o st1 h1 ho => ?_
    have hfx : ∀ {r : Tm .bool} {X : TermTable}, st1.Le X → r.Valid X →
        (∀ M (x : RequestV T e), RelV L (.dsl .request [e]) x (X.den M t.id) → X.den M r.id = .bool (own == !x.isExternal)) →
        ∀ {g : Tm .bool}, g.Valid X → (∀ M, X.den M g.id = .bool ((X.den M f.id).toBool && (X.den M r.id).toBool)) →
        GateOk (T := T) X own (f, t, ()) (g, t, ()) := by
      intro r X hX hr hrx g hg hgd
      refine ⟨rfl, hg, fun M => ⟨(X.den M r.id).toBool, hgd M, fun x hx => ?_⟩⟩
      rw [hrx M x hx]; rfl
    cases own with
    | true =>
      simp only [↓reduceIte]
      refine Made.bind' (Made.pure' (Q := fun X (r : Tm .bool) => r = o) fun _ _ => rfl) fun r st2 h2 hr => ?_
      obtain rfl := hr _ (TermTable.Le.refl _)
      refine Made.bind' (B.and_made (hf.le (h1.trans h2)) (ho _ h2).1) fun g st3 h3 hg => Made.pure' fun X hX =>
        ⟨(hg X hX).1, ⟨ht.le (h1.trans (h2.trans (h3.trans hX))), trivial⟩, hfx (h2.trans (h3.trans hX))
          (ho X (h2.trans (h3.trans hX))).1 (fun M x hx => by rw [(ho X (h2.trans (h3.trans hX))).2 M x hx]; cases x.isExternal <;> rfl)
          (hg X hX).1 (hg X hX).2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Made.bind' (B.not_made (ho _ (TermTable.Le.refl _)).1) fun r st2 h2 hr => ?_
      refine Made.bind' (B.and_made (hf.le (h1.trans h2)) (hr _ (TermTable.Le.refl _)).1) fun g st3 h3 hg =>
        Made.pure' fun X hX => ⟨(hg X hX).1, ⟨ht.le (h1.trans (h2.trans (h3.trans hX))), trivial⟩,
          hfx (h2.trans (h3.trans hX)) (hr X (h3.trans hX)).1 (fun M x hx => by
            rw [(hr X (h3.trans hX)).2 M, (ho X (h2.trans (h3.trans hX))).2 M x hx]; cases x.isExternal <;> rfl)
          (hg X hX).1 (hg X hX).2⟩
  · obtain ⟨sl, -, h1⟩ := forall2_mem_right h sl' hsl'
    exact ⟨h1.1, h1.2.1⟩

theorem ownSlots_made : {st : TermTable} → (S : List (Slot [L.sort (.dsl .request [e])])) → {q : Tm .int} →
    SlotsValid st S → q.Valid st →
    Made st (ownSlots S q st) fun X r => SlotsValid X (r.1.map OwnSlot.slot) ∧ r.2.Valid X ∧
      ∀ M sv (os : List (RequestV T e)) (q0 : Nat), SlotsDen X M S sv → Holds2 (EBag L (.dsl .request [e])) os sv →
        (os ≠ [] → X.den M q.id = .int q0) →
        (X.den M q.id = .int q0 → X.den M r.2.id = .int ((q0 + os.length : Nat) : Int)) ∧ OwnAt X M L r.1 (os.zipIdx q0)
  | st, [], q, _, hq => by
    refine Made.pure' fun X hX => ⟨fun _ h => (nomatch h), hq.le hX, fun M sv os q0 hS hh hq0 => ?_⟩
    cases sv with
    | cons _ _ => exact hS.elim
    | nil =>
      cases os with
      | nil => exact ⟨fun h => by simpa using h, [], [], trivial, by simp, by simp [Holds2, occupied, Forall2], by simp⟩
      | cons _ _ => exact hh.elim
  | st, (f, x, ()) :: S, q, hS, hq => by
    have hS' := slotsValid_cons.1 hS
    have hf := hS'.1.1
    have hx : x.Valid st := hS'.1.2.1
    simp only [ownSlots]
    refine Made.bind' (B.int_made 1) fun one st1 h1 hone => ?_
    refine Made.bind' (B.int_made 0) fun zero st2 h2 hzero => ?_
    refine Made.bind' (B.ite_made (hf.le (h1.trans h2)) (hone _ h2).1 (hzero _ (TermTable.Le.refl _)).1)
      fun i st3 h3 hi => ?_
    refine Made.bind' (B.add_made (hq.le (h1.trans (h2.trans h3))) (hi _ (TermTable.Le.refl _)).1) fun q' st4 h4 hq' => ?_
    refine Made.bind' (ownSlots_made S (hS'.2.le (h1.trans (h2.trans (h3.trans h4)))) (hq' _ (TermTable.Le.refl _)).1)
      fun rest st5 h5 hrest => Made.pure' fun X hX => ?_
    have l4 : st4.Le X := h5.trans hX
    have l0 : st.Le X := h1.trans (h2.trans (h3.trans (h4.trans l4)))
    obtain ⟨hv, hr2, hr⟩ := hrest X hX
    refine ⟨?_, hr2, fun M sv os q0 hSd hh hq0 => ?_⟩
    · exact slotsValid_cons.2 ⟨⟨hf.le l0, hq.le l0, hx.le l0, trivial⟩, hv⟩
    have hqd : ∀ b : Bool, X.den M f.id = .bool b → X.den M q.id = .int q0 →
        X.den M q'.id = .int ((q0 + (if b then 1 else 0) : Nat) : Int) := by
      intro b hb hq0
      rw [(hq' X l4).2 M, (hi X (h4.trans l4)).2 M, hb, (hone X (h2.trans (h3.trans (h4.trans l4)))).2 M,
        (hzero X (h3.trans (h4.trans l4))).2 M, hq0]
      cases b <;> simp [Val.toBool, Val.toInt]
    match sv, os, hSd, hh with
    | (false, vs) :: sv, os, ⟨hfb, hxv, hSd'⟩, hh =>
      obtain ⟨h1, sv', zs, hS', hw, hh', hp⟩ := hr M sv os q0 hSd' (by simpa [Holds2, occupied] using hh)
        (fun hne => by simpa using hqd false hfb (hq0 hne))
      refine ⟨fun e => by simpa using h1 (by simpa using hqd false hfb e), (false, [X.den M q.id, X.den M x.id]) :: sv', zs,
        ⟨hfb, rfl, hS'⟩, ?_, by simpa [Holds2, occupied] using hh', hp⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨rfl, hw⟩
    | (true, vs) :: sv, y :: os, ⟨hfb, hxv, hSd'⟩, ⟨⟨z, hz, hyz⟩, hh⟩ =>
      have hq0' := hq0 (by simp)
      obtain ⟨h1, sv', zs, hS', hw, hh', hp⟩ := hr M sv os (q0 + 1) hSd' hh
        (fun _ => by simpa using hqd true hfb hq0')
      rw [hz] at hxv
      have hxz : X.den M x.id = z := by simpa [SlotItems.dens] using hxv
      refine ⟨fun _ => by rw [h1 (by simpa using hqd true hfb hq0')]; simp; omega,
        (true, [X.den M q.id, X.den M x.id]) :: sv', (y, q0) :: zs, ⟨hfb, rfl, hS'⟩, ?_,
        ⟨⟨z, by rw [hq0', hxz], hyz⟩, hh'⟩, ?_⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨rfl, hw⟩
      · simp only [List.zipIdx_cons]
        exact hp.cons _

/-- Hits built one per item, each its item's slot flag, a condition and the slot's value: the `zipWith` shape
`pickT_made` reads. -/
theorem hits_zip {α : Type} {ss : List SmtSort} {s : SmtSort} (g : α → Slot ss) (R : SlotItems ss → Tm s) :
    {xs : List α} → {hs : List (Tm .bool × Tm .bool × Tm s)} →
    Forall2 (fun x h => h = ((g x).1, h.2.1, R (g x).2)) xs hs →
    hs = List.zipWith (fun sl q => (sl.1, q, R sl.2)) (xs.map g) (hs.map (·.2.1))
  | [], [], _ => rfl
  | _ :: _, h :: _, ⟨hh, hr⟩ => by
    simp only [List.map_cons, List.zipWith_cons_cons, ← hits_zip g R hr]
    exact congrArg (· :: _) hh

theorem queueAt_made (dflt : Tm (L.sort (.dsl .request [e]))) {st : TermTable} (hd : dflt.Valid st)
    {S : List (OwnSlot L e)} (hS : SlotsValid st (S.map OwnSlot.slot)) (k : Int) :
    Made st (queueAt dflt S k st) fun X r => r.1.Valid X ∧ r.2.Valid X ∧ ∀ M (os : List (RequestV T e)) (q0 i : Nat),
      OwnAt X M L S (os.zipIdx q0) → k = ((q0 + i : Nat) : Int) →
      X.den M r.1.id = .bool (decide (i < os.length)) ∧
        ∀ hi : i < os.length, RelV L (.dsl .request [e]) os[i] (X.den M r.2.id) := by
  unfold queueAt
  refine Made.bind' (B.int_made k) fun kt st1 h1 hkt => ?_
  refine Made.bind' (Made.mapM (R := fun (sl : OwnSlot L e) X (h : Tm .bool × Tm .bool × Tm (L.sort (.dsl .request [e]))) =>
      h = (sl.slot.1, h.2.1, sl.slot.2.2.1) ∧ h.2.1.Valid X ∧ ∀ M, X.den M h.2.1.id = .bool (X.den M sl.place.id == .int k)) S
    fun sl hsl st' h' => ?_) fun hs st2 h2 hhs => ?_
  · have hv := hS _ (List.mem_map_of_mem hsl)
    refine Made.bind' (B.eq_made (hv.2.1.le (h1.trans h')) (hkt _ h').1) fun q st3 h3 hq =>
      Made.pure' fun X hX => ⟨rfl, (hq X hX).1, fun M => by rw [(hq X hX).2 M, (hkt X (h'.trans (h3.trans hX))).2 M]⟩
  have hshape := hits_zip OwnSlot.slot (fun xs => xs.2.1) (forall2_imp (fun _ _ h => h.1) (hhs _ (TermTable.Le.refl _)))
  have hqs : QsValid st2 (hs.map (·.2.1)) := fun q hq => by
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hq
    obtain ⟨_, -, hr⟩ := forall2_mem_right (hhs _ (TermTable.Le.refl _)) h hh
    exact hr.2.1
  refine Made.bind' (Made.mapM (R := fun (h : Tm .bool × Tm .bool × Tm (L.sort (.dsl .request [e]))) X (a : Tm .bool) =>
      a.Valid X ∧ ∀ M, X.den M a.id = .bool ((X.den M h.1.id).toBool && (X.den M h.2.1.id).toBool)) hs
    fun h hh st' h' => ?_) fun as st3 h3 has => ?_
  · obtain ⟨sl, hsl, hr⟩ := forall2_mem_right (hhs _ (TermTable.Le.refl _)) h hh
    obtain ⟨f, c, r⟩ := h
    simp only at hr
    obtain ⟨he, hc, -⟩ := hr
    have hf : f.Valid st' := by
      simp only [Prod.mk.injEq] at he
      rw [he.1]; exact ((hS _ (List.mem_map_of_mem hsl)).1.le (h1.trans (h2.trans h')))
    exact (B.and_made hf (hc.le h')).mono fun X a _ ha => ha
  have hasv : ∀ a ∈ as, a.Valid st3 := fun a ha => by
    obtain ⟨_, -, hr⟩ := forall2_mem_right (has _ (TermTable.Le.refl _)) a ha
    exact hr.1
  refine Made.bind' (B.anyT_made hasv) fun any st4 h4 hany => ?_
  rw [hshape]
  refine Made.bind' (Made.forall_models fun M => pickT_made (M := M) (E := EOwn L e) (P := fun z : RequestV T e × Nat => (z.2 : Int) == k)
    (fun (xs : SlotItems [.int, L.sort (.dsl .request [e])]) => xs.2.1) (fun z v => RelV L (.dsl .request [e]) z.1 v) (hd.le (h1.trans (h2.trans (h3.trans h4))))
    (hS.le (h1.trans (h2.trans (h3.trans h4)))) (hqs.le (h3.trans h4)) fun sl hsl => ?_) fun pk st5 h5 hpk => ?_
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hsl
    exact (hS _ (List.mem_map_of_mem ho)).2.2.1.le (h1.trans (h2.trans (h3.trans h4)))
  refine Made.pure' fun X hX => ⟨(hany X (h5.trans hX)).1, (hpk X hX SolverModel.arbitrary).1, fun M os q0 i hown hk => ?_⟩
  obtain ⟨sv, zs, hSd, -, hh, hp⟩ := hown
  have l2 : st2.Le X := h3.trans (h4.trans (h5.trans hX))
  have hA : Aligned X M (EOwn L e) (fun z : RequestV T e × Nat => (z.2 : Int) == k) (S.map OwnSlot.slot)
      (hs.map (·.2.1)) sv zs := by
    refine aligned_forall2 (fun sl q => ∃ o : OwnSlot L e, sl = o.slot ∧
      X.den M q.id = .bool (X.den M o.place.id == .int k)) ?_ hSd hh ?_
    · rintro sl q y ⟨o, rfl, hq⟩ _ ⟨zx, hz, -⟩
      simp only [OwnSlot.slot, SlotItems.dens, List.cons.injEq] at hz
      rw [hq, hz.1]; rfl
    · exact forall2_map_right (·.2.1) (R := fun sl h => ∃ o : OwnSlot L e, sl = o.slot ∧
          X.den M h.2.1.id = .bool (X.den M o.place.id == .int k))
        (R' := fun sl q => ∃ o : OwnSlot L e, sl = o.slot ∧ X.den M q.id = .bool (X.den M o.place.id == .int k))
        (fun _ _ h => h)
        (forall2_map OwnSlot.slot (fun o h hr => ⟨o, rfl, hr⟩) (forall2_imp (fun _ _ h => h.2.2 M) (hhs X l2)))
  have hanyz : X.den M any.id = .bool (zs.any fun z => (z.2 : Int) == k) := by
    rw [(hany X (h5.trans hX)).2 M]
    congr 1
    have hf := forall2_imp (fun _ _ h => h.2 M) (has X (h4.trans (h5.trans hX)))
    rw [hshape] at hf
    exact anyHits_den (fun (xs : SlotItems [.int, L.sort (.dsl .request [e])]) => xs.2.1) hf hA
  have hpick : ∀ z, zs.find? (fun z : RequestV T e × Nat => (z.2 : Int) == k) = some z →
      RelV L (.dsl .request [e]) z.1 (X.den M pk.id) :=
    (hpk X hX M).2 sv zs hA fun y xs ⟨zx, hz, hyz⟩ => by
      simp only [SlotItems.dens, List.cons.injEq] at hz
      rw [hz.2.1]; exact hyz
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
  subst hk
  refine ⟨?_, fun hi => ?_⟩
  · rw [hanyz]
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
    obtain ⟨z, hz⟩ : ∃ z, zs.find? (fun z : RequestV T e × Nat => (z.2 : Int) == ((q0 + i : Nat) : Int)) = some z :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hin, by simp⟩)
    obtain ⟨_, hzeq⟩ := hplace z (List.mem_of_find?_eq_some hz) (by simpa using List.find?_some hz)
    have := hpick z hz
    rw [hzeq] at this
    exact this

abbrev OwnRel (X : TermTable) (M : SolverModel) (L : Layout) (S : List (OwnSlot L e)) (os : List (OwnRequestV T e))
    (q0 : Nat) : Prop :=
  OwnAt X M L S ((os.map RequestV.own).zipIdx q0)

section
variable {X : TermTable}

theorem ownRel_coded {S : List (OwnSlot L e)} {os : List (OwnRequestV T e)} {q0 : Nat} (h : OwnRel X M L S os q0) :
    ∀ y ∈ os, ∃ z, RelV L (.dsl .request [e]) (RequestV.own y) z :=
  fun _ hy => ownAt_coded h _ (List.mem_map_of_mem hy)

theorem ownRel_nil (q0 : Nat) : OwnRel X M L [] ([] : List (OwnRequestV T e)) q0 :=
  ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], by simp⟩

theorem ownRel_append {S S' : List (OwnSlot L e)} {os os' : List (OwnRequestV T e)} {q0 : Nat}
    (h : OwnRel X M L S os q0) (h' : OwnRel X M L S' os' (q0 + os.length)) : OwnRel X M L (S ++ S') (os ++ os') q0 := by
  unfold OwnRel; rw [List.map_append, List.zipIdx_append]; exact ownAt_append h (by simpa using h')

end

theorem external_of_rel (ho : L.ownsOf e = []) {x : RequestV T e} {z : Val} (h : RelV L (.dsl .request [e]) x z) :
    x.isExternal = true := by
  cases x with
  | external => rfl
  | own o =>
    have h : RequestRel L (RequestV.own o) z := (RelWith_dsl L).1 h
    obtain ⟨d, n, hd, k, key, vals, hk, -, -⟩ := h
    rw [ho] at hk; cases hk


end

end Tazuna.Smt
