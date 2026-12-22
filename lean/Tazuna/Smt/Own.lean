import Tazuna.Smt.MachineStarts

/-! The service's own requests as a step queues them: slots with their places in the queue, and the request at a place. -/

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- Whether a request is the service's own. -/
def isOwnT {L : Layout} {e : Ty} (K : RequestKeys L e) {t : TermTable} (x : TmIn t (L.sort (.dsl .request [e]))) :
    Build t (TmIn · .bool) :=
  G.anyMap (List.range K.owns.length) fun h k _ =>
    G.is K.d (K.externals.length + k) ((x.lift h).cast (by rw [K.hd]))

structure OwnSlot (L : Layout) (e : Ty) where
  flag : Tm .bool
  place : Tm .int
  request : Tm (L.sort (.dsl .request [e]))

def OwnSlot.slot {L : Layout} {e : Ty} (s : OwnSlot L e) : Slot [.int, L.sort (.dsl .request [e])] := (s.flag, s.place, s.request, ())

/-- Own requests' slots whose terms are in `u`: the plain slots with one proof. -/
abbrev OwnsIn (L : Layout) (e : Ty) := SlotsBy (OwnSlot.slot (L := L) (e := e))

/-- The own requests `S`, each flag also requiring `f`. -/
def gateOwns {L : Layout} {e : Ty} {t : TermTable} (f : TmIn t .bool) (S : OwnsIn L e t) : Build t (OwnsIn L e) :=
  G.gate OwnSlot.slot (fun s g => { s with flag := g }) (fun _ _ => rfl) f S

theorem gateOwns_keeps {L : Layout} {e : Ty} {t : TermTable} (f : TmIn t .bool) (S : OwnsIn L e t) :
    (gateOwns f S).Keeps fun X r => Gated X f.tm (S.val.map OwnSlot.slot) (r.val.map OwnSlot.slot) :=
  G.gate_keeps _ _ _ f S

/-- A step's request slots in `t`. -/
abbrev RequestsIn (L : Layout) (e : Ty) (t : TermTable) := SlotsIn t [L.sort (.dsl .request [e])]

/-- Own requests' slots numbered from `q`, and the number after them. -/
def ownSlots {L : Layout} {e : Ty} : {t : TermTable} → (S : List (Slot [L.sort (.dsl .request [e])])) → SlotsValid t S →
    TmIn t .int → Build t (fun u => OwnsIn L e u × TmIn u .int)
  | _, [], _, q => .pure (⟨[], AllIn.nil⟩, q)
  | _, (f, x, ()) :: S, hS, q =>
    have hv := AllIn.cons_iff.1 hS
    (G.nextT q ⟨f.id, hv.1.1⟩).bind fun h1 q' =>
    (ownSlots S (hv.2.le h1) q').bind fun h2 r =>
    .pure (⟨⟨f, q.tm, x⟩ :: r.1.val,
      AllIn.cons_iff.2 ⟨⟨hv.1.1.le (by le_chain), q.valid.le (by le_chain), hv.1.2.1.le (by le_chain), trivial⟩, r.1.valid⟩⟩, r.2)

/-- The slots, each flag also requiring its request to be of the side `own` names: the service's own, or external. -/
def gateOwn {L : Layout} {e : Ty} (K : RequestKeys L e) (own : Bool) {t : TermTable} (S : RequestsIn L e t) :
    Build t (RequestsIn L e) :=
  G.mapT (V := SlotValid) (F := (SlotIn · _)) (fun r => ⟨r.slot, r.flag.valid, r.items.valid⟩) S.val
    fun h sl hsl =>
      have hv := S.valid sl hsl
      (isOwnT K ⟨sl.2.1.id, hv.2.1.le h⟩).bind fun h1 o =>
      (if own then Build.pure o else G.not o).bind fun h2 r =>
      (G.and ⟨sl.1.id, hv.1.le (by le_chain)⟩ r).bind fun h3 g =>
      .pure ⟨g, ⟨sl.2, hv.2.le (by le_chain)⟩⟩

/-- The slots' external requests, and the service's own. -/
def splitItems {L : Layout} {e : Ty} (K : RequestKeys L e) {t : TermTable} (S : RequestsIn L e t) :
    Build t (fun u => RequestsIn L e u × RequestsIn L e u) :=
  if K.owns.isEmpty then .pure (S, ⟨[], AllIn.nil⟩) else
    (gateOwn K false S).bind fun h1 A => (gateOwn K true (S.lift h1)).bind fun h2 B => .pure (A.lift h2, B)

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

theorem isOwnT_keeps (K : RequestKeys L e) {dE nE : Nat} (hE : L.find? (.dsl .request [e]) = some (dE, nE))
    {t : TermTable} (x : TmIn t (L.sort (.dsl .request [e]))) : (isOwnT K x).Keeps fun X r => ∀ M (y : RequestV T e),
      RelV L (.dsl .request [e]) y (X.den M x.id) → X.den M r.id = .bool !y.isExternal := by
  unfold isOwnT G.anyMap
  refine .bind (G.mapT_keeps (R := fun k X (a : Tm .bool) => ∀ M,
    X.den M a.id = .bool ((X.den M x.id).is K.d (K.externals.length + k))) _ _ fun _ _ _ _ => G.is_keeps _)
    fun _ as has X hX M y hy => ?_
  rw [G.anyT_keeps _ _ X hX M, ← isOwn_den K hE hy]
  exact congrArg _ (forall2_any (fun k a hk => by rw [hk M]; rfl) (has X ((Build.le _).trans hX))).symm

/-- A slot gated by whether its request is the service's own (`own`) or external: the same request, its flag
the old flag and-ed with whether the request is of the side `own` names. -/
def GateOk (X : TermTable) (own : Bool) (sl sl' : Slot [L.sort (.dsl .request [e])]) : Prop :=
  sl'.2 = sl.2 ∧ ∀ M, ∃ b, X.den M sl'.1.id = .bool ((X.den M sl.1.id).toBool && b) ∧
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
    obtain ⟨ht, hb⟩ := hg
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

theorem gateOwn_keeps (K : RequestKeys L e) {dE nE : Nat} (hE : L.find? (.dsl .request [e]) = some (dE, nE)) (own : Bool)
    {t : TermTable} (S : RequestsIn L e t) :
    (gateOwn K own S).Keeps fun X S' => Forall2 (GateOk (T := T) X own) S.val S'.val := by
  refine G.mapT_keeps _ _ fun sl hsl u h => ?_
  refine .bind (isOwnT_keeps (T := T) K hE _) fun h1 o ho => ?_
  refine .bind (Q' := fun X r => ∀ M (y : RequestV T e), RelV L (.dsl .request [e]) y (X.den M sl.2.1.id) →
    X.den M r.id = .bool (own == !y.isExternal)) ?_ fun h2 r hr => .bind (G.and_keeps _ _) fun h3 g hg X hX =>
      ⟨rfl, fun M => ⟨(X.den M r.id).toBool, hg X hX M, fun y hy => by rw [hr X (by le_chain) M y hy]; rfl⟩⟩
  cases own with
  | true => exact fun X hX M y hy => (ho X hX M y hy).trans (by cases y.isExternal <;> rfl)
  | false => exact (G.not_keeps _).mono fun X hX hr M y hy => (hr M).trans (by
      rw [ho X ((Build.le _).trans hX) M y hy]; cases y.isExternal <;> rfl)

theorem ownSlots_keeps : {t : TermTable} → (S : List (Slot [L.sort (.dsl .request [e])])) → (hS : SlotsValid t S) →
    (q : TmIn t .int) → (ownSlots S hS q).Keeps fun X r =>
      ∀ M sv (os : List (RequestV T e)) (q0 : Nat), SlotsDen X M S sv → Holds2 (EBag L (.dsl .request [e])) os sv →
        (os ≠ [] → X.den M q.id = .int q0) →
        (X.den M q.id = .int q0 → X.den M r.2.id = .int ((q0 + os.length : Nat) : Int)) ∧ OwnAt X M L r.1.val (os.zipIdx q0)
  | _, [], _, q => fun X _ M sv os q0 hS hh hq0 => by
    cases sv with
    | cons _ _ => exact hS.elim
    | nil =>
      cases os with
      | nil => exact ⟨fun h => by show X.den M q.id = _; simpa using h, [], [], trivial, by simp, by simp [Holds2, occupied, Forall2], by simp⟩
      | cons _ _ => exact hh.elim
  | _, (f, x, ()) :: S, hS, q => by
    rw [ownSlots]
    refine .bind (G.nextT_keeps _ _) fun h1 q' hq' => .bind (ownSlots_keeps S _ _) fun h2 rest hrest X hX => ?_
    intro M sv os q0 hSd hh hq0
    match sv, os, hSd, hh with
    | (false, vs) :: sv, os, ⟨hfb, hxv, hSd'⟩, hh =>
      obtain ⟨h1, sv', zs, hS', hw, hh', hp⟩ := hrest X hX M sv os q0 hSd' (by simpa [Holds2, occupied] using hh)
        (fun hne => hq' X (by le_chain) M q0 false hfb (hq0 hne))
      refine ⟨fun h => h1 (hq' X (by le_chain) M q0 false hfb h), (false, [X.den M q.id, X.den M x.id]) :: sv', zs,
        ⟨hfb, rfl, hS'⟩, ?_, by simpa [Holds2, occupied] using hh', hp⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨rfl, hw⟩
    | (true, vs) :: sv, y :: os, ⟨hfb, hxv, hSd'⟩, ⟨⟨z, hz, hyz⟩, hh⟩ =>
      have hq0' := hq0 (by simp)
      obtain ⟨h1, sv', zs, hS', hw, hh', hp⟩ := hrest X hX M sv os (q0 + 1) hSd' hh
        (fun _ => hq' X (by le_chain) M q0 true hfb hq0')
      rw [hz] at hxv
      have hxz : X.den M x.id = z := by simpa [SlotItems.dens] using hxv
      refine ⟨fun h => (h1 (hq' X (by le_chain) M q0 true hfb h)).trans (by simp; omega),
        (true, [X.den M q.id, X.den M x.id]) :: sv', (y, q0) :: zs, ⟨hfb, rfl, hS'⟩, ?_,
        ⟨⟨z, by rw [hq0', hxz], hyz⟩, hh'⟩, ?_⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨rfl, hw⟩
      · simp only [List.zipIdx_cons]
        exact hp.cons _

def OwnsIn.at {t : TermTable} (S : OwnsIn L e t) (dflt : TmIn t (L.sort (.dsl .request [e]))) (k : Int) :
    Build t (fun u => TmIn u .bool × TmIn u (L.sort (.dsl .request [e]))) :=
  (G.int k).bind fun h1 kt =>
  (G.mapT TmIn.plain S.val fun {_} hle s hs =>
    G.eq ⟨s.place.id, (S.valid s hs).2.1.le (by le_chain)⟩ (kt.lift hle)).bind fun h2 qs =>
  (G.anyBothT (slotsBy (S.lift (by le_chain))) qs).bind fun h3 any =>
  (G.pickT (ss := [.int, L.sort (.dsl .request [e])]) G.secondT (dflt.lift (by le_chain)) (S.val.map OwnSlot.slot)
    (slotsBy (S.lift (h1.trans (h2.trans h3)))).valid qs.val (Stays.le (V := AllIn (@Tm.Valid .bool)) qs.valid h3)).bind fun h4 r =>
  .pure (any.lift h4, r)

/-- Where the queue holds `os` from place `q0` on, the request at place `q0 + i` is there exactly where `os` has an
`i`th, and is that one. -/
theorem OwnsIn.at_keeps {t : TermTable} (S : OwnsIn L e t) (dflt : TmIn t (L.sort (.dsl .request [e]))) (k : Int) :
    (S.at dflt k).Keeps fun X r => ∀ M (os : List (RequestV T e)) (q0 i : Nat),
      OwnAt X M L S.val (os.zipIdx q0) → k = ((q0 + i : Nat) : Int) →
      X.den M r.1.id = .bool (decide (i < os.length)) ∧
        ∀ hi : i < os.length, RelV L (.dsl .request [e]) os[i] (X.den M r.2.id) := by
  unfold OwnsIn.at
  refine Build.Keeps.bind (G.int_keeps k) fun h1 kt hkt => ?_
  refine Build.Keeps.bind (G.mapT_keeps (R := fun (s : OwnSlot L e) X (q : Tm .bool) =>
    ∀ M, X.den M q.id = .bool (X.den M s.place.id == .int k)) _ _ fun s hs {_} hle X hX M => ?_) fun h2 qs hqs => ?_
  · exact (G.eq_keeps _ _ X hX M).trans (by rw [TmIn.lift_id, hkt X (hle.trans ((Build.le _).trans hX)) M])
  refine .bind (G.anyBothT_keeps _ _) fun h3 any hany => ?_
  refine .bind (Q' := fun {u} X (r : TmIn u (L.sort (.dsl .request [e]))) => ∀ M sv zs,
      Aligned X M (EOwn L e) (fun z : RequestV T e × Nat => (z.2 : Int) == k) (S.val.map OwnSlot.slot) qs.val sv zs →
      ∀ z, zs.find? (fun z : RequestV T e × Nat => (z.2 : Int) == k) = some z →
        RelV L (.dsl .request [e]) z.1 (X.den M r.id)) (fun X hX M => G.pickT_keeps (M := M) (E := EOwn L e)
    (P := fun z : RequestV T e × Nat => (z.2 : Int) == k) (V := fun z v => RelV L (.dsl .request [e]) z.1 v)
    (fun _ sl _ y ⟨_, h, hv⟩ => by
      obtain ⟨f, a, b, ⟨⟩⟩ := sl
      simp only [SlotItems.dens, List.cons.injEq] at h
      exact h.2.1 ▸ hv) _ _ _ _ _ X hX) fun h4 pk hpk X hX M os q0 i hown hk => ?_
  dsimp only [Build.pure, TmIn.lift_id]
  obtain ⟨sv, zs, hSd, -, hh, hp⟩ := hown
  have hA : Aligned X M (EOwn L e) (fun z : RequestV T e × Nat => (z.2 : Int) == k) (S.val.map OwnSlot.slot)
      qs.val sv zs := by
    refine aligned_forall2 (fun sl q => ∃ o : OwnSlot L e, sl = o.slot ∧
      X.den M q.id = .bool (X.den M o.place.id == .int k)) ?_ hSd hh ?_
    · rintro sl q y ⟨o, rfl, hq⟩ _ ⟨zx, hz, -⟩
      simp only [OwnSlot.slot, SlotItems.dens, List.cons.injEq] at hz
      rw [hq, hz.1]; rfl
    · exact forall2_map OwnSlot.slot (fun o q hr => ⟨o, rfl, hr M⟩) (hqs X (by le_chain))
  have hanyz : X.den M any.id = .bool (zs.any fun z => (z.2 : Int) == k) := hany X (by le_chain) M sv zs hA
  have hpick := hpk X hX M sv zs hA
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
