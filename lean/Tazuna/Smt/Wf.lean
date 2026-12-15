import Tazuna.Smt.Decode

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

mutual
def Val.term : (w : Val) → Term w.sort
  | .int n => .int n
  | .bool b => .bool b
  | .str s => .str s
  | .ctor d k args => .ctor d k (Val.terms args)
def Val.terms : List Val → List (Σ s, Term s)
  | [] => []
  | w :: ws => ⟨w.sort, w.term⟩ :: Val.terms ws
end

mutual
theorem Val.denote_term (M : SolverModel) : (w : Val) → w.term.denote M = w
  | .int _ | .bool _ | .str _ => rfl
  | .ctor d k args => by simp only [Val.term, Term.denote, Val.denotes_terms M args, Term.denotes_eq_map]
theorem Val.denotes_terms (M : SolverModel) : (ws : List Val) → ((Val.terms ws)).map (·.2.denote M) = ws
  | [] => rfl
  | w :: ws => by simp only [Val.terms, List.map_cons, Val.denote_term M w, Val.denotes_terms M ws]
end

theorem embedV_sort {L : Layout} {t : Ty} {x : t.den T} {w : Val} (h : embedV L t x = some w) : w.sort = L.sort t := by
  have alts : ∀ {d k : Nat} {vs : List (Alt Ty)} {y : Ty.alts T vs}, embedAlts L d k vs y = some w → w.sort = .dt d := by
    intro d k vs y hy
    induction vs generalizing k with
    | nil => cases y
    | cons fs vs ih =>
      cases y with
      | inl y => simp only [embedAlts, Option.map_eq_some_iff] at hy; obtain ⟨_, _, rfl⟩ := hy; rfl
      | inr y => exact ih hy
  cases t with
  | int | span | str | point | bool => simp only [embedV, Option.some.injEq] at h; subst h; rfl
  | dsl k a => cases k <;> simp only [embedV, Option.some.injEq, reduceCtorEq] at h; subst h; rfl
  | id =>
    simp only [embedV, Option.map_eq_some_iff] at h
    obtain ⟨⟨d, n⟩, hf, rfl⟩ := h
    cases x <;> simp [idVal, Val.sort, Layout.dtOf_eq hf]
  | adt i a vs =>
    simp only [embedV] at h
    split at h
    · rename_i d n hf; rw [alts h]; simp [Layout.dtOf_eq hf]
    · cases h
  | tuple ts =>
    simp only [embedV] at h
    split at h
    · rename_i d n hf; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; simp [Val.sort, Layout.dtOf_eq hf]
    · cases h
  | bag u | list u =>
    simp only [embedV] at h
    split at h
    · rename_i d n dt hc; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [slotsVal, Val.sort, Layout.dtOf_eq (Layout.coll?_eq.1 hc).1]
    · cases h
  | table k u =>
    simp only [embedV] at h
    split at h
    · rename_i d n dt hc; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [slotsVal, Val.sort, Layout.dtOf_eq (Layout.coll?_eq.1 hc).1]
    · cases h
  | _ => simp [embedV] at h

def embedT (L : Layout) (t : Ty) (x : t.den T) : Option (Term (L.sort t)) :=
  match h : embedV L t x with
  | some w => some (w.term.cast (embedV_sort h))
  | none => none

theorem embedT_eq_none {L : Layout} {t : Ty} {x : t.den T} : embedT L t x = none ↔ embedV L t x = none := by
  unfold embedT; split <;> simp_all

theorem embedT_isSome {L : Layout} {t : Ty} {x : t.den T} : (embedT L t x).isSome = (embedV L t x).isSome := by
  unfold embedT; split <;> simp_all

theorem embedT_denote {L : Layout} {t : Ty} {x : t.den T} {y : Term (L.sort t)} (h : embedT L t x = some y)
    (M : SolverModel) : ∃ w, embedV L t x = some w ∧ y.denote M = w := by
  unfold embedT at h
  split at h
  · rename_i w hw; cases h; exact ⟨w, hw, by erw [Term.denote_cast]; exact Val.denote_term M w⟩
  · cases h

section
variable (L : Layout)

def distinctT {s1 s2 : SmtSort} : List (Slot [s1, s2]) → Term .bool
  | [] => tt
  | (f, xs) :: S => .and (allT (S.map fun sl : Slot [s1, s2] =>
      .not (.and (.and f sl.1) (.or (.eq xs.1 sl.2.1) (.eq sl.2.1 xs.1)))))
    (distinctT S)

/-- What a walk over the fresh ids and counters a value holds asks (`atomsT`): `atom` of each counter and each fresh
id's number, `empty` for a value of a datatype with no constructors, and, where `keyed`, that no two occupied slots of
a table hold the same key, which asks that the keys' `==` is SMT-LIB's `=`. -/
structure AtomCheck where
  atom : Term .int → Term .bool
  empty : Term .bool
  keyed : Bool

def AtomCheck.wf : AtomCheck := ⟨Term.le (.int 0), .bool false, true⟩

variable (W : AtomCheck)

mutual
/-- What `W` asks of the value `x` of type `t`; none for a type without a code, or, where `W` is keyed, a table whose
keys' `==` is not SMT-LIB's `=`. -/
def atomsT : (t : Ty) → Term (L.sort t) → Option (Term .bool)
  | .int, _ | .str, _ | .point _, _ | .span, _ | .bool, _ => some tt
  | .dsl .fresh _, x => some (W.atom x)
  | .id, x => (L.find? .id).map fun _ =>
      .or (.not (Term.is (L.dtOf .id) 0 x)) (W.atom (.sel (L.dtOf .id) 0 0 x))
  | .adt i a vs, x => (L.find? (.adt i a vs)).bind fun _ => atomsAlts (L.dtOf (.adt i a vs)) 0 vs x
  | .tuple ts, x => (L.find? (.tuple ts)).bind fun _ => atomsFields (L.dtOf (.tuple ts)) 0 ts x 0
  | .bag t, x => match L.coll? (.bag t) [t] with
    | some (_, n, dt) =>
      ((slotsOf (L.dtOf (.bag t)) dt n [L.sort t] x).mapM fun sl => (atomsT t sl.2.1).map (Term.or (.not sl.1) ·)).map allT
    | none => none
  | .list t, x => match L.coll? (.list t) [t] with
    | some (_, n, dt) =>
      ((slotsOf (L.dtOf (.list t)) dt n [L.sort t] x).mapM fun sl => (atomsT t sl.2.1).map (Term.or (.not sl.1) ·)).map allT
    | none => none
  | .table k w, x => match L.coll? (.table k w) [k, w] with
    | some (_, n, dt) =>
      if k.eqable || !W.keyed then
        ((slotsOf (L.dtOf (.table k w)) dt n [L.sort k, L.sort w] x).mapM fun sl => ((atomsT k sl.2.1).bind fun ck =>
          (atomsT w sl.2.2.1).map fun cw => Term.and ck cw).map (Term.or (.not sl.1) ·)).map fun cs =>
            if W.keyed then .and (allT cs) (distinctT (slotsOf (L.dtOf (.table k w)) dt n [L.sort k, L.sort w] x))
            else allT cs
      else none
    | none => none
  | _, _ => none
def atomsFields (d k : Nat) : List Ty → Term (.dt d) → Nat → Option (Term .bool)
  | [], _, _ => some tt
  | t :: ts, x, j => (atomsT t (.sel d k j x)).bind fun c => (atomsFields d k ts x (j + 1)).map (.and c)
def atomsAlts (d : Nat) : Nat → List (Alt Ty) → Term (.dt d) → Option (Term .bool)
  | _, [], _ => some W.empty
  | k, ⟨_, fs⟩ :: vs, x => (atomsVariant d k fs x 0).bind fun c => (atomsAlts d (k + 1) vs x).map (.ite (Term.is d k x) c)
def atomsVariant (d k : Nat) : List (Field Ty) → Term (.dt d) → Nat → Option (Term .bool)
  | [], _, _ => some tt
  | ⟨_, t⟩ :: ts, x, j => (atomsT t (.sel d k j x)).bind fun c => (atomsVariant d k ts x (j + 1)).map (.and c)
end

mutual
def Sorted : Ty → Val → Prop
  | .int, w | .point _, w | .dsl .fresh _, w | .span, w => ∃ n, w = .int n
  | .str, w => ∃ s, w = .str s
  | .id, w => ∃ d n, L.find? .id = some (d, n) ∧
      ((∃ m i, w = .ctor d 0 [.int m, .str i]) ∨ ∃ s, w = .ctor d 1 [.str s])
  | .bool, w => ∃ b, w = .bool b
  | .adt i a vs, w => ∃ d n, L.find? (.adt i a vs) = some (d, n) ∧ SortedAlts d 0 vs w
  | .tuple ts, w => ∃ d n vals, L.find? (.tuple ts) = some (d, n) ∧ w = .ctor d 0 vals ∧ SortedVs ts vals
  | .bag t, w => ∃ d n dt sv, L.coll? (.bag t) [t] = some (d, n, dt) ∧ collView d dt n 1 w = some sv ∧ ∀ p ∈ sv, p.1 = true → ∀ z, p.2 = [z] → Sorted t z
  | .list t, w => ∃ d n dt sv, L.coll? (.list t) [t] = some (d, n, dt) ∧ collView d dt n 1 w = some sv ∧ ∀ p ∈ sv, p.1 = true → ∀ z, p.2 = [z] → Sorted t z
  | .table k v, w => ∃ d n dt sv, L.coll? (.table k v) [k, v] = some (d, n, dt) ∧ collView d dt n 2 w = some sv ∧
      ∀ p ∈ sv, p.1 = true → ∀ zk zv, p.2 = [zk, zv] → Sorted k zk ∧ Sorted v zv
  | _, _ => False
def SortedVs : List Ty → List Val → Prop
  | [], [] => True
  | t :: ts, w :: ws => Sorted t w ∧ SortedVs ts ws
  | _, _ => False
def SortedAlts (d : Nat) : Nat → List (Alt Ty) → Val → Prop
  | k, [], w => k = 0 ∧ w = .ctor d 0 []
  | k, ⟨_, fs⟩ :: vs, w => ∃ k' vals, w = .ctor d k' vals ∧ ((k' = k ∧ SortedFields fs vals) ∨ (k' ≠ k ∧ SortedAlts d (k + 1) vs w))
def SortedFields : List (Field Ty) → List Val → Prop
  | [], [] => True
  | ⟨_, t⟩ :: ts, w :: ws => Sorted t w ∧ SortedFields ts ws
  | _, _ => False
end

theorem SortedFields_iff : (fs : List (Field Ty)) → (ws : List Val) → (SortedFields L fs ws ↔ SortedVs L (fs.map Field.ty) ws)
  | [], [] | [], _ :: _ | _ :: _, [] => Iff.rfl
  | ⟨_, _⟩ :: fs, _ :: ws => and_congr Iff.rfl (SortedFields_iff fs ws)

end

section
variable {M : SolverModel} {L : Layout}

theorem holds_or_not (f c : Term .bool) (b : Bool) (hf : f.denote M = .bool b) :
    Holds M (.or (.not f) c) ↔ (b = true → Holds M c) := by
  cases b <;> simp [Holds, Term.denote, hf, Val.toBool]

theorem holds_allT (cs : List (Term .bool)) : Holds M (allT cs) ↔ ∀ c ∈ cs, Holds M c := by
  simp [Holds, allT_denote, Val.toBool]

theorem slots_all {ss : List SmtSort} {g : SlotItems ss → Option (Term .bool)} {P : List Val → Bool} {Q : List Val → Prop}
    (hg : ∀ (xs : SlotItems ss) c, g xs = some c → Q (SlotItems.denotes M xs) →
      (Holds M c ↔ P (SlotItems.denotes M xs) = true)) :
    (S : List (Slot ss)) → (sv : List (Bool × List Val)) → SlotsDen M S sv → (∀ p ∈ sv, p.1 = true → Q p.2) →
    (cs : List (Term .bool)) →
    S.mapM (fun sl : Slot ss => (g sl.2).map (Term.or (.not sl.1) ·)) = some cs →
    (Holds M (allT cs) ↔ (occupied sv).all P = true)
  | [], [], _, _, cs, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; simp [Holds, allT, Term.denote, Val.toBool, occupied]
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hxs, hS⟩, hQ, cs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨c0, h0, cs', hcs, rfl⟩ := h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h0
    have ih := slots_all hg S sv hS (fun p hp => hQ p (by simp [hp])) cs' hcs
    simp only [allT]
    rw [holds_and, holds_or_not f c b hf, ih]
    cases b with
    | false => simp [occupied]
    | true =>
      have hgc := hg xs c hc (hxs ▸ hQ (true, vs) (by simp) rfl)
      rw [hxs] at hgc
      rw [hgc]; simp [occupied]

theorem distinctT_den {s1 s2 : SmtSort} : (S : List (Slot [s1, s2])) → (sv : List (Bool × List Val)) → SlotsDen M S sv →
    (Holds M (distinctT S) ↔ (occupied sv).Pairwise fun a b =>
      ∀ ka ∈ a.head?, ∀ kb ∈ b.head?, (ka == kb) = false ∧ (kb == ka) = false)
  | [], [], _ => by simp [distinctT, Holds, tt, Term.denote, Val.toBool, occupied]
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hxs, hS⟩ => by
    have ih := distinctT_den S sv hS
    obtain ⟨x0, x1, ⟨⟩⟩ := xs
    subst hxs
    have hrow : Holds M (allT (S.map fun sl : Slot [s1, s2] =>
        .not (.and (.and f sl.1) (.or (.eq x0 sl.2.1) (.eq sl.2.1 x0))))) ↔
        (b = true → ∀ q ∈ occupied sv, ∀ kb ∈ q.head?, (x0.denote M == kb) = false ∧
          (kb == x0.denote M) = false) := by
      clear ih
      induction S generalizing sv with
      | nil => cases sv with
        | nil => simp [allT, Holds, Term.denote, Val.toBool, occupied]
        | cons _ _ => exact hS.elim
      | cons s S ih' =>
        obtain ⟨f', xs'⟩ := s
        obtain ⟨y0, y1, ⟨⟩⟩ := xs'
        match sv, hS with
        | (b', vs') :: sv', ⟨hf', hxs', hS'⟩ =>
          subst hxs'
          have := ih' sv' hS'
          simp only [List.map_cons, allT]
          rw [holds_and, this]
          simp only [Holds, Term.denote, hf, hf', Val.toBool]
          cases b <;> cases b' <;> simp [occupied]
    simp only [distinctT]
    rw [holds_and, hrow, ih]
    cases b <;> simp [occupied, List.pairwise_cons]

theorem isSome_map {α β : Type} (f : α → β) (o : Option α) : (o.map f).isSome = o.isSome := by cases o <;> rfl

theorem singleton_terms {s : SmtSort} {xs : SlotItems [s]} {z : Val} (h : SlotItems.denotes M xs = [z]) :
    ∃ x, xs = (x, ()) ∧ x.denote M = z := by
  obtain ⟨x, ⟨⟩⟩ := xs
  exact ⟨x, rfl, by simpa [Term.denotes] using h⟩

theorem pair_terms {s1 s2 : SmtSort} {xs : SlotItems [s1, s2]} {a b : Val} (h : SlotItems.denotes M xs = [a, b]) :
    ∃ x y, xs = (x, y, ()) ∧ x.denote M = a ∧ y.denote M = b := by
  obtain ⟨x, y, ⟨⟩⟩ := xs
  simp only [SlotItems.denotes, List.cons.injEq, and_true] at h; exact ⟨x, y, rfl, h.1, h.2⟩

mutual
theorem wf_iff : (t : Ty) → (x : Term (L.sort t)) → (c : Term .bool) → atomsT L .wf t x = some c → Sorted L t (x.denote M) →
    (Holds M c ↔ (decodeV (T := T) L t (x.denote M)).isSome = true)
  | .int, x, c, h, ⟨n, hn⟩ | .point _, x, c, h, ⟨n, hn⟩ | .span, x, c, h, ⟨n, hn⟩ => by
    simp only [atomsT, Option.some.injEq] at h; subst h; simp [Holds, tt, Term.denote, Val.toBool, hn, decodeV]; rfl
  | .str, x, c, h, ⟨s, hs⟩ => by
    simp only [atomsT, Option.some.injEq] at h; subst h; simp [Holds, tt, Term.denote, Val.toBool, hs, decodeV]; rfl
  | .dsl .fresh _, x, c, h, ⟨n, hn⟩ => by
    simp only [atomsT, AtomCheck.wf, Option.some.injEq] at h; subst h
    simp only [Holds, Term.denote, hn, Val.toBool, Val.toInt, decodeV, decide_eq_true_eq]
    split <;> simp_all; rfl
  | .id, x, c, h, ⟨d, n, hf, hw⟩ => by
    simp only [atomsT, AtomCheck.wf, hf, Option.map_some, Option.some.injEq] at h; subst h
    simp only [Holds]
    rcases hw with ⟨m, i, hm⟩ | ⟨s, hs⟩
    · simp only [Term.denote, hm, Val.toBool, Val.toInt, decodeV, hf, decodeId, beq_self_eq_true]
      by_cases h0 : 0 ≤ m <;> simp [h0, Layout.dtOf_eq hf] <;> rfl
    · simp [Term.denote, hs, Val.toBool, decodeV, hf, decodeId]; rfl
  | .bool, x, c, h, ⟨b, hb⟩ => by
    simp only [atomsT, Option.some.injEq] at h; subst h
    simp [Holds, tt, Term.denote, Val.toBool, hb, decodeV, Option.isSome]
  | .adt i a vs, x, c, h, ⟨d, n, hf, hs⟩ => by
    simp only [atomsT, AtomCheck.wf, hf, Option.bind_some] at h
    simp only [decodeV, hf]
    have e := Layout.dtOf_eq hf
    subst e
    exact wfAlts_iff _ 0 vs x c h hs
  | .tuple ts, x, c, h, ⟨d, n, vals, hf, hx, hs⟩ => by
    simp only [atomsT, AtomCheck.wf, hf, Option.bind_some] at h
    simp only [decodeV, hf, hx, and_self]
    have e := Layout.dtOf_eq hf
    subst e
    exact wfFields_iff _ 0 ts x vals hx 0 c h hs
  | .bag t, x, c, h, ⟨d, n, dt, sv, hco, hsv, hQ⟩ => by
    simp only [atomsT, AtomCheck.wf, hco] at h
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hx, hn, hw⟩ := collView_eq hsv
    subst hn
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hco).1
    subst e
    have hS := slotsOf_den _ dt [L.sort t] x sv hx hw
    have hdec : (decodeV (T := T) L (.bag t) (x.denote M)).isSome =
        ((occupied sv).mapM fun | [z] => decodeV (T := T) L t z | _ => none).isSome := by
      simp only [decodeV, hco, hsv]; rfl
    rw [hdec, mapM_isSome]
    refine slots_all (g := fun xs : SlotItems [L.sort t] => atomsT L .wf t xs.1) (Q := fun vs => ∃ z, vs = [z] ∧ Sorted L t z) ?_ _ sv
      hS ?_ cs hcs
    · intro xs c' hc' ⟨z, hz, hzs⟩
      obtain ⟨x0, rfl, hx0⟩ := singleton_terms hz
      rw [hz]
      have := wf_iff t x0 c' hc' (hx0 ▸ hzs)
      rw [hx0] at this
      exact this
    · intro p hp hb
      have hl := hw p hp
      match p, hl with
      | (b, [z]), _ => exact ⟨z, rfl, hQ _ hp hb z rfl⟩
  | .list t, x, c, h, ⟨d, n, dt, sv, hco, hsv, hQ⟩ => by
    simp only [atomsT, AtomCheck.wf, hco] at h
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hx, hn, hw⟩ := collView_eq hsv
    subst hn
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hco).1
    subst e
    have hS := slotsOf_den _ dt [L.sort t] x sv hx hw
    have hdec : (decodeV (T := T) L (.list t) (x.denote M)).isSome =
        ((occupied sv).mapM fun | [z] => decodeV (T := T) L t z | _ => none).isSome := by
      simp only [decodeV, hco, hsv]; rfl
    rw [hdec, mapM_isSome]
    refine slots_all (g := fun xs : SlotItems [L.sort t] => atomsT L .wf t xs.1) (Q := fun vs => ∃ z, vs = [z] ∧ Sorted L t z) ?_ _ sv
      hS ?_ cs hcs
    · intro xs c' hc' ⟨z, hz, hzs⟩
      obtain ⟨x0, rfl, hx0⟩ := singleton_terms hz
      rw [hz]
      have := wf_iff t x0 c' hc' (hx0 ▸ hzs)
      rw [hx0] at this
      exact this
    · intro p hp hb
      have hl := hw p hp
      match p, hl with
      | (b, [z]), _ => exact ⟨z, rfl, hQ _ hp hb z rfl⟩
  | .table k w, x, c, h, ⟨d, n, dt, sv, hco, hsv, hQ⟩ => by
    simp only [atomsT, AtomCheck.wf, hco, Bool.not_true, Bool.or_false, ↓reduceIte] at h
    split at h
    · rename_i hk
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hx, hn, hw⟩ := collView_eq hsv
      subst hn
      have e := Layout.dtOf_eq (Layout.coll?_eq.1 hco).1
      subst e
      have hS := slotsOf_den _ dt [L.sort k, L.sort w] x sv hx hw
      have hP : ∀ p ∈ sv, p.1 = true → ∃ zk zv, p.2 = [zk, zv] ∧ Sorted L k zk ∧ Sorted L w zv := by
        intro p hp hb
        have hl := hw p hp
        match p, hl with
        | (b, [zk, zv]), _ => exact ⟨zk, zv, rfl, hQ _ hp hb zk zv rfl⟩
      let f2 : List Val → Option (k.den T × w.den T) := fun
        | [zk, zv] => (decodeV L k zk).bind fun a => (decodeV L w zv).map fun b => (a, b)
        | _ => none
      have hall := slots_all (g := fun xs : SlotItems [L.sort k, L.sort w] => (atomsT L .wf k xs.1).bind fun ck =>
          (atomsT L .wf w xs.2.1).map fun cw => Term.and ck cw) (P := fun vs => (f2 vs).isSome)
        (Q := fun vs => ∃ zk zv, vs = [zk, zv] ∧ Sorted L k zk ∧ Sorted L w zv) ?_ _ sv hS hP cs ?_
      rotate_left
      · intro xs c' hc' ⟨zk, zv, hz, hsk, hsw⟩
        obtain ⟨x0, x1, rfl, hx0, hx1⟩ := pair_terms hz
        rw [hz]
        obtain ⟨ck, hck, hc'⟩ := Option.bind_eq_some_iff.1 hc'
        obtain ⟨cw, hcw, rfl⟩ := Option.map_eq_some_iff.1 hc'
        have h0 := wf_iff k x0 ck hck (hx0 ▸ hsk)
        have h1 := wf_iff w x1 cw hcw (hx1 ▸ hsw)
        rw [hx0] at h0; rw [hx1] at h1
        rw [holds_and, h0, h1]
        simp only [f2]
        cases decodeV L k zk <;> cases decodeV L w zv <;> simp
      · exact hcs
      rw [holds_and, hall, distinctT_den _ sv hS]
      have hdec : (decodeV (T := T) L (.table k w) (x.denote M)).isSome =
          (((occupied sv).mapM f2).bind (uniqueKeys (Ty.semWith (Dsl.val T) k).2)).isSome := by
        simp only [decodeV, hco, hsv]; rfl
      rw [hdec]
      cases hm : (occupied sv).mapM f2 with
      | none =>
        have := mapM_isSome f2 (occupied sv)
        rw [hm] at this
        rw [← this]
        simp
      | some es =>
        have := mapM_isSome f2 (occupied sv)
        rw [hm] at this
        simp only [Option.isSome_some] at this
        rw [← this]
        simp only [true_and, Option.bind_some, uniqueKeys]
        have h2 := forall2_flip (forall2_imp (R' := fun vs e => ∃ zk zv, vs = [zk, zv] ∧ decodeV L k zk = some e.1 ∧
          decodeV L w zv = some e.2) (fun vs e he => by
            match vs, he with
            | [zk, zv], he =>
              obtain ⟨a, ha, he⟩ := Option.bind_eq_some_iff.1 he
              obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 he
              exact ⟨zk, zv, rfl, ha, hb⟩) (mapM_forall2 (f := f2) hm))
        rw [← pairwise_forall2 (p := fun (a b : k.den T × w.den T) => (Ty.semWith (Dsl.val T) k).2 a.1 b.1 = false ∧
          (Ty.semWith (Dsl.val T) k).2 b.1 a.1 = false) (fun e vs e' vs' ⟨zk, zv, h1, h2, _⟩ ⟨zk', zv', h1', h2', _⟩ => by
          subst h1 h1'
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
          rw [show (zk == zk') = Ty.deq T k e.1 e'.1 from relV_beq k hk _ _ _ _ (decode_rel _ _ _ h2) (decode_rel _ _ _ h2'),
            show (zk' == zk) = Ty.deq T k e'.1 e.1 from relV_beq k hk _ _ _ _ (decode_rel _ _ _ h2') (decode_rel _ _ _ h2)]) h2]
        split <;> simp_all
    · cases h
theorem wfFields_iff (d k : Nat) : (ts : List Ty) → (x : Term (.dt d)) → (vs : List Val) → x.denote M = .ctor d k vs →
    (j : Nat) → (c : Term .bool) → atomsFields L .wf d k ts x j = some c → SortedVs L ts (vs.drop j) →
    (Holds M c ↔ (decodeVs (T := T) L ts (vs.drop j)).isSome = true)
  | [], x, vs, hx, j, c, h, hs => by
    simp only [atomsFields, Option.some.injEq] at h; subst h
    cases hd : vs.drop j with
    | nil => simp [Holds, tt, Term.denote, Val.toBool, decodeVs]; rfl
    | cons _ _ => rw [hd] at hs; exact hs.elim
  | t :: ts, x, vs, hx, j, c, h, hs => by
    cases hd : vs.drop j with
    | nil => rw [hd] at hs; exact hs.elim
    | cons w ws =>
      rw [hd] at hs
      obtain ⟨hw, hws⟩ := hs
      have hj : vs[j]? = some w := by
        have := List.getElem?_drop (xs := vs) (i := j) (j := 0); rw [hd] at this; simpa using this.symm
      have hj1 : vs.drop (j + 1) = ws := by rw [← List.drop_drop, hd]; rfl
      obtain ⟨c1, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨c2, h2, rfl⟩ := Option.map_eq_some_iff.1 h
      have hsel : (Term.sel (s := L.sort t) d k j x).denote M = w := by simp [sel_ctorT j hx, hj]
      have ih1 := wf_iff t (.sel d k j x) c1 h1 (hsel ▸ hw)
      have ih2 := wfFields_iff d k ts x vs hx (j + 1) c2 h2 (hj1 ▸ hws)
      rw [hsel] at ih1; rw [hj1] at ih2
      rw [holds_and, ih1, ih2]
      simp only [decodeVs]
      cases decodeV L t w <;> cases decodeVs L ts ws <;> simp <;> rfl
theorem wfAlts_iff (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (x : Term (.dt d)) → (c : Term .bool) →
    atomsAlts L .wf d k vs x = some c → SortedAlts L d k vs (x.denote M) →
    (Holds M c ↔ (decodeAlts (T := T) L d k vs (x.denote M)).isSome = true)
  | _, [], _, c, h, _ => by
    simp only [atomsAlts, AtomCheck.wf, Option.some.injEq] at h
    subst h
    simp [Holds, Term.denote, Val.toBool, decodeAlts]
  | k, ⟨_, fs⟩ :: vs, x, c, h, ⟨k', vals, hw, hs⟩ => by
    obtain ⟨c1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c2, h2, rfl⟩ := Option.map_eq_some_iff.1 h
    rcases hs with ⟨rfl, hs⟩ | ⟨hne, hs⟩
    · have ih := wfVariant_iff d k' fs x vals hw 0 c1 h1 (by simpa using hs)
      simp only [List.drop_zero] at ih
      have hl : Holds M (.ite (Term.is d k' x) c1 c2) ↔ Holds M c1 := by simp [Holds, Term.denote, hw, Val.toBool]
      rw [hl, ih, hw]
      simp only [decodeAlts, and_self, ite_true]
      erw [isSome_map]
    · have ih := wfAlts_iff d (k + 1) vs x c2 h2 hs
      have hl : Holds M (.ite (Term.is d k x) c1 c2) ↔ Holds M c2 := by simp [Holds, Term.denote, hw, hne, Val.toBool]
      rw [hl, ih, hw]
      simp only [decodeAlts, hne, and_false, ite_false]
      erw [isSome_map]
theorem wfVariant_iff (d k : Nat) : (ts : List (Field Ty)) → (x : Term (.dt d)) → (vs : List Val) → x.denote M = .ctor d k vs →
    (j : Nat) → (c : Term .bool) → atomsVariant L .wf d k ts x j = some c → SortedFields L ts (vs.drop j) →
    (Holds M c ↔ (decodeFields (T := T) L ts (vs.drop j)).isSome = true)
  | [], x, vs, hx, j, c, h, hs => by
    simp only [atomsVariant, Option.some.injEq] at h; subst h
    cases hd : vs.drop j with
    | nil => simp [Holds, tt, Term.denote, Val.toBool, decodeFields]; rfl
    | cons _ _ => rw [hd] at hs; exact hs.elim
  | ⟨_, t⟩ :: ts, x, vs, hx, j, c, h, hs => by
    cases hd : vs.drop j with
    | nil => rw [hd] at hs; exact hs.elim
    | cons w ws =>
      rw [hd] at hs
      obtain ⟨hw, hws⟩ := hs
      have hj : vs[j]? = some w := by
        have := List.getElem?_drop (xs := vs) (i := j) (j := 0); rw [hd] at this; simpa using this.symm
      have hj1 : vs.drop (j + 1) = ws := by rw [← List.drop_drop, hd]; rfl
      obtain ⟨c1, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨c2, h2, rfl⟩ := Option.map_eq_some_iff.1 h
      have hsel : (Term.sel (s := L.sort t) d k j x).denote M = w := by simp [sel_ctorT j hx, hj]
      have ih1 := wf_iff t (.sel d k j x) c1 h1 (hsel ▸ hw)
      have ih2 := wfVariant_iff d k ts x vs hx (j + 1) c2 h2 (hj1 ▸ hws)
      rw [hsel] at ih1; rw [hj1] at ih2
      rw [holds_and, ih1, ih2]
      simp only [decodeFields]
      cases decodeV L t w <;> cases decodeFields L ts ws <;> simp <;> rfl
end

theorem mem_occupied {sv : List (Bool × List Val)} {b : Bool} {vs : List Val} (hp : (b, vs) ∈ sv) (hb : b = true) :
    vs ∈ occupied sv := by
  subst hb; exact List.mem_filterMap.2 ⟨(true, vs), hp, rfl⟩

theorem mapM_mem {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} (h : xs.mapM f = some ys) {x : α}
    (hx : x ∈ xs) : ∃ y, f x = some y := by
  have := mapM_isSome f xs
  rw [h] at this
  have hx' := List.all_eq_true.1 this.symm x hx
  exact Option.isSome_iff_exists.1 hx'

mutual
theorem decode_sorted : (t : Ty) → (v : Val) → (x : t.den T) → decodeV L t v = some x → Sorted L t v
  | .int, .int n, _, _ | .point _, .int n, _, _ | .dsl .fresh _, .int n, _, _ | .span, .int n, _, _ => ⟨n, rfl⟩
  | .str, .str s, _, _ => ⟨s, rfl⟩
  | .id, .ctor d' k args, x, h => by
    simp only [decodeV] at h
    split at h
    · rename_i d n hf
      by_cases hd : d' = d
      · subst hd
        simp only at h
        refine ⟨d', n, hf, ?_⟩
        rw [decodeId_val d' h]
        cases x with
        | fresh m i => exact .inl ⟨m, i, rfl⟩
        | named s => exact .inr ⟨s, rfl⟩
      · simp [hd] at h
    · cases h
  | .bool, .bool b, _, _ => ⟨b, rfl⟩
  | .adt i a vs, v, x, h => by
    simp only [decodeV] at h
    split at h
    · rename_i d n hf; exact ⟨d, n, hf, decodeAlts_sorted d 0 vs v x h⟩
    · cases h
  | .tuple ts, .ctor d' k vals, x, h => by
    simp only [decodeV] at h
    split at h
    · rename_i d n hf
      by_cases hc : d' = d ∧ k = 0
      · obtain ⟨rfl, rfl⟩ := hc
        simp only [and_self] at h
        exact ⟨d', n, vals, hf, rfl, decodeVs_sorted ts vals x h⟩
      · simp [hc] at h
    · cases h
  | .bag t, v, x, h => by
    simp only [decodeV] at h
    split at h
    · rename_i d n dt hco
      obtain ⟨sv, hsv, h⟩ := bind_some.1 h
      refine ⟨d, n, dt, sv, hco, hsv, fun p hp hb z hz => ?_⟩
      obtain ⟨b, vs⟩ := p
      simp only at hb hz
      subst hz
      obtain ⟨y, hy⟩ := mapM_mem h (mem_occupied hp hb)
      exact decode_sorted t z y hy
    · cases h
  | .list t, v, x, h => by
    simp only [decodeV] at h
    split at h
    · rename_i d n dt hco
      obtain ⟨sv, hsv, h⟩ := bind_some.1 h
      refine ⟨d, n, dt, sv, hco, hsv, fun p hp hb z hz => ?_⟩
      obtain ⟨b, vs⟩ := p
      simp only at hb hz
      subst hz
      obtain ⟨y, hy⟩ := mapM_mem h (mem_occupied hp hb)
      exact decode_sorted t z y hy
    · cases h
  | .table k w, v, x, h => by
    simp only [decodeV] at h
    split at h
    · rename_i d n dt hco
      obtain ⟨sv, hsv, h⟩ := bind_some.1 h
      obtain ⟨xs, hxs, _⟩ := bind_some.1 h
      refine ⟨d, n, dt, sv, hco, hsv, fun p hp hb zk zv hz => ?_⟩
      obtain ⟨b, vs⟩ := p
      simp only at hb hz
      subst hz
      obtain ⟨y, hy⟩ := mapM_mem hxs (mem_occupied hp hb)
      obtain ⟨y1, h1, hy⟩ := bind_some.1 hy
      obtain ⟨y2, h2, _⟩ := map_some.1 hy
      exact ⟨decode_sorted k zk y1 h1, decode_sorted w zv y2 h2⟩
    · cases h
theorem decodeVs_sorted : (ts : List Ty) → (vals : List Val) → (x : Ty.dens T ts) → decodeVs L ts vals = some x →
    SortedVs L ts vals
  | [], [], _, _ => trivial
  | t :: ts, v :: vs, x, h => by
    obtain ⟨y, hy, h⟩ := bind_some.1 h
    obtain ⟨ys, hys, _⟩ := map_some.1 h
    exact ⟨decode_sorted t v y hy, decodeVs_sorted ts vs ys hys⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [decodeVs] at h
theorem decodeAlts_sorted (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (v : Val) → (x : Ty.alts T vs) →
    decodeAlts L d k vs v = some x → SortedAlts L d k vs v
  | _, [], _, _, h => by simp [decodeAlts] at h
  | k, ⟨_, fs⟩ :: vs, .ctor d' k' vals, x, h => by
    simp only [decodeAlts] at h
    split at h
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨y, hy, _⟩ := map_some.1 h
      exact ⟨k', vals, rfl, .inl ⟨rfl, decodeFields_sorted fs vals y hy⟩⟩
    · rename_i hc
      obtain ⟨y, hy, _⟩ := map_some.1 h
      have hs := decodeAlts_sorted d (k + 1) vs _ y hy
      have hd : d' = d := by
        match vs, hs with
        | _ :: _, ⟨_, _, hw, _⟩ => cases hw; rfl
        | [], hs => exact absurd hs.1 (Nat.succ_ne_zero _)
      subst hd
      exact ⟨k', vals, rfl, .inr ⟨fun h => hc ⟨rfl, h⟩, hs⟩⟩
  | _, _ :: _, .int _, _, h | _, _ :: _, .bool _, _, h | _, _ :: _, .str _, _, h => by simp [decodeAlts] at h
theorem decodeFields_sorted : (ts : List (Field Ty)) → (vals : List Val) → (x : Ty.fdens T ts) → decodeFields L ts vals = some x →
    SortedFields L ts vals
  | [], [], _, _ => trivial
  | ⟨_, t⟩ :: ts, v :: vs, x, h => by
    obtain ⟨y, hy, h⟩ := bind_some.1 h
    obtain ⟨ys, hys, _⟩ := map_some.1 h
    exact ⟨decode_sorted t v y hy, decodeFields_sorted ts vs ys hys⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [decodeFields] at h
end

end

end Tazuna.Smt
