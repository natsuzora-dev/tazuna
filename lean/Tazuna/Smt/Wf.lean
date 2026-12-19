import Tazuna.Smt.Decode

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

mutual
def Val.tm : (w : Val) → B (Tm w.sort)
  | .int n => B.int n
  | .bool b => B.lit b
  | .str s => B.str s
  | .ctor d k args => do B.ctor d k (← Val.tms args)
def Val.tms : List Val → B (List (Σ s, Tm s))
  | [] => pure []
  | w :: ws => do
    let x ← Val.tm w
    pure (⟨w.sort, x⟩ :: (← Val.tms ws))
end


theorem embedAltsMem_sort {w : Val} {d : Nat} : (k : Nat) → (vs : List (Alt Ty)) → (y : Ty.alts T vs) →
    (f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → t.den T → Option Val) →
    embedAltsMem d k vs y f = some w → w.sort = .dt d
  | _, _ :: _, .inl _, _, hy => by
    simp only [embedAltsMem, Option.map_eq_some_iff] at hy; obtain ⟨_, _, rfl⟩ := hy; rfl
  | k, _ :: vs, .inr y, _, hy => embedAltsMem_sort (k + 1) vs y _ hy

theorem embedV_sort {L : Layout} {t : Ty} {x : t.den T} {w : Val} (h : embedV L t x = some w) : w.sort = L.sort t := by
  cases t with
  | int | span | str | point | bool => rw [embedV] at h; simp only [Option.some.injEq] at h; subst h; rfl
  | dsl k a =>
    cases k
    case fresh => rw [embedV] at h; simp only [Option.some.injEq] at h; subst h; rfl
    all_goals simp [embedV] at h
  | id =>
    rw [embedV] at h; simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨d, n⟩, hf, rfl⟩ := h
    cases x <;> simp [idVal, Val.sort, Layout.dtOf_eq hf]
  | adt i a =>
    rw [embedV] at h
    split at h
    · rename_i d n hf; rw [embedAltsMem_sort _ _ _ _ h]; simp [Layout.dtOf_eq hf]
    · cases h
  | tuple ts =>
    rw [embedV] at h
    split at h
    · rename_i d n hf; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; simp [Val.sort, Layout.dtOf_eq hf]
    · cases h
  | bag u | list u =>
    rw [embedV] at h
    split at h
    · rename_i d n dt hc; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [slotsVal, Val.sort, Layout.dtOf_eq (Layout.coll?_eq.1 hc).1]
    · cases h
  | table k u =>
    rw [embedV] at h
    split at h
    · rename_i d n dt hc; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [slotsVal, Val.sort, Layout.dtOf_eq (Layout.coll?_eq.1 hc).1]
    · cases h
  | _ => simp [embedV] at h

/-- The value's term where the type has one: whether it has one is read off the value (`embedV`), the term is built. -/
def embedT (L : Layout) (t : Ty) (x : t.den T) : Option (B (Tm (L.sort t))) :=
  match h : embedV L t x with
  | some w => some do pure ((← w.tm).cast (embedV_sort h))
  | none => none

theorem embedT_eq_none {L : Layout} {t : Ty} {x : t.den T} : embedT L t x = none ↔ embedV L t x = none := by
  unfold embedT; split <;> simp_all

theorem embedT_isSome {L : Layout} {t : Ty} {x : t.den T} : (embedT L t x).isSome = (embedV L t x).isSome := by
  unfold embedT; split <;> simp_all

section
variable (L : Layout)

def distinctT {s1 s2 : SmtSort} : List (Slot [s1, s2]) → B (Tm .bool)
  | [] => B.lit true
  | (f, xs) :: S => do
    let cs ← B.mapL (fun sl : Slot [s1, s2] => do
      B.not (← B.and (← B.and f sl.1) (← B.or (← B.eq xs.1 sl.2.1) (← B.eq sl.2.1 xs.1)))) S
    B.and (← B.allT cs) (← distinctT S)

/-- What a walk over the fresh ids and counters a value holds asks (`atomsT`): `atom` of each counter and each fresh
id's number, `empty` for a value of a datatype with no constructors, and, where `keyed`, that no two occupied slots of
a table hold the same key, which asks that the keys' `==` is SMT-LIB's `=`. -/
structure AtomCheck where
  atom : Tm .int → B (Tm .bool)
  empty : B (Tm .bool)
  keyed : Bool

def AtomCheck.wf : AtomCheck := ⟨fun x => do B.le (← B.int 0) x, B.lit false, true⟩

variable (W : AtomCheck)

/-- What `f` asks of the fields from position `j` of constructor `k` of datatype `d`; `f` gets each field's
membership and a builder of the field's selector, which it builds only where it reads the field. -/
def atomsFieldsMem (d k : Nat) : (ts : List Ty) → Tm (.dt d) → Nat →
    ((t : Ty) → t ∈ ts → B (Tm (L.sort t)) → OptionT B (Tm .bool)) → OptionT B (Tm .bool)
  | [], _, _, _ => B.lit true
  | t :: ts, x, j, f => do
    let c ← f t List.mem_cons_self (B.sel d k j x)
    let r ← atomsFieldsMem d k ts x (j + 1) fun u h => f u (List.mem_cons_of_mem _ h)
    B.and c r

/-- What `f` asks of the fields of whichever variant from constructor `k` on the value `x` of datatype `d` holds. -/
def atomsAltsMem (d : Nat) : Nat → (vs : List (Alt Ty)) → Tm (.dt d) →
    ((a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → B (Tm (L.sort t)) → OptionT B (Tm .bool)) → OptionT B (Tm .bool)
  | _, [], _, _ => W.empty
  | k, a :: vs, x, f => do
    let c ← atomsFieldsMem L d k a.tys x 0 (f a List.mem_cons_self)
    let r ← atomsAltsMem d (k + 1) vs x fun b h => f b (List.mem_cons_of_mem _ h)
    B.ite (← B.is d k x) c r

/-- What `W` asks of the value `x` of type `t`, built by `x` where read; none for a type without a code, or, where `W`
is keyed, a table whose keys' `==` is not SMT-LIB's `=`. -/
def atomsT (T : TypeTable) : (t : Ty) → B (Tm (L.sort t)) → OptionT B (Tm .bool)
  | .int, _ | .str, _ | .point _, _ | .span, _ | .bool, _ => B.lit true
  | .dsl .fresh _, x => do W.atom (← x)
  | .id, x => do
    let _ ← OptionT.mk (pure (L.find? .id))
    let x ← x
    B.or (← B.not (← B.is (L.dtOf .id) 0 x)) (← W.atom (← B.sel (L.dtOf .id) 0 0 x))
  | .adt i as, x => do
    let _ ← OptionT.mk (pure (L.find? (.adt i as)))
    atomsAltsMem L W (L.dtOf (.adt i as)) 0 (TypeDecl.altsAt T i as) (← x) fun _ _ t _ y => atomsT T t y
  | .tuple ts, x => do
    let _ ← OptionT.mk (pure (L.find? (.tuple ts)))
    atomsFieldsMem L (L.dtOf (.tuple ts)) 0 ts (← x) 0 fun t _ y => atomsT T t y
  | .bag t, x => match L.coll? (.bag t) [t] with
    | some (_, n, dt) => do
      let S ← slotsOf (L.dtOf (.bag t)) dt n [L.sort t] (← x)
      B.allT (← S.mapM fun sl => do B.or (← B.not sl.1) (← atomsT T t (pure sl.2.1)))
    | none => failure
  | .list t, x => match L.coll? (.list t) [t] with
    | some (_, n, dt) => do
      let S ← slotsOf (L.dtOf (.list t)) dt n [L.sort t] (← x)
      B.allT (← S.mapM fun sl => do B.or (← B.not sl.1) (← atomsT T t (pure sl.2.1)))
    | none => failure
  | .table k w, x => match L.coll? (.table k w) [k, w] with
    | some (_, n, dt) =>
      if k.eqable T || !W.keyed then do
        let S ← slotsOf (L.dtOf (.table k w)) dt n [L.sort k, L.sort w] (← x)
        let cs ← S.mapM fun sl => do
          let ck ← atomsT T k (pure sl.2.1)
          let cw ← atomsT T w (pure sl.2.2.1)
          B.or (← B.not sl.1) (← B.and ck cw)
        if W.keyed then do B.and (← B.allT cs) (← distinctT S)
        else B.allT cs
      else failure
    | none => failure
  | _, _ => failure
termination_by t => t.size T

abbrev atomsFields (T : TypeTable) (d k : Nat) (ts : List Ty) (x : Tm (.dt d)) (j : Nat) : OptionT B (Tm .bool) :=
  atomsFieldsMem L d k ts x j fun t _ => atomsT L W T t
abbrev atomsAlts (T : TypeTable) (d k : Nat) (vs : List (Alt Ty)) (x : Tm (.dt d)) : OptionT B (Tm .bool) :=
  atomsAltsMem L W d k vs x fun _ _ t _ => atomsT L W T t

/-- Values `ws` each in its sort by `r`, which gets each type's membership. -/
def SortedVsMem : (ts : List Ty) → List Val → ((t : Ty) → t ∈ ts → Val → Prop) → Prop
  | [], [], _ => True
  | t :: ts, w :: ws, r => r t List.mem_cons_self w ∧ SortedVsMem ts ws fun u h => r u (List.mem_cons_of_mem _ h)
  | _, _, _ => False

/-- A constructor value of datatype `d` from constructor `k` on, its fields in their sorts by `r`. -/
def SortedAltsMem (d : Nat) : Nat → (vs : List (Alt Ty)) → Val →
    ((a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Val → Prop) → Prop
  | k, [], w, _ => k = 0 ∧ w = .ctor d 0 []
  | k, a :: vs, w, r => ∃ k' vals, w = .ctor d k' vals ∧ ((k' = k ∧ SortedVsMem a.tys vals (r a List.mem_cons_self)) ∨
      (k' ≠ k ∧ SortedAltsMem d (k + 1) vs w fun b h => r b (List.mem_cons_of_mem _ h)))

def Sorted (T : TypeTable) : Ty → Val → Prop
  | .int, w | .point _, w | .dsl .fresh _, w | .span, w => ∃ n, w = .int n
  | .str, w => ∃ s, w = .str s
  | .id, w => ∃ d n, L.find? .id = some (d, n) ∧
      ((∃ m i, w = .ctor d 0 [.int m, .str i]) ∨ ∃ s, w = .ctor d 1 [.str s])
  | .bool, w => ∃ b, w = .bool b
  | .adt i as, w => ∃ d n, L.find? (.adt i as) = some (d, n) ∧
      SortedAltsMem d 0 (TypeDecl.altsAt T i as) w fun _ _ t _ z => Sorted T t z
  | .tuple ts, w => ∃ d n vals, L.find? (.tuple ts) = some (d, n) ∧ w = .ctor d 0 vals ∧
      SortedVsMem ts vals fun t _ z => Sorted T t z
  | .bag t, w => ∃ d n dt sv, L.coll? (.bag t) [t] = some (d, n, dt) ∧ collView d dt n 1 w = some sv ∧ ∀ p ∈ sv, p.1 = true → ∀ z, p.2 = [z] → Sorted T t z
  | .list t, w => ∃ d n dt sv, L.coll? (.list t) [t] = some (d, n, dt) ∧ collView d dt n 1 w = some sv ∧ ∀ p ∈ sv, p.1 = true → ∀ z, p.2 = [z] → Sorted T t z
  | .table k v, w => ∃ d n dt sv, L.coll? (.table k v) [k, v] = some (d, n, dt) ∧ collView d dt n 2 w = some sv ∧
      ∀ p ∈ sv, p.1 = true → ∀ zk zv, p.2 = [zk, zv] → Sorted T k zk ∧ Sorted T v zv
  | _, _ => False
termination_by t => t.size T

abbrev SortedVs (T : TypeTable) (ts : List Ty) (ws : List Val) : Prop := SortedVsMem ts ws fun t _ => Sorted L T t
abbrev SortedAlts (T : TypeTable) (d k : Nat) (vs : List (Alt Ty)) (w : Val) : Prop :=
  SortedAltsMem d k vs w fun _ _ t _ => Sorted L T t

end

section
variable {L : Layout}

theorem SortedVsMem_congr : (ts : List Ty) → (ws : List Val) → {r r' : (t : Ty) → t ∈ ts → Val → Prop} →
    (∀ t ht w, r t ht w ↔ r' t ht w) → (SortedVsMem ts ws r ↔ SortedVsMem ts ws r')
  | [], [], _, _, _ | [], _ :: _, _, _, _ | _ :: _, [], _, _, _ => by simp only [SortedVsMem]
  | t :: ts, w :: ws, _, _, h => by
    simp only [SortedVsMem]
    exact and_congr (h _ _ _) (SortedVsMem_congr ts ws fun u hu z => h u _ z)

theorem SortedAltsMem_congr (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (w : Val) →
    {r r' : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Val → Prop} →
    (∀ a ha t ht z, r a ha t ht z ↔ r' a ha t ht z) → (SortedAltsMem d k vs w r ↔ SortedAltsMem d k vs w r')
  | _, [], _, _, _, _ => by simp only [SortedAltsMem]
  | k, a :: vs, w, _, _, h => by
    simp only [SortedAltsMem]
    exact exists_congr fun k' => exists_congr fun vals => and_congr_right' (or_congr
      (and_congr_right' (SortedVsMem_congr a.tys vals (h a _)))
      (and_congr_right' (SortedAltsMem_congr d (k + 1) vs w fun b hb => h b _)))

/-- Weakening: pushing a declaration keeps `Sorted` of a type within the table before it. -/
theorem Sorted_push (d : CheckedDecl T.size) : (t : Ty) → t.within T.size = true → (w : Val) →
    (Sorted L (T.push d) t w ↔ Sorted L T t w)
  | .tuple ts, h, w => by
    have hw := Ty.within_tuple.1 h
    simp only [Sorted]
    exact exists_congr fun _ => exists_congr fun _ => exists_congr fun vals => and_congr_right' (and_congr_right'
      (SortedVsMem_congr ts vals fun t ht z => Sorted_push d t (hw t ht) z))
  | .adt i a, h, w => by
    simp only [Sorted]
    rw [TypeDecl.altsAt_push d (Ty.within_adt.1 h).1 a]
    exact exists_congr fun _ => exists_congr fun _ => and_congr_right' (SortedAltsMem_congr _ 0 _ w
      fun v hv t ht z => Sorted_push d t (TypeDecl.altsAt_within h v hv t ht) z)
  | .list t, h, w | .bag t, h, w => by
    simp only [Sorted]
    exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr_right'
      (and_congr_right' (forall₂_congr fun _ _ => imp_congr_right fun _ => forall_congr' fun z =>
        imp_congr_right fun _ => Sorted_push d t (by simpa using h) z))
  | .table k v, h, w => by
    have hw := Ty.within_table.1 h
    simp only [Sorted]
    exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr_right'
      (and_congr_right' (forall₂_congr fun _ _ => imp_congr_right fun _ => forall_congr' fun zk => forall_congr'
        fun zv => imp_congr_right fun _ => and_congr (Sorted_push d k hw.1 zk) (Sorted_push d v hw.2 zv)))
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => by simp only [Sorted]
  | .param _, _, _ | .fn .., _, _ => by rw [Sorted.eq_def, Sorted.eq_def]
  | .dsl k _, _, _ => by cases k <;> rw [Sorted.eq_def, Sorted.eq_def]
termination_by t => t.size T

end

section
variable {M : SolverModel} {L : Layout}

theorem isSome_map {α β : Type} (f : α → β) (o : Option α) : (o.map f).isSome = o.isSome := by cases o <;> rfl

theorem mem_occupied {sv : List (Bool × List Val)} {b : Bool} {vs : List Val} (hp : (b, vs) ∈ sv) (hb : b = true) :
    vs ∈ occupied sv := by
  subst hb; exact List.mem_filterMap.2 ⟨(true, vs), hp, rfl⟩

theorem mapM_mem {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} (h : xs.mapM f = some ys) {x : α}
    (hx : x ∈ xs) : ∃ y, f x = some y := by
  have := mapM_isSome f xs
  rw [h] at this
  have hx' := List.all_eq_true.1 this.symm x hx
  exact Option.isSome_iff_exists.1 hx'

theorem decodesMem_sorted : (ts : List Ty) → (vals : List Val) → (x : Ty.dens T ts) →
    decodeVs L ts vals = some x → (∀ t (_ : t ∈ ts) v (y : t.den T), decodeV L t v = some y → Sorted L T t v) → SortedVs L T ts vals
  | [], [], _, _, _ => trivial
  | t :: ts, v :: vs, x, h, ih => by
    obtain ⟨y, hy, h⟩ := bind_some.1 h
    obtain ⟨ys, hys, _⟩ := map_some.1 h
    exact ⟨ih t List.mem_cons_self v y hy, decodesMem_sorted ts vs ys hys fun u hu => ih u (List.mem_cons_of_mem _ hu)⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [decodeVs, decodesMem] at h

theorem decodeAltsMem_sorted (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (v : Val) → (x : Ty.alts T vs) →
    decodeAlts L d k vs v = some x →
    (∀ a (_ : a ∈ vs) t (_ : t ∈ a.tys) w (y : t.den T), decodeV L t w = some y → Sorted L T t w) → SortedAlts L T d k vs v
  | _, [], _, _, h, _ => by simp [decodeAlts, decodeAltsMem] at h
  | k, a :: vs, .ctor d' k' vals, x, h, ih => by
    simp only [decodeAlts, decodeAltsMem] at h
    split at h
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨y, hy, _⟩ := map_some.1 h
      exact ⟨k', vals, rfl, .inl ⟨rfl, decodesMem_sorted a.tys vals y hy (ih a List.mem_cons_self)⟩⟩
    · rename_i hc
      obtain ⟨y, hy, _⟩ := map_some.1 h
      have hs := decodeAltsMem_sorted d (k + 1) vs _ y hy fun b hb => ih b (List.mem_cons_of_mem _ hb)
      have hd : d' = d := by
        match vs, hs with
        | _ :: _, ⟨_, _, hw, _⟩ => cases hw; rfl
        | [], hs => exact absurd hs.1 (Nat.succ_ne_zero _)
      subst hd
      exact ⟨k', vals, rfl, .inr ⟨fun h => hc ⟨rfl, h⟩, hs⟩⟩
  | _, _ :: _, .int _, _, h, _ | _, _ :: _, .bool _, _, h, _ | _, _ :: _, .str _, _, h, _ => by
    simp [decodeAlts, decodeAltsMem] at h

theorem decode_sorted : (t : Ty) → (v : Val) → (x : t.den T) → decodeV L t v = some x → Sorted L T t v
  | .int, v, _, h | .point _, v, _, h | .span, v, _, h => by
    rw [Sorted]; cases v <;> simp [decodeV] at h; exact ⟨_, rfl⟩
  | .str, v, _, h => by rw [Sorted]; cases v <;> simp [decodeV] at h; exact ⟨_, rfl⟩
  | .bool, v, _, h => by rw [Sorted]; cases v <;> simp [decodeV] at h; exact ⟨_, rfl⟩
  | .dsl k _, v, _, h => by
    cases k
    case fresh => rw [Sorted]; cases v <;> simp [decodeV] at h; exact ⟨_, rfl⟩
    all_goals simp [decodeV] at h
  | .fn _ _, _, _, h | .param _, _, _, h => by simp [decodeV] at h
  | .id, v, x, h => by
    cases v
    case ctor d' k args =>
      rw [decodeV] at h
      split at h
      · rename_i d n hf
        by_cases hd : d' = d
        · subst hd
          simp only at h
          rw [Sorted]
          refine ⟨d', n, hf, ?_⟩
          rw [decodeId_val d' h]
          cases x with
          | fresh m i => exact .inl ⟨m, i, rfl⟩
          | named s => exact .inr ⟨s, rfl⟩
        · simp [hd] at h
      · cases h
    all_goals simp [decodeV] at h
  | .adt i as, v, x, h => by
    rw [decodeV] at h
    split at h
    · rename_i d n hf
      obtain ⟨y, hy, _⟩ := map_some.1 h
      rw [Sorted]
      exact ⟨d, n, hf, decodeAltsMem_sorted d 0 _ v y hy fun _ _ t _ w z hz => decode_sorted t w z hz⟩
    · cases h
  | .tuple ts, v, x, h => by
    cases v
    case ctor d' k vals =>
      rw [decodeV] at h
      split at h
      · rename_i d n hf
        by_cases hc : d' = d ∧ k = 0
        · obtain ⟨rfl, rfl⟩ := hc
          simp only [and_self] at h
          rw [Sorted]
          exact ⟨d', n, vals, hf, rfl, decodesMem_sorted ts vals x h fun t _ w z hz => decode_sorted t w z hz⟩
        · simp [hc] at h
      · cases h
    all_goals simp [decodeV] at h
  | .bag t, v, x, h => by
    rw [decodeV] at h
    split at h
    · rename_i d n dt hco
      obtain ⟨sv, hsv, h⟩ := bind_some.1 h
      rw [Sorted]
      refine ⟨d, n, dt, sv, hco, hsv, fun p hp hb z hz => ?_⟩
      obtain ⟨b, vs⟩ := p
      simp only at hb hz
      subst hz
      obtain ⟨y, hy⟩ := mapM_mem h (mem_occupied hp hb)
      exact decode_sorted t z y hy
    · cases h
  | .list t, v, x, h => by
    rw [decodeV] at h
    split at h
    · rename_i d n dt hco
      obtain ⟨sv, hsv, h⟩ := bind_some.1 h
      rw [Sorted]
      refine ⟨d, n, dt, sv, hco, hsv, fun p hp hb z hz => ?_⟩
      obtain ⟨b, vs⟩ := p
      simp only at hb hz
      subst hz
      obtain ⟨y, hy⟩ := mapM_mem h (mem_occupied hp hb)
      exact decode_sorted t z y hy
    · cases h
  | .table k w, v, x, h => by
    rw [decodeV] at h
    split at h
    · rename_i d n dt hco
      obtain ⟨sv, hsv, h⟩ := bind_some.1 h
      obtain ⟨xs, hxs, _⟩ := bind_some.1 h
      rw [Sorted]
      refine ⟨d, n, dt, sv, hco, hsv, fun p hp hb zk zv hz => ?_⟩
      obtain ⟨b, vs⟩ := p
      simp only at hb hz
      subst hz
      obtain ⟨y, hy⟩ := mapM_mem hxs (mem_occupied hp hb)
      obtain ⟨y1, h1, hy⟩ := bind_some.1 hy
      obtain ⟨y2, h2, _⟩ := map_some.1 hy
      exact ⟨decode_sorted k zk y1 h1, decode_sorted w zv y2 h2⟩
    · cases h
termination_by t => t.size T

end


section
open TermTable
variable {st : Interning}

mutual
theorem Val.tm_made : (w : Val) → {st : Interning} → Made st (Val.tm w st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = w
  | .int n, _ => B.int_made n
  | .bool b, _ => B.lit_made b
  | .str s, _ => B.str_made s
  | .ctor d k args, _ => Made.bind' (Val.tms_made args) fun _ _ _ hxs => by
      have hc := B.ctor_made (d := d) (k := k) (hxs _ (Le.refl _)).1
      exact hc.mono fun T _ hT h => ⟨h.1, fun M => by rw [h.2 M, (hxs T (hc.le.trans hT)).2 M]⟩
theorem Val.tms_made : (ws : List Val) → {st : Interning} →
    Made st (Val.tms ws st) fun T xs => T.AllValid xs ∧ ∀ M, T.dens M xs = ws
  | [], _ => Made.pure' fun _ _ => ⟨fun _ h => (nomatch h), fun _ => rfl⟩
  | w :: ws, _ => by
    simp only [Val.tms]
    refine Made.bind' (Val.tm_made w) fun x st1 _ hx => Made.bind' (Val.tms_made ws) fun xs _ h2 hxs =>
      Made.pure' fun T hT => ⟨fun y hy => ?_, fun M => ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact (hx T (h2.trans hT)).1
      · exact (hxs T hT).1 y hy
    · simp only [TermTable.dens, List.map_cons] at hxs ⊢
      rw [(hx T (h2.trans hT)).2 M, (hxs T hT).2 M]
end

/-- A value's term means the value. -/
theorem embedT_made {L : Layout} {t : Ty} {x : t.den T} {y : B (Tm (L.sort t))} (h : embedT L t x = some y) :
    ∃ w, embedV L t x = some w ∧ Made st (y st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = w := by
  unfold embedT at h
  split at h
  · rename_i w hw
    cases h
    exact ⟨w, hw, Made.bind' (Val.tm_made w) fun r _ _ hr => Made.pure' fun T hT =>
      ⟨(hr T hT).1.cast _, fun M => by rw [Tm.cast_id]; exact (hr T hT).2 M⟩⟩
  · cases h

end

section
open TermTable
variable {L : Layout}

/-- A builder that, run from any table after `st`'s, gives a term whose value is `w` in every model. -/
def BuildsVal {s : SmtSort} (st : Interning) (x : B (Tm s)) (w : SolverModel → Val) : Prop :=
  ∀ st', st.tab.Le st'.tab → Made st' (x st') fun X y => y.Valid X ∧ ∀ M, X.den M y.id = w M

theorem BuildsVal.le {s : SmtSort} {st st' : Interning} {x : B (Tm s)} {w : SolverModel → Val} (h : BuildsVal st x w)
    (hle : st.tab.Le st'.tab) : BuildsVal st' x w :=
  fun st'' h' => h st'' (hle.trans h')

theorem buildsVal_pure {s : SmtSort} {st : Interning} {y : Tm s} (hy : y.Valid st.tab) :
    BuildsVal st (pure y) fun M => st.tab.den M y.id :=
  fun _ h' => Made.pure' fun _ hT => ⟨hy.le (h'.trans hT), fun M => den_le (h'.trans hT) M hy.1⟩

theorem buildsVal_sel {s : SmtSort} {st : Interning} {d k j : Nat} {x : Tm (.dt d)} (hx : x.Valid st.tab) :
    BuildsVal st (B.sel (s := s) d k j x) fun M => M.sel d k j (st.tab.den M x.id) := fun _ h' => by
  have hm := B.sel_made (s := s) (k := k) (j := j) (hx.le h')
  exact hm.mono fun _ _ hT h => ⟨h.1, fun M => by rw [h.2 M, den_le (h'.trans (hm.le.trans hT)) M hx.1]⟩

theorem holds_and {X : TermTable} {M : SolverModel} {r a b : Tm .bool}
    (h : X.den M r.id = .bool ((X.den M a.id).toBool && (X.den M b.id).toBool)) :
    X.Holds M r ↔ X.Holds M a ∧ X.Holds M b := by
  simp [Holds, h, Val.toBool]

/-- What the well-formedness check of a value of type `t` claims at `X`: built there, and in every model where the
value `w` is in `t`'s sort, it holds exactly where the value decodes. -/
def WfClaim (t : Ty) (w : SolverModel → Val) (X : TermTable) (c : Tm .bool) : Prop :=
  c.Valid X ∧ ∀ M, Sorted L T t (w M) → (X.Holds M c ↔ (decodeV (T := T) L t (w M)).isSome = true)

theorem wfFields_made (d k : Nat) : (ts : List Ty) → (x : Tm (.dt d)) → (j : Nat) →
    {f : (t : Ty) → t ∈ ts → B (Tm (L.sort t)) → OptionT B (Tm .bool)} → {st : Interning} →
    (∀ t (ht : t ∈ ts) (y : B (Tm (L.sort t))) w st', st.tab.Le st'.tab → BuildsVal st' y w →
      MadeO st' ((f t ht y).run st') (WfClaim (L := L) (T := T) t w)) → x.Valid st.tab →
    MadeO st ((atomsFieldsMem L d k ts x j f).run st) fun X c => c.Valid X ∧ ∀ M vs, X.den M x.id = .ctor d k vs →
      SortedVs L T ts (vs.drop j) → (X.Holds M c ↔ (decodeVs (T := T) L ts (vs.drop j)).isSome = true)
  | [], x, j, f, st, _, hx => by
    simp only [atomsFieldsMem]
    exact MadeO.ofB ((B.lit_made true).mono fun X c _ h => ⟨h.1, fun M vs _ hs => by
      cases hd : vs.drop j with
      | nil => simp [Holds, h.2 M, Val.toBool, decodeVs, decodesMem]; rfl
      | cons _ _ => rw [hd] at hs; exact hs.elim⟩)
  | t :: ts, x, j, f, st, hf, hx => by
    simp only [atomsFieldsMem]
    refine MadeO.bind (hf t List.mem_cons_self _ _ st (Le.refl _) (buildsVal_sel hx)) fun c st1 h1 hc => ?_
    refine MadeO.bind (wfFields_made d k ts x (j + 1) (fun u hu y w st' h' hy => hf u (List.mem_cons_of_mem _ hu) y w
      st' (h1.trans h') hy) (hx.le h1)) fun r st2 h2 hr => ?_
    have hm := B.and_made ((hc _ h2).1) (hr _ (Le.refl _)).1
    refine MadeO.ofB (hm.mono fun X a hX ha => ⟨ha.1, fun M vs hxv hs => ?_⟩)
    have l2X := hm.le.trans hX
    cases hd : vs.drop j with
    | nil => rw [hd] at hs; exact hs.elim
    | cons w ws =>
      rw [hd] at hs
      obtain ⟨hw, hws⟩ := hs
      have hj : vs[j]? = some w := by
        have := List.getElem?_drop (xs := vs) (i := j) (j := 0); rw [hd] at this; simpa using this.symm
      have hj1 : vs.drop (j + 1) = ws := by rw [← List.drop_drop, hd]; rfl
      have hsel : M.sel d k j (st.tab.den M x.id) = w := by
        rw [← den_le (h1.trans (h2.trans l2X)) M hx.1, hxv]; simp [hj]
      have e1 := (hc X (h2.trans l2X)).2 M (by simp only [hsel]; exact hw)
      have e2 := (hr X l2X).2 M vs hxv (hj1 ▸ hws)
      simp only [hsel] at e1; rw [hj1] at e2
      rw [holds_and (ha.2 M), e1, e2]
      simp only [decodeVs, decodesMem]
      cases decodeV L t w <;> cases decodesMem ts ws (fun t _ => decodeV (T := T) L t) <;> simp <;> rfl

theorem wfAlts_made (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (x : Tm (.dt d)) →
    {f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → B (Tm (L.sort t)) → OptionT B (Tm .bool)} → {st : Interning} →
    (∀ a (ha : a ∈ vs) t (ht : t ∈ a.tys) (y : B (Tm (L.sort t))) w st', st.tab.Le st'.tab → BuildsVal st' y w →
      MadeO st' ((f a ha t ht y).run st') (WfClaim (L := L) (T := T) t w)) → x.Valid st.tab →
    MadeO st ((atomsAltsMem L .wf d k vs x f).run st) fun X c => c.Valid X ∧ ∀ M, SortedAlts L T d k vs (X.den M x.id) →
      (X.Holds M c ↔ (decodeAlts (T := T) L d k vs (X.den M x.id)).isSome = true)
  | _, [], x, f, st, _, hx => by
    simp only [atomsAltsMem, AtomCheck.wf]
    exact MadeO.ofB ((B.lit_made false).mono fun X c _ h => ⟨h.1, fun M _ => by
      simp [Holds, h.2 M, Val.toBool, decodeAlts, decodeAltsMem]⟩)
  | k, a :: vs, x, f, st, hf, hx => by
    simp only [atomsAltsMem]
    refine MadeO.bind (wfFields_made d k a.tys x 0 (hf a List.mem_cons_self) hx) fun c st1 h1 hc => ?_
    refine MadeO.bind (wfAlts_made d (k + 1) vs x (fun b hb t ht y w st' h' hy => hf b (List.mem_cons_of_mem _ hb)
      t ht y w st' (h1.trans h') hy) (hx.le h1)) fun r st2 h2 hr => ?_
    refine MadeO.bind (MadeO.ofB (B.is_made (k := k) (hx.le (h1.trans h2)))) fun g st3 h3 hg => ?_
    have hm := B.ite_made (hg _ (Le.refl _)).1 ((hc _ (h2.trans h3)).1) ((hr _ h3).1)
    refine MadeO.ofB (hm.mono fun X a' hX ha => ⟨ha.1, fun M hs => ?_⟩)
    have l3X := hm.le.trans hX
    have l2X := h3.trans l3X
    obtain ⟨k', vals, hw, hs⟩ := hs
    have hite := ha.2 M
    rw [(hg X l3X).2 M, hw] at hite
    rcases hs with ⟨rfl, hs⟩ | ⟨hne, hs⟩
    · have e := (hc X (h2.trans l2X)).2 M vals hw (by simpa using hs)
      simp only [List.drop_zero] at e
      have hl : X.Holds M a' ↔ X.Holds M c := by simp [Holds, hite, Val.is]
      rw [hl, e, hw]
      simp only [decodeAlts, decodeAltsMem, and_self, ite_true]
      erw [isSome_map]
    · have e := (hr X l2X).2 M hs
      have hl : X.Holds M a' ↔ X.Holds M r := by simp [Holds, hite, Val.is, hne]
      rw [hl, e, hw]
      simp only [decodeAlts, decodeAltsMem, hne, and_false, ite_false]
      erw [isSome_map]
      exact Iff.rfl

/-- A check over every slot holds exactly where each occupied slot's items satisfy `P`, given each slot's check
holds where its flag is false or its items satisfy `P`. -/
theorem slots_holds {ss : List SmtSort} {X : TermTable} {M : SolverModel} {P Q : List Val → Prop} :
    (S : List (Slot ss)) → (sv : List (Bool × List Val)) → SlotsDen X M S sv → (∀ p ∈ sv, p.1 = true → Q p.2) →
    (cs : List (Tm .bool)) → Forall2 (fun sl c => ∀ b, X.den M sl.1.id = .bool b → (b = true → Q (sl.2.dens X M)) →
      (X.Holds M c ↔ (b = true → P (sl.2.dens X M)))) S cs →
    ((∀ c ∈ cs, X.Holds M c) ↔ ∀ vs ∈ occupied sv, P vs)
  | [], [], _, _, [], _ => by simp [occupied]
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hxs, hS⟩, hQ, c :: cs, ⟨hc, hcs⟩ => by
    have ih := slots_holds S sv hS (fun p hp => hQ p (List.mem_cons_of_mem _ hp)) cs hcs
    have h1 := hc b hf (fun hb => hxs ▸ hQ (b, vs) List.mem_cons_self hb)
    rw [hxs] at h1
    simp only [List.mem_cons, forall_eq_or_imp, h1, ih]
    cases b <;> simp [occupied]
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => h.elim
  | [], [], _, _, _ :: _, h | _ :: _, _ :: _, _, _, [], h => h.elim

theorem distinctRow_holds {s1 s2 : SmtSort} {X : TermTable} {M : SolverModel} {f : Tm .bool} {b : Bool} {x0 : Tm s1}
    (hf : X.den M f.id = .bool b) : (S : List (Slot [s1, s2])) → (sv : List (Bool × List Val)) → SlotsDen X M S sv →
    (cs : List (Tm .bool)) → Forall2 (fun (sl : Slot [s1, s2]) c => X.den M c.id = .bool !(((X.den M f.id).toBool &&
      (X.den M sl.1.id).toBool) && ((X.den M x0.id == X.den M sl.2.1.id) || (X.den M sl.2.1.id == X.den M x0.id))))
      S cs →
    ((∀ c ∈ cs, X.Holds M c) ↔ (b = true → ∀ q ∈ occupied sv, ∀ kb ∈ q.head?, (X.den M x0.id == kb) = false ∧
      (kb == X.den M x0.id) = false))
  | [], [], _, [], _ => by simp [occupied]
  | (f', (y0, y1, ())) :: S, (b', vs') :: sv, ⟨hf', hxs', hS⟩, c :: cs, ⟨hc, hcs⟩ => by
    have ih := distinctRow_holds hf S sv hS cs hcs
    simp only [SlotItems.dens] at hxs'
    subst hxs'
    simp only [List.mem_cons, forall_eq_or_imp, ih]
    simp only [Holds, hc, hf, hf', Val.toBool]
    cases b <;> cases b' <;> simp [occupied]
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim
  | [], [], _, _ :: _, h | _ :: _, _ :: _, _, [], h => h.elim

/-- No two occupied slots hold the same key. -/
theorem distinctT_made {s1 s2 : SmtSort} : (S : List (Slot [s1, s2])) → {st : Interning} → SlotsValid st.tab S →
    Made st (distinctT S st) fun X c => c.Valid X ∧ ∀ M sv, SlotsDen X M S sv →
      (X.Holds M c ↔ (occupied sv).Pairwise fun a b =>
        ∀ ka ∈ a.head?, ∀ kb ∈ b.head?, (ka == kb) = false ∧ (kb == ka) = false)
  | [], st, _ => (B.lit_made true).mono fun X c _ h => ⟨h.1, fun M sv hS => by
      cases sv with
      | nil => simp [Holds, h.2 M, Val.toBool, occupied]
      | cons => exact hS.elim⟩
  | (f, xs) :: S, st, hv => by
    obtain ⟨⟨hfv, hxv⟩, hSv⟩ := slotsValid_cons.1 hv
    obtain ⟨x0, x1, ⟨⟩⟩ := xs
    simp only [distinctT]
    refine Made.bind' (B.mapL_made (st0 := st) (P := fun (sl : Slot [s1, s2]) X c => c.Valid X ∧ ∀ M,
        X.den M c.id = .bool !(((X.den M f.id).toBool && (X.den M sl.1.id).toBool) &&
          ((X.den M x0.id == X.den M sl.2.1.id) || (X.den M sl.2.1.id == X.den M x0.id)))) (Le.refl _) S
      fun sl hsl st' h' => ?_) fun cs st1 h1 hcs => ?_
    · have hsl' := hSv sl hsl
      have va := B.and_made (hfv.le h') (hsl'.1.le h')
      refine Made.bind' va fun a st2 h2 ha => ?_
      have ve1 := B.eq_made (hxv.1.le (h'.trans h2)) (hsl'.2.1.le (h'.trans h2))
      refine Made.bind' ve1 fun e1 st3 h3 he1 => ?_
      have ve2 := B.eq_made (hsl'.2.1.le (h'.trans (h2.trans h3))) (hxv.1.le (h'.trans (h2.trans h3)))
      refine Made.bind' ve2 fun e2 st4 h4 he2 => ?_
      have vo := B.or_made ((he1 _ h4).1) (he2 _ (Le.refl _)).1
      refine Made.bind' vo fun o st5 h5 ho => ?_
      have va2 := B.and_made ((ha _ (h3.trans (h4.trans h5))).1) (ho _ (Le.refl _)).1
      refine Made.bind' va2 fun a2 st6 h6 ha2 => ?_
      have vn := B.not_made (ha2 _ (Le.refl _)).1
      refine vn.mono fun X c hX hc => ⟨hc.1, fun M => ?_⟩
      have l6 := vn.le.trans hX
      rw [hc.2 M, (ha2 X l6).2 M, (ho X (h6.trans l6)).2 M, (ha X (h3.trans (h4.trans (h5.trans (h6.trans l6))))).2 M,
        (he1 X (h4.trans (h5.trans (h6.trans l6)))).2 M, (he2 X (h5.trans (h6.trans l6))).2 M]
      simp [Val.toBool]
    · refine Made.bind' (B.allT_made fun c hc => ?_) fun r st2 h2 hr => ?_
      · obtain ⟨sl, -, h⟩ := forall2_mem_right (hcs _ (Le.refl _)) c hc
        exact h.1
      refine Made.bind' (distinctT_made S (hSv.le (h1.trans h2))) fun d st3 h3 hd => ?_
      have vfin := B.and_made ((hr _ h3).1) (hd _ (Le.refl _)).1
      refine vfin.mono fun X c hX hc => ⟨hc.1, fun M sv hS => ?_⟩
      have l3 := vfin.le.trans hX
      match sv, hS with
      | (b, vs) :: sv', ⟨hf, hxs, hS'⟩ =>
        simp only [SlotItems.dens] at hxs
        subst hxs
        rw [holds_and (hc.2 M), (hr X (h3.trans l3)).2 M, (hd X l3).2 M sv' hS',
          distinctRow_holds hf S sv' hS' cs (forall2_imp (fun _ _ h => h.2 M) (hcs X (h2.trans (h3.trans l3))))]
        cases b <;> simp [occupied, List.pairwise_cons]

theorem holds_or_not {X : TermTable} {M : SolverModel} {r f c : Tm .bool} {b : Bool}
    (h : X.den M r.id = .bool (!(X.den M f.id).toBool || (X.den M c.id).toBool)) (hf : X.den M f.id = .bool b) :
    X.Holds M r ↔ (b = true → X.Holds M c) := by
  cases b <;> simp [Holds, h, hf, Val.toBool]

/-- One slot's check `¬flag ∨ g items`, from the claim of `g` on the slot's items. -/
theorem slotCheck_made {ss : List SmtSort} {sl : Slot ss} {st : Interning} (hsl : sl.1.Valid st.tab)
    {g : OptionT B (Tm .bool)} {C : SolverModel → Prop} {P : SolverModel → Prop}
    (hg : ∀ st', st.tab.Le st'.tab → MadeO st' (g.run st') fun X c => c.Valid X ∧ ∀ M, C M → (X.Holds M c ↔ P M)) :
    MadeO st ((do B.or (← B.not sl.1) (← g) : OptionT B (Tm .bool)).run st) fun X c => c.Valid X ∧ ∀ M b,
      X.den M sl.1.id = .bool b → (b = true → C M) → (X.Holds M c ↔ (b = true → P M)) := by
  refine MadeO.bind (MadeO.ofB (B.not_made hsl)) fun n st1 h1 hn => ?_
  refine MadeO.bind (hg st1 h1) fun c st2 h2 hc => ?_
  have vo := B.or_made ((hn _ h2).1) (hc _ (Le.refl _)).1
  refine MadeO.ofB (vo.mono fun X r hX hr => ⟨hr.1, fun M b hb hC => ?_⟩)
  have l2 := vo.le.trans hX
  have e : X.den M r.id = .bool (!(X.den M sl.1.id).toBool || (X.den M c.id).toBool) := by
    rw [hr.2 M, (hn X (h2.trans l2)).2 M]; rfl
  rw [holds_or_not e hb]
  cases b with
  | false => simp
  | true => simp only [forall_const]; exact (hc X l2).2 M (hC rfl)

theorem wfAtom_made {st : Interning} {y : Tm .int} (hy : y.Valid st.tab) :
    Made st (AtomCheck.wf.atom y st) fun X a => a.Valid X ∧ ∀ M,
      X.den M a.id = .bool (decide (0 ≤ (X.den M y.id).toInt)) := by
  simp only [AtomCheck.wf]
  refine Made.bind' (B.int_made 0) fun z st1 h1 hz => ?_
  have vl := B.le_made (hz _ (Le.refl _)).1 (hy.le h1)
  exact vl.mono fun X a hX ha => ⟨ha.1, fun M => by rw [ha.2 M, (hz X (vl.le.trans hX)).2 M]; rfl⟩

/-- The checks of a one-item collection's slots: exact for whether every occupied slot's item decodes. -/
theorem wfSlots1_made {t : Ty} {D dt n : Nat} {st : Interning} {y : Tm (.dt D)} (hy : y.Valid st.tab)
    (hrec : ∀ {st' : Interning} {y' : B (Tm (L.sort t))} {w' : SolverModel → Val}, BuildsVal st' y' w' →
      MadeO st' ((atomsT L .wf T t y').run st') (WfClaim (L := L) (T := T) t w')) :
    MadeO st ((do
        let S ← slotsOf D dt n [L.sort t] y
        B.allT (← S.mapM fun sl => do B.or (← B.not sl.1) (← atomsT L .wf T t (pure sl.2.1))) :
      OptionT B (Tm .bool)).run st) fun X c => c.Valid X ∧ ∀ M sv, X.den M y.id = slotsVal D dt sv →
        sv.length = n → (∀ p ∈ sv, p.2.length = 1) → (∀ p ∈ sv, p.1 = true → ∀ z, p.2 = [z] → Sorted L T t z) →
        ∀ {g : List Val → Option (t.den T)}, (∀ z, g [z] = decodeV L t z) →
        (X.Holds M c ↔ ∀ vs ∈ occupied sv, (g vs).isSome = true) := by
  refine MadeO.bind (MadeO.ofB (slotsOf_made (ss := [L.sort t]) (n := n) (dt := dt) hy)) fun S st1 h1 hS => ?_
  have hS1 := hS _ (Le.refl _)
  have hmap := MadeO.mapM (st := st1) (R := fun (sl : Slot [L.sort t]) X c => c.Valid X ∧ ∀ M b,
      X.den M sl.1.id = .bool b → (b = true → Sorted L T t (X.den M sl.2.1.id)) →
      (X.Holds M c ↔ (b = true → (decodeV L t (X.den M sl.2.1.id)).isSome = true)))
    (f := fun sl => do B.or (← B.not sl.1) (← atomsT L .wf T t (pure sl.2.1))) S fun sl hsl st' h' => by
      have hsc := slotCheck_made ((hS1.1 sl hsl).1.le h') fun st'' h'' =>
        hrec ((buildsVal_pure (hS1.1 sl hsl).2.1).le (h'.trans h''))
      refine hsc.mono fun X c hX h => ⟨h.1, fun M b hb hC => ?_⟩
      have e := den_le (h'.trans (hsc.le.trans hX)) M (hS1.1 sl hsl).2.1.1
      rw [e] at hC ⊢
      exact h.2 M b hb hC
  refine MadeO.bind hmap fun cs st2 h2 hcs => ?_
  have hc2 := hcs _ (Le.refl _)
  have va := B.allT_made (st := st2) (as := cs) fun c hc => by
    obtain ⟨sl, -, h⟩ := forall2_mem_right hc2 c hc
    exact h.1
  refine MadeO.ofB (va.mono fun X c hX hc => ⟨hc.1, fun M sv hyv hn hl hQ g hg => ?_⟩)
  have l2 := va.le.trans hX
  have hSD : SlotsDen X M S sv := (hS X (h2.trans l2)).2.2 M sv hyv hn hl
  rw [hc.2 M]
  refine slots_holds (Q := fun vs => ∃ z, vs = [z] ∧ Sorted L T t z) S sv hSD (fun p hp hb => ?_) cs
    (forall2_imp (fun sl c h b hb hQ' => ?_) (hcs X l2))
  · match p, hl p hp with
    | (b, [z]), _ => exact ⟨z, rfl, hQ _ hp hb z rfl⟩
  · obtain ⟨f, a, ⟨⟩⟩ := sl
    simp only [SlotItems.dens, hg] at hQ' ⊢
    exact h.2 M b hb fun hb' => by obtain ⟨z, hz, hs⟩ := hQ' hb'; cases hz; exact hs

/-- The well-formedness check of a value: what `WfClaim` says, in every table after. -/
theorem wfT_made : (t : Ty) → {st : Interning} → {x : B (Tm (L.sort t))} → {w : SolverModel → Val} → BuildsVal st x w →
    MadeO st ((atomsT L .wf T t x).run st) (WfClaim (L := L) (T := T) t w)
  | .int, _, _, _, _ | .point _, _, _, _, _ | .span, _, _, _, _ => by
    rw [atomsT]
    exact MadeO.ofB ((B.lit_made true).mono fun X c _ h => ⟨h.1, fun M hs => by
      rw [Sorted] at hs; obtain ⟨n, hn⟩ := hs
      simp [Holds, h.2 M, Val.toBool, hn, decodeV]; rfl⟩)
  | .str, _, _, _, _ => by
    rw [atomsT]
    exact MadeO.ofB ((B.lit_made true).mono fun X c _ h => ⟨h.1, fun M hs => by
      rw [Sorted] at hs; obtain ⟨n, hn⟩ := hs
      simp [Holds, h.2 M, Val.toBool, hn, decodeV]; rfl⟩)
  | .bool, _, _, _, _ => by
    rw [atomsT]
    exact MadeO.ofB ((B.lit_made true).mono fun X c _ h => ⟨h.1, fun M hs => by
      rw [Sorted] at hs; obtain ⟨n, hn⟩ := hs
      simp [Holds, h.2 M, Val.toBool, hn, decodeV]; rfl⟩)
  | .dsl k _, st, x, w, hx => by
    cases k
    case fresh =>
      rw [atomsT]
      refine MadeO.bind (MadeO.ofB (hx st (Le.refl _))) fun y st1 _ hy => ?_
      have vl := wfAtom_made (hy _ (Le.refl _)).1
      refine MadeO.ofB (vl.mono fun X c hX hc => ⟨hc.1, fun M hs => ?_⟩)
      rw [Sorted] at hs; obtain ⟨n, hn⟩ := hs
      simp only [Holds, hc.2 M, (hy X (vl.le.trans hX)).2 M, hn, Val.toBool, Val.toInt, decodeV,
        decide_eq_true_eq]
      split <;> simp_all; rfl
    all_goals
      rw [atomsT]
      · exact MadeO.failure
      all_goals intros; simp_all
  | .fn _ _, _, _, _, _ | .param _, _, _, _, _ => by
    rw [atomsT]
    · exact MadeO.failure
    all_goals intros; simp_all
  | .id, st, x, w, hx => by
    rw [atomsT]
    refine MadeO.mk_bind fun dn hf => ?_
    refine MadeO.bind (MadeO.ofB (hx st (Le.refl _))) fun y st1 _ hy => ?_
    refine MadeO.bind (MadeO.ofB (B.is_made (k := 0) (hy _ (Le.refl _)).1)) fun i st2 h2 hi => ?_
    refine MadeO.bind (MadeO.ofB (B.not_made (hi _ (Le.refl _)).1)) fun n st3 h3 hn => ?_
    refine MadeO.bind (MadeO.ofB (B.sel_made (s := .int) (k := 0) (j := 0) ((hy _ (h2.trans h3)).1))) fun e st4 h4 he => ?_
    refine MadeO.bind (MadeO.ofB (wfAtom_made (he _ (Le.refl _)).1)) fun a st6 h6 ha => ?_
    have vo := B.or_made ((hn _ (h4.trans h6)).1) (ha _ (Le.refl _)).1
    refine MadeO.ofB (vo.mono fun X c hX hc => ⟨hc.1, fun M hs => ?_⟩)
    have l6 := vo.le.trans hX
    have l3 := h4.trans (h6.trans l6)
    have l2 := h3.trans l3
    have hyv := (hy X (h2.trans l2)).2 M
    have e1 : X.den M c.id = .bool (!((w M).is (L.dtOf .id) 0) ||
        decide (0 ≤ (M.sel (L.dtOf .id) 0 0 (w M)).toInt)) := by
      rw [hc.2 M, (hn X l3).2 M, (hi X l2).2 M, (ha X l6).2 M, (he X (h6.trans l6)).2 M, hyv]
      simp [Val.toBool, Val.toInt]
    rw [Sorted] at hs
    obtain ⟨d, m, hf', hw⟩ := hs
    rw [hf] at hf'; cases hf'
    have hd := Layout.dtOf_eq hf
    simp only [Holds, e1, hd]
    rcases hw with ⟨m', i', hm⟩ | ⟨s', hs'⟩
    · simp only [hm, Val.is, Val.toBool, decodeV, hf, decodeId]
      by_cases h0 : 0 ≤ m' <;> simp [h0, Val.toInt] <;> rfl
    · simp [hs', Val.is, Val.toBool, decodeV, hf, decodeId]; rfl
  | .adt i as, st, x, w, hx => by
    rw [atomsT]
    refine MadeO.mk_bind fun dn hf => ?_
    refine MadeO.bind (MadeO.ofB (hx st (Le.refl _))) fun y st1 _ hy => ?_
    have hm := wfAlts_made (L := L) (T := T) _ 0 (TypeDecl.altsAt T i as) y (fun a ha t ht y' w' st' _ hy' => wfT_made t hy')
      (hy _ (Le.refl _)).1
    refine hm.mono fun X c hX h => ⟨h.1, fun M hs => ?_⟩
    have hyv := (hy X (hm.le.trans hX)).2 M
    rw [Sorted] at hs
    obtain ⟨d, n, hf', hs⟩ := hs
    rw [hf] at hf'; cases hf'
    have e := h.2 M
    rw [hyv, Layout.dtOf_eq hf] at e
    rw [e hs, decodeV]
    simp only [hf, Option.isSome_map]
  | .tuple ts, st, x, w, hx => by
    rw [atomsT]
    refine MadeO.mk_bind fun dn hf => ?_
    refine MadeO.bind (MadeO.ofB (hx st (Le.refl _))) fun y st1 _ hy => ?_
    have hm := wfFields_made (L := L) (T := T) _ 0 ts y 0 (fun t ht y' w' st' _ hy' => wfT_made t hy')
      (hy _ (Le.refl _)).1
    refine hm.mono fun X c hX h => ⟨h.1, fun M hs => ?_⟩
    have hyv := (hy X (hm.le.trans hX)).2 M
    rw [Sorted] at hs
    obtain ⟨d, n, vals, hf', hw, hs⟩ := hs
    rw [hf] at hf'; cases hf'
    have e := h.2 M vals (by rw [hyv, hw, Layout.dtOf_eq hf]) (by simpa using hs)
    simp only [List.drop_zero] at e
    rw [e, hw, decodeV]
    simp [hf]; rfl
  | .bag t, st, x, w, hx => by
    rw [atomsT]
    rcases hco : L.coll? (.bag t) [t] with _ | ⟨d, n, dt⟩
    · exact MadeO.failure
    refine MadeO.bind (MadeO.ofB (hx st (Le.refl _))) fun y st1 _ hy => ?_
    refine (wfSlots1_made (hy _ (Le.refl _)).1 fun hy' => wfT_made t hy').mono fun X c hX h => ⟨h.1, fun M hs => ?_⟩
    have hyv := (hy X (Made.le (wfSlots1_made (L := L) (T := T) (n := n) (dt := dt) (hy _ (Le.refl _)).1
      fun hy' => wfT_made t hy') |>.trans hX)).2 M
    rw [Sorted] at hs
    obtain ⟨d', n', dt', sv, hco', hsv, hQ⟩ := hs
    rw [hco] at hco'; cases hco'
    obtain ⟨hw, hn, hl⟩ := collView_eq hsv
    rw [decodeV]
    simp only [hco, hsv, Option.bind]
    exact (h.2 M sv (by rw [hyv, hw, Layout.dtOf_eq (Layout.coll?_eq.1 hco).1]) hn hl hQ fun _ => rfl).trans
      (mapM_isSome_iff _ _).symm
  | .list t, st, x, w, hx => by
    rw [atomsT]
    rcases hco : L.coll? (.list t) [t] with _ | ⟨d, n, dt⟩
    · exact MadeO.failure
    refine MadeO.bind (MadeO.ofB (hx st (Le.refl _))) fun y st1 _ hy => ?_
    refine (wfSlots1_made (hy _ (Le.refl _)).1 fun hy' => wfT_made t hy').mono fun X c hX h => ⟨h.1, fun M hs => ?_⟩
    have hyv := (hy X (Made.le (wfSlots1_made (L := L) (T := T) (n := n) (dt := dt) (hy _ (Le.refl _)).1
      fun hy' => wfT_made t hy') |>.trans hX)).2 M
    rw [Sorted] at hs
    obtain ⟨d', n', dt', sv, hco', hsv, hQ⟩ := hs
    rw [hco] at hco'; cases hco'
    obtain ⟨hw, hn, hl⟩ := collView_eq hsv
    rw [decodeV]
    simp only [hco, hsv, Option.bind]
    exact (h.2 M sv (by rw [hyv, hw, Layout.dtOf_eq (Layout.coll?_eq.1 hco).1]) hn hl hQ fun _ => rfl).trans
      (mapM_isSome_iff _ _).symm
  | .table k v, st, x, w, hx => by
    rw [atomsT]
    rcases hco : L.coll? (.table k v) [k, v] with _ | ⟨d, n, dt⟩
    · exact MadeO.failure
    simp only [AtomCheck.wf, Bool.not_true, Bool.or_false, ↓reduceIte]
    split
    case isFalse => exact MadeO.failure
    rename_i hk
    refine MadeO.bind (MadeO.ofB (hx st (Le.refl _))) fun y st1 _ hy => ?_
    refine MadeO.bind (MadeO.ofB (slotsOf_made (ss := [L.sort k, L.sort v]) (n := n) (dt := dt)
      (hy _ (Le.refl _)).1)) fun S st2 h2 hS => ?_
    have hS2 := hS _ (Le.refl _)
    have hmap := MadeO.mapM (st := st2) (R := fun (sl : Slot [L.sort k, L.sort v]) X c => c.Valid X ∧ ∀ M b,
        X.den M sl.1.id = .bool b →
        (b = true → Sorted L T k (X.den M sl.2.1.id) ∧ Sorted L T v (X.den M sl.2.2.1.id)) →
        (X.Holds M c ↔ (b = true → (decodeV L k (X.den M sl.2.1.id)).isSome = true ∧
          (decodeV L v (X.den M sl.2.2.1.id)).isSome = true)))
      (f := fun sl => do
        let ck ← atomsT L .wf T k (pure sl.2.1)
        let cw ← atomsT L .wf T v (pure sl.2.2.1)
        B.or (← B.not sl.1) (← B.and ck cw)) S fun sl hsl st' h' => by
        have hv := hS2.1 sl hsl
        refine MadeO.bind (wfT_made k ((buildsVal_pure hv.2.1).le h')) fun ck st3 h3 hck => ?_
        refine MadeO.bind (wfT_made v ((buildsVal_pure hv.2.2.1).le (h'.trans h3))) fun cw st4 h4 hcw => ?_
        refine MadeO.bind (MadeO.ofB (B.not_made (hv.1.le (h'.trans (h3.trans h4))))) fun nn st5 h5 hn => ?_
        refine MadeO.bind (MadeO.ofB (B.and_made ((hck _ (h4.trans h5)).1) ((hcw _ h5).1))) fun a st6 h6 ha => ?_
        have vo := B.or_made ((hn _ h6).1) (ha _ (Le.refl _)).1
        refine MadeO.ofB (vo.mono fun X c hX hc => ⟨hc.1, fun M b hb hC => ?_⟩)
        have l6 := vo.le.trans hX
        have l2X : st2.tab.Le X := h'.trans (h3.trans (h4.trans (h5.trans (h6.trans l6))))
        have e1 := den_le l2X M hv.2.1.1
        have e2 := den_le l2X M hv.2.2.1.1
        rw [e1, e2] at hC ⊢
        have eo : X.den M c.id = .bool (!(X.den M sl.1.id).toBool || (X.den M a.id).toBool) := by
          rw [hc.2 M, (hn X (h6.trans l6)).2 M]; rfl
        rw [holds_or_not eo hb]
        cases b with
        | false => simp
        | true =>
          simp only [forall_const]
          rw [holds_and ((ha X l6).2 M), (hck X (h4.trans (h5.trans (h6.trans l6)))).2 M (hC rfl).1,
            (hcw X (h5.trans (h6.trans l6))).2 M (hC rfl).2]
    refine MadeO.bind hmap fun cs st3 h3 hcs => ?_
    have hc3 := hcs _ (Le.refl _)
    refine MadeO.bind (MadeO.ofB (B.allT_made (st := st3) (as := cs) fun c hc => by
      obtain ⟨sl, -, h⟩ := forall2_mem_right hc3 c hc
      exact h.1)) fun r st4 h4 hr => ?_
    refine MadeO.bind (MadeO.ofB (distinctT_made S (hS2.1.le (h3.trans h4)))) fun dd st5 h5 hd => ?_
    have va := B.and_made ((hr _ h5).1) (hd _ (Le.refl _)).1
    refine MadeO.ofB (va.mono fun X c hX hc => ⟨hc.1, fun M hs => ?_⟩)
    have l5 := va.le.trans hX
    have l4 := h5.trans l5
    have l3 := h4.trans l4
    have l2 := h3.trans l3
    have hyv := (hy X (h2.trans l2)).2 M
    rw [Sorted] at hs
    obtain ⟨d', n', dt', sv, hco', hsv, hQ⟩ := hs
    rw [hco] at hco'; cases hco'
    obtain ⟨hw, hn, hl⟩ := collView_eq hsv
    have hSD : SlotsDen X M S sv :=
      (hS X l2).2.2 M sv (by rw [hyv, hw, Layout.dtOf_eq (Layout.coll?_eq.1 hco).1]) hn hl
    let f2 : List Val → Option (k.den T × v.den T) := fun
      | [zk, zv] => (decodeV L k zk).bind fun a => (decodeV L v zv).map fun b => (a, b)
      | _ => none
    have hall : (∀ c ∈ cs, X.Holds M c) ↔ ∀ vs ∈ occupied sv, (f2 vs).isSome = true :=
      slots_holds (Q := fun vs => ∃ zk zv, vs = [zk, zv] ∧ Sorted L T k zk ∧ Sorted L T v zv) S sv hSD
        (fun p hp hb => match p, hl p hp with
          | (b, [zk, zv]), _ => ⟨zk, zv, rfl, hQ _ hp hb zk zv rfl⟩) cs
        (forall2_imp (fun sl c h b hb hQ' => by
          obtain ⟨f, a1, a2, ⟨⟩⟩ := sl
          simp only [SlotItems.dens] at hQ' ⊢
          rw [h.2 M b hb fun hb' => by obtain ⟨zk, zv, hz, hk1, hk2⟩ := hQ' hb'; cases hz; exact ⟨hk1, hk2⟩]
          simp only [f2]
          cases decodeV L k (X.den M a1.id) <;> cases decodeV L v (X.den M a2.id) <;> simp) (hcs X l3))
    have hdec : (decodeV (T := T) L (.table k v) (w M)).isSome =
        (((occupied sv).mapM f2).bind (uniqueKeys (Ty.semWith (Dsl.val T) T k).2)).isSome := by
      rw [decodeV]; simp only [hco, hsv]; rfl
    rw [holds_and (hc.2 M), (hr X l4).2 M, hall, (hd X l5).2 M sv hSD, hdec, ← mapM_isSome_iff f2 (occupied sv)]
    cases hm : (occupied sv).mapM f2 with
    | none => simp
    | some es =>
      simp only [Option.isSome_some, true_and, Option.bind_some, uniqueKeys]
      have h2 := forall2_flip (forall2_imp (R' := fun vs e => ∃ zk zv, vs = [zk, zv] ∧ decodeV L k zk = some e.1 ∧
        decodeV L v zv = some e.2) (fun vs e he => by
          match vs, he with
          | [zk, zv], he =>
            obtain ⟨a, ha, he⟩ := Option.bind_eq_some_iff.1 he
            obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 he
            exact ⟨zk, zv, rfl, ha, hb⟩) (mapM_forall2 (f := f2) hm))
      rw [← pairwise_forall2 (p := fun (a b : k.den T × v.den T) => (Ty.semWith (Dsl.val T) T k).2 a.1 b.1 = false ∧
        (Ty.semWith (Dsl.val T) T k).2 b.1 a.1 = false) (fun e vs e' vs' ⟨zk, zv, h1, h2, _⟩ ⟨zk', zv', h1', h2', _⟩ => by
        subst h1 h1'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
        rw [show (zk == zk') = Ty.deq T k e.1 e'.1 from relV_beq k hk _ _ _ _ (decode_rel _ _ _ h2) (decode_rel _ _ _ h2'),
          show (zk' == zk) = Ty.deq T k e'.1 e.1 from relV_beq k hk _ _ _ _ (decode_rel _ _ _ h2') (decode_rel _ _ _ h2)]) h2]
      split <;> simp_all
termination_by t => t.size T

end

/-- An optional builder that yields a value from every state. -/
def OTotal {α : Type} (m : OptionT B α) : Prop := ∀ st, ((m.run st).1).isSome = true

theorem OTotal.bind {α β : Type} {m : OptionT B α} {f : α → OptionT B β} (hm : OTotal m) (hf : ∀ a, OTotal (f a)) :
    OTotal (m >>= f) := by
  intro st
  have h := hm st
  generalize hr : m.run st = r at h
  obtain ⟨o, st'⟩ := r
  cases o with
  | none => cases h
  | some a =>
    have e : (m >>= f).run st = (f a).run st' := by
      rw [OptionT.run_bind, Option.elimM]
      change StateT.run (m.run >>= _) st = _
      rw [StateT.run_bind]
      change ((fun p => StateT.run (Option.elim p.1 (pure none) fun x => (f x).run) p.2) (StateT.run m.run st)) = _
      simp only [StateT.run] at hr ⊢
      rw [hr]
      rfl
    rw [e]
    exact hf a st'

theorem OTotal.lift {α : Type} (b : B α) : OTotal (MonadLiftT.monadLift b : OptionT B α) := fun _ => rfl

theorem OTotal.pure {α : Type} (a : α) : OTotal (Pure.pure a : OptionT B α) := fun _ => rfl

theorem OTotal.mk_some {α : Type} {o : Option α} (h : o.isSome = true) :
    OTotal (OptionT.mk (Pure.pure o : B (Option α))) := fun _ => h

theorem OTotal.mapM {α β : Type} {f : α → OptionT B β} (hf : ∀ a, OTotal (f a)) :
    (l : List α) → OTotal (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact OTotal.pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact OTotal.bind (hf a) fun _ => OTotal.bind (OTotal.mapM hf l) fun _ => OTotal.pure _

/-- Closes a chain of binds of lifted builders. -/
macro "otot" : tactic => `(tactic| repeat (first | exact OTotal.lift _ | exact OTotal.pure _ |
  (refine OTotal.bind ?_ fun _ => ?_)))

end Tazuna.Smt
