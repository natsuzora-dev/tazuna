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

/-- That two slots of flags `f` and `g` are not both occupied with keys `x` and `y` the same. -/
def otherKeyT {s : SmtSort} {t : TermTable} (f g : TmIn t .bool) (x y : TmIn t s) : Grown t (TmIn · .bool) :=
  (G.and f g).bind fun h1 both =>
  (G.eq (x.lift h1) (y.lift h1)).bind fun h2 e =>
  (G.eq (y.lift (h1.trans h2)) (x.lift (h1.trans h2))).bind fun h3 e' =>
  (G.or (e.lift h3) e').bind fun h4 same =>
  (G.and (both.lift (by le_chain)) same).bind fun _ r =>
  G.not r

/-- That no two occupied slots of `S` hold the same key. -/
def distinctT {s1 s2 : SmtSort} : (S : List (Slot [s1, s2])) → {t : TermTable} → SlotsValid t S → Grown t (TmIn · .bool)
  | [], _, _ => G.lit true
  | (f, xs) :: S, _, hv =>
    have hv := slotsValid_cons.1 hv
    (G.allMap S fun hle sl hsl => otherKeyT ⟨f.id, hv.1.1.le hle⟩ ⟨sl.1.id, (hv.2 sl hsl).1.le hle⟩
      ⟨xs.1.id, hv.1.2.1.le hle⟩ ⟨sl.2.1.id, (hv.2 sl hsl).2.1.le hle⟩).bind fun h1 a =>
    (distinctT S (hv.2.le h1)).bind fun h2 r =>
    G.and (a.lift h2) r

/-- A check of a value of sort `s`, which it builds only where it reads it, in any table that keeps `b`. -/
abbrev Check (b : TermTable) (s : SmtSort) := {u : TermTable} → b.Le u → Read u s → Grown u (TmIn · .bool)

/-- What a walk over the fresh ids and counters a value holds asks (`atomsT`): `atom` of each counter and each fresh
id's number, `empty` for a value of a datatype with no constructors, and, where `keyed`, that no two occupied slots of
a table hold the same key, which asks that the keys' `==` is SMT-LIB's `=`. -/
structure AtomCheck (b : TermTable) where
  atom : {u : TermTable} → b.Le u → TmIn u .int → Grown u (TmIn · .bool)
  empty : Bool
  keyed : Bool

def AtomCheck.wf {b : TermTable} : AtomCheck b :=
  ⟨fun _ x => (G.int 0).bind fun h z => G.le z (x.lift h), false, true⟩

/-- The check that every fresh id's number is below the counter `n`. -/
def AtomCheck.names {b : TermTable} (n : TmIn b .int) : AtomCheck b := ⟨fun h x => G.lt x (n.lift h), true, false⟩

/-- The check `f` of a slot's item where the slot's flag holds. -/
def itemCheck {t : TermTable} (flag : TmIn t .bool) (f : {u : TermTable} → t.Le u → Grown u (TmIn · .bool)) :
    Grown t (TmIn · .bool) :=
  (G.not flag).bind fun h1 n =>
  (f h1).bind fun h2 c =>
  G.or (n.lift h2) c

/-- The checks `f` and `g` of a slot's key and value where the slot's flag holds. -/
def entryCheck {t : TermTable} (flag : TmIn t .bool) (f g : {u : TermTable} → t.Le u → Grown u (TmIn · .bool)) :
    Grown t (TmIn · .bool) :=
  (f (.refl t)).bind fun h1 ck =>
  (g h1).bind fun h2 cw =>
  (G.not (flag.lift (h1.trans h2))).bind fun h3 n =>
  (G.and (ck.lift (h2.trans h3)) (cw.lift h3)).bind fun h4 a =>
  G.or (n.lift h4) a

variable {b : TermTable} (W : AtomCheck b)

/-- What `f` asks of the fields from position `j` of constructor `k` of datatype `d`; `f` has, for each field, a
check, which builds the field only where it reads it; none where a field has none. -/
def atomsFieldsMem (d k : Nat) : (ts : List Ty) → ((t : Ty) → t ∈ ts → Option (Check b (L.sort t))) →
    Option (Nat → {u : TermTable} → b.Le u → TmIn u (.dt d) → Grown u (TmIn · .bool))
  | [], _ => some fun _ {_} _ _ => G.lit true
  | t :: ts, f => do
    let c ← f t List.mem_cons_self
    let r ← atomsFieldsMem d k ts fun u h => f u (List.mem_cons_of_mem _ h)
    pure fun j {_} h x =>
      (c h ((Read.of x).sel k j)).bind fun h1 a =>
      (r (j + 1) (h.trans h1) (x.lift h1)).bind fun h2 as =>
      G.and (a.lift h2) as

/-- What `f` asks of the fields of whichever variant from constructor `k` on a value of datatype `d` holds. -/
def atomsAltsMem (d : Nat) : Nat → (vs : List (Alt Ty)) →
    ((a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Option (Check b (L.sort t))) →
    Option ({u : TermTable} → b.Le u → TmIn u (.dt d) → Grown u (TmIn · .bool))
  | _, [], _ => some fun {_} _ _ => G.lit W.empty
  | k, a :: vs, f => do
    let c ← atomsFieldsMem L d k a.tys (f a List.mem_cons_self)
    let r ← atomsAltsMem d (k + 1) vs fun b h => f b (List.mem_cons_of_mem _ h)
    pure fun {_} h x =>
      (c 0 h x).bind fun h1 a =>
      (r (h.trans h1) (x.lift h1)).bind fun h2 as =>
      (G.is d k (x.lift (h1.trans h2))).bind fun h3 i =>
      G.ite i (a.lift (h2.trans h3)) (as.lift h3)

/-- The check `f` of the first item of each slot of a collection. -/
def itemsCheck (d dt n : Nat) {s : SmtSort} (ss : List SmtSort) (f : Check b s) : Check b (.dt d) := fun {u} h x =>
  (x.build (.refl u)).bind fun h1 y =>
  (G.slotsOf d dt n (s :: ss) y).bind fun h2 S =>
  G.allMap S.val fun hle sl hsl => itemCheck ⟨sl.1.id, (S.valid sl hsl).1.le hle⟩ fun h' =>
    f (by le_chain) (.of ⟨sl.2.1.id, (S.valid sl hsl).2.1.le (hle.trans h')⟩)

/-- The checks `fk` and `fw` of each key and value of a table, and where `keyed`, that its keys are distinct. -/
def entriesCheck (keyed : Bool) (d dt n : Nat) {s1 s2 : SmtSort} (fk : Check b s1) (fw : Check b s2) :
    Check b (.dt d) := fun {u} h x =>
  (x.build (.refl u)).bind fun h1 y =>
  (G.slotsOf d dt n [s1, s2] y).bind fun h2 S =>
  (G.allMap S.val fun hle sl hsl => entryCheck ⟨sl.1.id, (S.valid sl hsl).1.le hle⟩
    (fun h' => fk (by le_chain) (.of ⟨sl.2.1.id, (S.valid sl hsl).2.1.le (hle.trans h')⟩))
    (fun h' => fw (by le_chain) (.of ⟨sl.2.2.1.id, (S.valid sl hsl).2.2.1.le (hle.trans h')⟩))).bind fun h3 cs =>
  if keyed then (distinctT S.val (S.valid.le h3)).bind fun h4 r => G.and (cs.lift h4) r else .pure cs

/-- What `W` asks of a value of type `t`; none for a type without a code, or, where `W` is keyed, a table whose keys'
`==` is not SMT-LIB's `=`. Whether there is one is a fact of the layout and the type, decided before anything is
built. -/
def atomsT (T : TypeTable) : (t : Ty) → Option (Check b (L.sort t))
  | .int | .str | .point _ | .span | .bool => some fun {_} _ _ => G.lit true
  | .dsl .fresh _ => some fun {u} h x => (x.build (.refl u)).bind fun h1 y => W.atom (h.trans h1) y
  | .id => (L.find? .id).map fun _ => fun {u} h x =>
    (x.build (.refl u)).bind fun h1 y =>
    (G.is (L.dtOf .id) 0 y).bind fun h2 i =>
    (G.not i).bind fun h3 n =>
    (G.sel (L.dtOf .id) 0 0 (y.lift (h2.trans h3))).bind fun h4 e =>
    (W.atom (by le_chain) e).bind fun h5 a =>
    G.or (n.lift (h4.trans h5)) a
  | .adt i as => do
    let _ ← L.find? (.adt i as)
    let f ← atomsAltsMem L W (L.dtOf (.adt i as)) 0 (TypeDecl.altsAt T i as) fun _ _ t _ => atomsT T t
    pure fun {u} h x => (x.build (.refl u)).bind fun h1 y => f (h.trans h1) y
  | .tuple ts => do
    let _ ← L.find? (.tuple ts)
    let f ← atomsFieldsMem L (L.dtOf (.tuple ts)) 0 ts fun t _ => atomsT T t
    pure fun {u} h x => (x.build (.refl u)).bind fun h1 y => f 0 (h.trans h1) y
  | .bag t => match L.coll? (.bag t) [t], atomsT T t with
    | some (_, n, dt), some f => some (itemsCheck (L.dtOf (.bag t)) dt n [] f)
    | _, _ => none
  | .list t => match L.coll? (.list t) [t], atomsT T t with
    | some (_, n, dt), some f => some (itemsCheck (L.dtOf (.list t)) dt n [] f)
    | _, _ => none
  | .table k w => match L.coll? (.table k w) [k, w], atomsT T k, atomsT T w with
    | some (_, n, dt), some fk, some fw =>
      if k.eqable T || !W.keyed then some (entriesCheck W.keyed (L.dtOf (.table k w)) dt n fk fw) else none
    | _, _, _ => none
  | _ => none
termination_by t => t.size T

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
variable {st : TermTable}

mutual
theorem Val.tm_made : (w : Val) → {st : TermTable} → Made st (Val.tm w st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = w
  | .int n, _ => B.int_made n
  | .bool b, _ => B.lit_made b
  | .str s, _ => B.str_made s
  | .ctor d k args, _ => Made.bind' (Val.tms_made args) fun _ _ _ hxs => by
      have hc := B.ctor_made (d := d) (k := k) (hxs _ (Le.refl _)).1
      exact hc.mono fun T _ hT h => ⟨h.1, fun M => by rw [h.2 M, (hxs T (hc.le.trans hT)).2 M]⟩
theorem Val.tms_made : (ws : List Val) → {st : TermTable} →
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

/-- What the well-formedness check of a value of type `t` claims at `X`: in every model where the value `w` is in `t`'s
sort, it holds exactly where the value decodes. -/
def WfClaim (t : Ty) (w : SolverModel → Val) (X : TermTable) (c : Tm .bool) : Prop :=
  ∀ M, Sorted L T t (w M) → (X.Holds M c ↔ (decodeV (T := T) L t (w M)).isSome = true)

theorem wfFields_keeps {b : TermTable} (d k : Nat) : (ts : List Ty) →
    {f : (t : Ty) → t ∈ ts → Option (Check b (L.sort t))} →
    {g : Nat → {u : TermTable} → b.Le u → TmIn u (.dt d) → Grown u (TmIn · .bool)} → atomsFieldsMem L d k ts f = some g →
    (∀ t (ht : t ∈ ts) p, f t ht = some p → ∀ {u : TermTable} (h : b.Le u) {y : Read u (L.sort t)} {w},
      y.Gives w → (p h y).Keeps fun X c => WfClaim (L := L) (T := T) t w X c.tm) →
    (j : Nat) → {u : TermTable} → (h : b.Le u) → (x : TmIn u (.dt d)) →
    (g j h x).Keeps fun X c => ∀ M vs, X.den M x.id = .ctor d k vs →
      SortedVs L T ts (vs.drop j) → (X.Holds M c.tm ↔ (decodeVs (T := T) L ts (vs.drop j)).isSome = true)
  | [], f, g, hg, _, j, _, _, x => by
    simp only [atomsFieldsMem, Option.some.injEq] at hg; subst hg
    refine (G.lit_holds true).mono fun X _ hc M vs _ hs => iff_of_true ((hc M).2 rfl) ?_
    cases hd : vs.drop j with
    | nil => rfl
    | cons _ _ => rw [hd] at hs; exact hs.elim
  | t :: ts, f, g, hg, hf, j, _, h, x => by
    simp only [atomsFieldsMem, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨p, hp, q, hq, rfl⟩ := hg
    refine Grown.Keeps.bind (hf t List.mem_cons_self p hp h ((Read.gives_of x).sel k j)) fun h1 a ha => ?_
    refine Grown.Keeps.bind (wfFields_keeps d k ts hq (fun u hu => hf u (List.mem_cons_of_mem _ hu)) (j + 1)
      (h.trans h1) (x.lift h1)) fun h2 as has => ?_
    refine (G.and_holds _ _).mono fun X hX hr M vs hxv hs => ?_
    have l2 := (G.and _ _).le.trans hX
    cases hd : vs.drop j with
    | nil => rw [hd] at hs; exact hs.elim
    | cons w ws =>
      rw [hd] at hs
      obtain ⟨hw, hws⟩ := hs
      have hj : vs[j]? = some w := by
        have := List.getElem?_drop (xs := vs) (i := j) (j := 0); rw [hd] at this; simpa using this.symm
      have hj1 : vs.drop (j + 1) = ws := by rw [← List.drop_drop, hd]; rfl
      have hsel : M.sel d k j (x.den M) = w := by
        rw [← x.den_at (h1.trans (h2.trans l2)) M, hxv]; simp [hj]
      have e1 := ha X (h2.trans l2) M (by show Sorted L T t (M.sel d k j (x.den M)); rw [hsel]; exact hw)
      have e2 := has X l2 M vs hxv (hj1 ▸ hws)
      dsimp only at e1; rw [hsel] at e1; rw [hj1] at e2
      rw [hr M, TmIn.lift_tm, e1, e2]
      simp only [decodeVs, decodesMem]
      cases decodeV L t w <;> cases decodesMem ts ws (fun t _ => decodeV (T := T) L t) <;> simp <;> rfl

theorem wfAlts_keeps {b : TermTable} (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) →
    {f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Option (Check b (L.sort t))} →
    {g : {u : TermTable} → b.Le u → TmIn u (.dt d) → Grown u (TmIn · .bool)} → atomsAltsMem L .wf d k vs f = some @g →
    (∀ a (ha : a ∈ vs) t (ht : t ∈ a.tys) p, f a ha t ht = some p → ∀ {u : TermTable} (h : b.Le u)
      {y : Read u (L.sort t)} {w}, y.Gives w → (p h y).Keeps fun X c => WfClaim (L := L) (T := T) t w X c.tm) →
    {u : TermTable} → (h : b.Le u) → (x : TmIn u (.dt d)) →
    (g h x).Keeps fun X c => ∀ M, SortedAlts L T d k vs (X.den M x.id) →
      (X.Holds M c.tm ↔ (decodeAlts (T := T) L d k vs (X.den M x.id)).isSome = true)
  | _, [], f, g, hg, _, _, _, x => by
    simp only [atomsAltsMem, Option.some.injEq] at hg; subst hg
    exact (G.lit_holds false).mono fun X _ hc M _ => iff_of_false (fun h => nomatch (hc M).1 h)
      (by simp [decodeAlts, decodeAltsMem])
  | k, a :: vs, f, g, hg, hf, _, h, x => by
    simp only [atomsAltsMem, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg
    obtain ⟨p, hp, q, hq, rfl⟩ := hg
    refine Grown.Keeps.bind (wfFields_keeps d k a.tys hp (hf a List.mem_cons_self) 0 h x) fun h1 c hc => ?_
    refine Grown.Keeps.bind (wfAlts_keeps d (k + 1) vs hq (fun b hb => hf b (List.mem_cons_of_mem _ hb))
      (h.trans h1) (x.lift h1)) fun h2 r hr => ?_
    refine Grown.Keeps.bind (G.is_keeps _) fun h3 i hi => ?_
    refine (G.ite_holds _ _ _).mono fun X hX ho M hs => ?_
    have l3 := (G.ite _ _ _).le.trans hX
    have hiM : X.Holds M i.tm ↔ (X.den M x.id).is d k = true := by
      rw [Holds, show X.den M i.tm.id = _ from hi X l3 M]; rfl
    obtain ⟨k', vals, hw, hs⟩ := hs
    rw [ho M, hiM, TmIn.lift_tm, TmIn.lift_tm, hw]
    rcases hs with ⟨rfl, hs⟩ | ⟨hne, hs⟩
    · have e := hc X (h2.trans (h3.trans l3)) M vals hw (by simpa using hs)
      simp only [List.drop_zero] at e
      simp only [Val.is, beq_self_eq_true, Bool.and_self, forall_const, not_true_eq_false, false_imp_iff, and_true, e,
        decodeAlts, decodeAltsMem, and_self, ite_true]
      erw [isSome_map]
    · have e := hr X (h3.trans l3) M hs
      rw [TmIn.lift_id, hw] at e
      simp only [Val.is, beq_self_eq_true, Bool.true_and, beq_iff_eq, hne, false_imp_iff, not_false_eq_true, true_and,
        forall_const, e, decodeAlts, decodeAltsMem, and_false, ite_false]
      erw [isSome_map]
      exact Iff.rfl

/-- What holds of the items of every slot whose flag holds holds of the occupied slots' items. -/
theorem slots_all {ss : List SmtSort} {X : TermTable} {M : SolverModel} {P : List Val → Prop} :
    (S : List (Slot ss)) → (sv : List (Bool × List Val)) → SlotsDen X M S sv →
    ((∀ sl ∈ S, X.Holds M sl.1 → P (sl.2.dens X M)) ↔ ∀ vs ∈ occupied sv, P vs)
  | [], [], _ => by simp [occupied]
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hxs, hS⟩ => by
    have ih := slots_all (P := P) S sv hS
    rw [List.forall_mem_cons, ih]
    simp only [Holds, hf, hxs, Val.toBool]
    cases b <;> simp [occupied]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- Checks `cs` of the slots, each of which holds where its slot's flag fails and else exactly where `R` holds of what
the slot's items stand for: they all hold exactly where `R` holds of each of the `ys` the occupied slots stand for. -/
theorem slots_rel {α : Type} {ss : List SmtSort} {X : TermTable} {M : SolverModel} {E : α → List Val → Prop}
    {R : α → Prop} : (S : List (Slot ss)) → (sv : List (Bool × List Val)) → SlotsDen X M S sv → (ys : List α) →
    Holds2 E ys sv → (cs : List (Tm .bool)) → Forall2 (fun sl c => (¬ X.Holds M sl.1 → X.Holds M c) ∧
      (X.Holds M sl.1 → ∀ y, E y (sl.2.dens X M) → (X.Holds M c ↔ R y))) S cs →
    ((∀ c ∈ cs, X.Holds M c) ↔ ∀ y ∈ ys, R y)
  | [], [], _, ys, hy, [], _ => by
    cases ys with
    | nil => simp
    | cons => exact hy.elim
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hxs, hS⟩, ys, hy, c :: cs, ⟨⟨h0, h1⟩, hcs⟩ => by
    simp only [Holds, hf, hxs, Val.toBool] at h0 h1
    cases b with
    | false =>
      rw [List.forall_mem_cons, slots_rel S sv hS ys (by simpa [Holds2, occupied] using hy) cs hcs]
      exact ⟨fun h => h.2, fun h => ⟨h0 (by simp), h⟩⟩
    | true =>
      have hy' : Forall2 E ys (vs :: occupied sv) := by simpa [Holds2, occupied] using hy
      match ys, hy' with
      | y :: ys, ⟨hy1, hy2⟩ =>
        rw [List.forall_mem_cons, List.forall_mem_cons, slots_rel S sv hS ys hy2 cs hcs]
        exact and_congr (h1 rfl y hy1) Iff.rfl
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => h.elim
  | [], [], _, _, _, _ :: _, h | _ :: _, _ :: _, _, _, _, [], h => h.elim

theorem otherKeyT_holds {s : SmtSort} {t : TermTable} (f g : TmIn t .bool) (x y : TmIn t s) :
    (otherKeyT f g x y).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ (X.Holds M f.tm → X.Holds M g.tm →
      (X.den M x.id == X.den M y.id) = false ∧ (X.den M y.id == X.den M x.id) = false)) := by
  unfold otherKeyT
  refine Grown.Keeps.bind (G.and_holds _ _) fun h1 bo hb => ?_
  refine Grown.Keeps.bind (G.eq_keeps _ _) fun h2 e he => ?_
  refine Grown.Keeps.bind (G.eq_keeps _ _) fun h3 e' he' => ?_
  refine Grown.Keeps.bind (G.or_holds _ _) fun h4 o ho => ?_
  refine Grown.Keeps.bind (G.and_holds _ _) fun h5 r hr => ?_
  refine (G.not_holds _).mono fun X hX hc M => ?_
  have l5 := (G.not _).le.trans hX
  have e1 : X.Holds M e.tm ↔ (X.den M x.id == X.den M y.id) = true := by
    rw [Holds, show X.den M e.tm.id = _ from he X (by le_chain) M]; rfl
  have e2 : X.Holds M e'.tm ↔ (X.den M y.id == X.den M x.id) = true := by
    rw [Holds, show X.den M e'.tm.id = _ from he' X (by le_chain) M]; rfl
  rw [hc M, hr X l5 M, TmIn.lift_tm, hb X (by le_chain) M, ho X (by le_chain) M, TmIn.lift_tm, e1, e2,
    ← Bool.not_eq_true, ← Bool.not_eq_true]
  constructor
  · exact fun h hf hg => ⟨fun e => h ⟨⟨hf, hg⟩, .inl e⟩, fun e => h ⟨⟨hf, hg⟩, .inr e⟩⟩
  · exact fun h ⟨⟨hf, hg⟩, e⟩ => e.elim (h hf hg).1 (h hf hg).2

theorem distinctT_holds {s1 s2 : SmtSort} : (S : List (Slot [s1, s2])) → {t : TermTable} → (hv : SlotsValid t S) →
    (distinctT S hv).Keeps fun X c => ∀ M sv, SlotsDen X M S sv →
      (X.Holds M c.tm ↔ (occupied sv).Pairwise fun a b =>
        ∀ ka ∈ a.head?, ∀ kb ∈ b.head?, (ka == kb) = false ∧ (kb == ka) = false)
  | [], _, _ => (G.lit_holds true).mono fun X _ hc M sv hS => iff_of_true ((hc M).2 rfl) (by
      cases sv with
      | nil => exact .nil
      | cons => exact hS.elim)
  | (f, xs) :: S, t, hv => by
    unfold distinctT
    refine Grown.Keeps.bind (G.allMap_iff (fun (sl : Slot [s1, s2]) X M => X.Holds M f → X.Holds M sl.1 →
      (X.den M xs.1.id == X.den M sl.2.1.id) = false ∧ (X.den M sl.2.1.id == X.den M xs.1.id) = false) _ _
      fun sl _ _ _ => otherKeyT_holds _ _ _ _) fun h1 a ha => ?_
    refine Grown.Keeps.bind (distinctT_holds S _) fun h2 r hr => ?_
    refine (G.and_holds _ _).mono fun X hX hc M sv hS => ?_
    have l2 := (G.and _ _).le.trans hX
    match sv, hS with
    | (b, vs) :: sv, ⟨hf, hxs, hS⟩ =>
      have hall := slots_all (P := fun q => ∀ kb ∈ q.head?, (X.den M xs.1.id == kb) = false ∧
        (kb == X.den M xs.1.id) = false) S sv hS
      rw [hc M, TmIn.lift_tm, ha X (h2.trans l2) M, hr X l2 M sv hS]
      subst hxs
      have hsw : (∀ sl ∈ S, X.Holds M f → X.Holds M sl.1 → (X.den M xs.1.id == X.den M sl.2.1.id) = false ∧
          (X.den M sl.2.1.id == X.den M xs.1.id) = false) ↔ (b = true → ∀ q ∈ occupied sv, ∀ kb ∈ q.head?,
          (X.den M xs.1.id == kb) = false ∧ (kb == X.den M xs.1.id) = false) := by
        rw [← hall]
        simp only [Holds, hf, Val.toBool, SlotItems.dens, List.head?_cons, Option.mem_def, Option.some.injEq,
          forall_eq']
        exact ⟨fun h hb sl hsl => h sl hsl hb, fun h sl hsl hb => h hb sl hsl⟩
      rw [hsw]
      cases b <;> simp [occupied, List.pairwise_cons, SlotItems.dens]

/-- A slot's check holds where its flag holds only if its item's does. -/
theorem itemCheck_keeps {t : TermTable} {flag : TmIn t .bool}
    {f : {u : TermTable} → t.Le u → Grown u (TmIn · .bool)} {Q : TermTable → Tm .bool → Prop}
    (hf : ∀ {u : TermTable} (h : t.Le u), (f h).Keeps fun X c => Q X c.tm) :
    (itemCheck flag f).Keeps fun X r => ∃ c, Q X c ∧ ∀ M, (X.Holds M r.tm ↔ (X.Holds M flag.tm → X.Holds M c)) := by
  unfold itemCheck
  refine Grown.Keeps.bind (G.not_holds _) fun h1 n hn => ?_
  refine Grown.Keeps.bind (hf h1) fun h2 c hc => ?_
  refine (G.or_holds _ _).mono fun X hX hr => ?_
  have l2 := (G.or _ _).le.trans hX
  exact ⟨c.tm, hc X l2, fun M => by
    rw [hr M, TmIn.lift_tm, hn X (h2.trans l2) M]
    exact Classical.or_iff_not_imp_left.trans (imp_congr_left Classical.not_not)⟩

theorem entryCheck_keeps {t : TermTable} {flag : TmIn t .bool}
    {f g : {u : TermTable} → t.Le u → Grown u (TmIn · .bool)} {P Q : TermTable → Tm .bool → Prop}
    (hf : ∀ {u : TermTable} (h : t.Le u), (f h).Keeps fun X c => P X c.tm)
    (hg : ∀ {u : TermTable} (h : t.Le u), (g h).Keeps fun X c => Q X c.tm) :
    (entryCheck flag f g).Keeps fun X r => ∃ a c, P X a ∧ Q X c ∧
      ∀ M, (X.Holds M r.tm ↔ (X.Holds M flag.tm → X.Holds M a ∧ X.Holds M c)) := by
  unfold entryCheck
  refine Grown.Keeps.bind (hf _) fun h1 ck hck => ?_
  refine Grown.Keeps.bind (hg _) fun h2 cw hcw => ?_
  refine Grown.Keeps.bind (G.not_holds _) fun h3 n hn => ?_
  refine Grown.Keeps.bind (G.and_holds _ _) fun h4 a ha => ?_
  refine (G.or_holds _ _).mono fun X hX hr => ?_
  have l4 := (G.or _ _).le.trans hX
  exact ⟨ck.tm, cw.tm, hck X (by le_chain), hcw X (by le_chain), fun M => by
    rw [hr M, TmIn.lift_tm, hn X (h4.trans l4) M, ha X l4 M]
    exact Classical.or_iff_not_imp_left.trans (imp_congr_left Classical.not_not)⟩

theorem wfAtom_keeps {b u : TermTable} (h : b.Le u) (y : TmIn u .int) :
    (AtomCheck.wf.atom h y).Keeps fun X a => ∀ M, (X.Holds M a.tm ↔ 0 ≤ (X.den M y.id).toInt) := by
  dsimp only [AtomCheck.wf]
  refine Grown.Keeps.bind (G.int_keeps 0) fun h1 z hz => (G.le_keeps _ _).mono fun X hX ha M => ?_
  simp [Holds, TmIn.tm, ha M, hz X ((Grown.le _).trans hX) M, Val.toBool, Val.toInt]

/-- The counter `n` in the model `M`: the bound its names check asks of fresh ids. -/
noncomputable def TmIn.bound {b : TermTable} (n : TmIn b .int) (M : SolverModel) : Nat := (n.den M).toInt.toNat

theorem TmIn.bound_eq {b X : TermTable} (n : TmIn b .int) (h : b.Le X) {M : SolverModel} {N : Nat}
    (hn : X.den M n.id = .int (N : Int)) : n.bound M = N := by
  rw [TmIn.bound, ← n.den_at h M, hn]; rfl

theorem namesAtom_keeps {b u : TermTable} (n : TmIn b .int) (h : b.Le u) (y : TmIn u .int) :
    ((AtomCheck.names n).atom h y).Keeps fun X a => ∀ M (m : Nat), X.den M y.id = .int (m : Int) →
      (X.Holds M a.tm ↔ m < n.bound M) :=
  (G.lt_keeps _ _).mono fun X hX ha M m hm => by
    simp only [Holds, TmIn.tm]
    rw [ha M, hm, TmIn.lift_id, n.den_at (h.trans ((Grown.le _).trans hX)) M]
    simp only [Val.toBool, Val.toInt, TmIn.bound, Int.lt_toNat]
    exact decide_eq_true_iff

/-- The check of the first items of a collection's slots: where `E` relates every occupied slot's to one of `ys`, it
holds exactly where `R` holds of each, as each item's check does. -/
theorem itemsCheck_keeps {α : Type} {b u : TermTable} {d dt n : Nat} {s : SmtSort} {ss : List SmtSort}
    {f : Check b s} (h : b.Le u) {x : Read u (.dt d)} {w : SolverModel → Val} (hx : x.Gives w) {E : α → Val → Prop} {R : SolverModel → α → Prop}
    (hf : ∀ {u : TermTable} (h : b.Le u) (y : TmIn u s),
      (f h (.of y)).Keeps fun X c => ∀ M a, E a (X.den M y.id) → (X.Holds M c.tm ↔ R M a)) :
    (itemsCheck d dt n ss f h x).Keeps fun X c => ∀ M sv ys, w M = slotsVal d dt sv → sv.length = n →
      (∀ p ∈ sv, p.2.length = ss.length + 1) → Holds2 (fun y vs => ∀ z ∈ vs.head?, E y z) ys sv →
      (X.Holds M c.tm ↔ ∀ y ∈ ys, R M y) := by
  unfold itemsCheck
  refine Grown.Keeps.bind (hx _) fun h1 y hy => ?_
  refine Grown.Keeps.bind (G.slotsOf_keeps _) fun h2 S hS => ?_
  refine Grown.Keeps.bind (G.mapT_keeps (R := fun (sl : Slot (s :: ss)) X c => ∀ M, (¬ X.Holds M sl.1 → X.Holds M c) ∧
      (X.Holds M sl.1 → ∀ a, E a (X.den M sl.2.1.id) → (X.Holds M c ↔ R M a))) _ _
    fun sl hsl _ hle => (itemCheck_keeps (Q := fun X c => ∀ M a, E a (X.den M sl.2.1.id) → (X.Holds M c ↔ R M a))
      fun h' => hf _ _).mono fun X _ ⟨c, hc, hr⟩ M => ⟨fun hn => (hr M).2 fun hy => absurd hy hn, fun hy a ha =>
        (hr M).trans ⟨fun h => (hc M a ha).1 (h hy), fun h _ => (hc M a ha).2 h⟩⟩) fun h3 cs hcs => ?_
  refine (G.allT_holds _ _).mono fun X hX hr M sv ys hw hl h1' hh => ?_
  have l3 := (G.allT _ _).le.trans hX
  have hSD := (hS X (h3.trans l3)).2 M sv (by rw [hy X (h2.trans (h3.trans l3)) M trivial, hw]) hl h1'
  rw [hr M]
  refine slots_rel S.val sv hSD ys hh cs.val
    (forall2_imp (fun sl c h => ⟨(h M).1, fun hy a ha => (h M).2 hy a (ha _ rfl)⟩)
    (hcs X l3))

/-- The check of a table's slots: `itemsCheck_keeps` of its keys and values, and where `keyed`, whether its occupied
slots' keys are distinct. -/
theorem entriesCheck_keeps {α : Type} {b u : TermTable} {d dt n : Nat} {keyed : Bool} {s1 s2 : SmtSort} {fk : Check b s1}
    {fw : Check b s2} (h : b.Le u) {x : Read u (.dt d)} {w : SolverModel → Val} (hx : x.Gives w)
    {E1 E2 : α → Val → Prop} {R1 R2 : SolverModel → α → Prop}
    (hk : ∀ {u : TermTable} (h : b.Le u) (y : TmIn u s1),
      (fk h (.of y)).Keeps fun X c => ∀ M a, E1 a (X.den M y.id) → (X.Holds M c.tm ↔ R1 M a))
    (hv : ∀ {u : TermTable} (h : b.Le u) (y : TmIn u s2),
      (fw h (.of y)).Keeps fun X c => ∀ M a, E2 a (X.den M y.id) → (X.Holds M c.tm ↔ R2 M a)) :
    (entriesCheck keyed d dt n fk fw h x).Keeps fun X c => ∀ M sv ys, w M = slotsVal d dt sv → sv.length = n →
      (∀ p ∈ sv, p.2.length = 2) → Holds2 (fun y vs => ∃ z z', vs = [z, z'] ∧ E1 y z ∧ E2 y z') ys sv →
      (X.Holds M c.tm ↔ (∀ y ∈ ys, R1 M y ∧ R2 M y) ∧ (keyed = true → (occupied sv).Pairwise fun a b =>
        ∀ ka ∈ a.head?, ∀ kb ∈ b.head?, (ka == kb) = false ∧ (kb == ka) = false)) := by
  unfold entriesCheck
  refine Grown.Keeps.bind (hx _) fun h1 y hy => ?_
  refine Grown.Keeps.bind (G.slotsOf_keeps _) fun h2 S hS => ?_
  have hcs : (G.allMap S.val fun hle sl hsl => entryCheck ⟨sl.1.id, (S.valid sl hsl).1.le hle⟩
      (fun h' => fk (by le_chain) (.of ⟨sl.2.1.id, (S.valid sl hsl).2.1.le (hle.trans h')⟩))
      (fun h' => fw (by le_chain) (.of ⟨sl.2.2.1.id, (S.valid sl hsl).2.2.1.le (hle.trans h')⟩))).Keeps
      fun X c => ∀ M sv ys, SlotsDen X M S.val sv →
        Holds2 (fun y vs => ∃ z z', vs = [z, z'] ∧ E1 y z ∧ E2 y z') ys sv →
        (X.Holds M c.tm ↔ ∀ y ∈ ys, R1 M y ∧ R2 M y) := by
    refine Grown.Keeps.bind (G.mapT_keeps (R := fun (sl : Slot [s1, s2]) X c => ∀ M,
        (¬ X.Holds M sl.1 → X.Holds M c) ∧ (X.Holds M sl.1 → ∀ a, E1 a (X.den M sl.2.1.id) →
          E2 a (X.den M sl.2.2.1.id) → (X.Holds M c ↔ R1 M a ∧ R2 M a))) _ _
      fun sl hsl _ hle => (entryCheck_keeps (P := fun X c => ∀ M a, E1 a (X.den M sl.2.1.id) → (X.Holds M c ↔ R1 M a))
        (Q := fun X c => ∀ M a, E2 a (X.den M sl.2.2.1.id) → (X.Holds M c ↔ R2 M a)) (fun h' => hk _ _) fun h' => hv _ _).mono
        fun X _ ⟨c, c', hc, hc', hr⟩ M => ⟨fun hn => (hr M).2 fun hy => absurd hy hn, fun hy a ha ha' =>
          (hr M).trans ⟨fun h => ⟨(hc M a ha).1 (h hy).1, (hc' M a ha').1 (h hy).2⟩,
            fun h _ => ⟨(hc M a ha).2 h.1, (hc' M a ha').2 h.2⟩⟩⟩) fun h3 cs hcs => ?_
    refine (G.allT_holds _ _).mono fun X hX hr M sv ys hSD hh => ?_
    rw [hr M]
    refine slots_rel S.val sv hSD ys hh cs.val (forall2_imp (fun sl c h => ⟨(h M).1,
      fun hy a ⟨z, z', hz, ha, ha'⟩ => ?_⟩) (hcs X ((G.allT _ _).le.trans hX)))
    obtain ⟨_, _, _, ⟨⟩⟩ := sl
    simp only [SlotItems.dens, List.cons.injEq, and_true] at hz
    exact (h M).2 hy a (hz.1 ▸ ha) (hz.2 ▸ ha')
  refine Grown.Keeps.bind hcs fun h3 cs hcs => ?_
  have hSD : ∀ {X : TermTable}, _ → ∀ M sv, w M = slotsVal d dt sv → sv.length = n → (∀ p ∈ sv, p.2.length = 2) →
      SlotsDen X M S.val sv := fun {X} l3 M sv hw hl h1' =>
    (hS X (h3.trans l3)).2 M sv (by rw [hy X (h2.trans (h3.trans l3)) M trivial, hw]) hl h1'
  cases keyed with
  | false =>
    exact fun X l3 M sv ys hw hl h1' hh => (hcs X l3 M sv ys (hSD l3 M sv hw hl h1') hh).trans
      ⟨fun h => ⟨h, nofun⟩, fun h => h.1⟩
  | true =>
    rw [ite_eq_left rfl]
    refine Grown.Keeps.bind (distinctT_holds _ _) fun h4 r hr => ?_
    refine (G.and_holds _ _).mono fun X hX hc M sv ys hw hl h1' hh => ?_
    have l4 := (G.and _ _).le.trans hX
    have hS' := hSD (h4.trans l4) M sv hw hl h1'
    rw [hc M, TmIn.lift_tm, hcs X (h4.trans l4) M sv ys hS' hh, hr X l4 M sv hS']
    exact and_congr Iff.rfl ⟨fun h _ => h, fun h => h rfl⟩

/-- The checks of a one-item collection's slots: exact for whether every occupied slot's item decodes. -/
theorem wfItems_keeps {t : Ty} {b u : TermTable} {d dt n : Nat} {f : Check b (L.sort t)} (h : b.Le u)
    {x : Read u (.dt d)} {w : SolverModel → Val} (hx : x.Gives w)
    (hrec : ∀ {u : TermTable} (h : b.Le u) {y : Read u (L.sort t)} {w}, y.Gives w →
      (f h y).Keeps fun X c => WfClaim (L := L) (T := T) t w X c.tm) :
    (itemsCheck d dt n [] f h x).Keeps fun X c => ∀ M sv, w M = slotsVal d dt sv → sv.length = n →
      (∀ p ∈ sv, p.2.length = 1) → (∀ p ∈ sv, p.1 = true → ∀ z, p.2 = [z] → Sorted L T t z) →
      ∀ {g : List Val → Option (t.den T)}, (∀ z, g [z] = decodeV L t z) →
      (X.Holds M c.tm ↔ ∀ vs ∈ occupied sv, (g vs).isSome = true) := by
  refine (itemsCheck_keeps (α := List Val) (E := fun vs z => vs = [z] ∧ Sorted L T t z)
    (R := fun _ vs => ∀ z, vs = [z] → (decodeV (T := T) L t z).isSome = true) h hx fun h y =>
      (hrec h (Read.gives_of y)).mono fun X hX hc M vs ⟨hv, hs⟩ => ?_).mono fun X _ hc M sv hw hl h1 hQ g hg => ?_
  · have e := y.den_at ((Grown.le _).trans hX) M
    rw [e] at hs hv
    refine (hc M hs).trans ⟨fun h z hz => ?_, fun h => h _ hv⟩
    cases hv.symm.trans hz; exact h
  · refine (hc M sv (occupied sv) hw hl h1 (forall2_refl_of fun vs hvs => ?_)).trans
      (forall₂_congr fun vs hvs => ?_)
    all_goals
      obtain ⟨⟨b, vs'⟩, hp, hb⟩ := List.mem_filterMap.1 hvs
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq] at hb
      subst hb
      match vs', h1 _ hp with
      | [z], _ => first | exact fun _ hz => by cases hz; exact ⟨rfl, hQ _ hp rfl z rfl⟩ | simp [hg]

/-- The well-formedness check of a value: what `WfClaim` says, in every table after. -/
theorem wfT_keeps {b : TermTable} : (t : Ty) → ∀ f, atomsT (b := b) L .wf T t = some f → ∀ {u : TermTable} (h : b.Le u)
    {x : Read u (L.sort t)} {w : SolverModel → Val}, x.Gives w →
    (f h x).Keeps fun X c => WfClaim (L := L) (T := T) t w X c.tm
  | .int, g, hg, _, _, _, _, _ | .point _, g, hg, _, _, _, _, _ | .span, g, hg, _, _, _, _, _
  | .str, g, hg, _, _, _, _, _ | .bool, g, hg, _, _, _, _, _ => by
    simp only [atomsT, Option.some.injEq] at hg; subst hg
    refine (G.lit_holds true).mono fun X _ hc M hs => iff_of_true ((hc M).2 rfl) ?_
    rw [Sorted] at hs; obtain ⟨n, hn⟩ := hs
    rw [hn, decodeV]; rfl
  | .dsl k _, g, hg, _, h, x, w, hx => by
    cases k
    case fresh =>
      simp only [atomsT, Option.some.injEq] at hg; subst hg
      refine Grown.Keeps.bind (hx _) fun h1 y hy => ?_
      refine (wfAtom_keeps _ y).mono fun X hX hc M hs => ?_
      rw [Sorted] at hs; obtain ⟨n, hn⟩ := hs
      rw [hc M, hy X ((Grown.le _).trans hX) M trivial, hn, decodeV]
      simp only [Val.toInt]
      split <;> simp_all; rfl
    all_goals simp [atomsT] at hg
  | .fn _ _, g, hg, _, _, _, _, _ | .param _, g, hg, _, _, _, _, _ => by simp [atomsT] at hg
  | .id, g, hg, _, h, x, w, hx => by
    simp only [atomsT, Option.map_eq_some_iff] at hg
    obtain ⟨dn, hf, rfl⟩ := hg
    refine Grown.Keeps.bind (hx _) fun h1 y hy => ?_
    refine Grown.Keeps.bind (G.is_keeps _) fun h2 i hi => ?_
    refine Grown.Keeps.bind (G.not_holds _) fun h3 n hn => ?_
    refine Grown.Keeps.bind (G.sel_keeps _) fun h4 e he => ?_
    refine Grown.Keeps.bind (wfAtom_keeps _ e) fun h5 a ha => ?_
    refine (G.or_holds _ _).mono fun X hX hc M hs => ?_
    have l5 := (G.or _ _).le.trans hX
    have hyv := hy X (by le_chain) M trivial
    have hiM : X.Holds M i.tm ↔ (w M).is (L.dtOf .id) 0 = true := by
      rw [Holds, show X.den M i.tm.id = _ from hi X (by le_chain) M, hyv]; rfl
    rw [hc M, TmIn.lift_tm, hn X (by le_chain) M, hiM, ha X l5 M, he X (h5.trans l5) M, TmIn.lift_id, hyv]
    rw [Sorted] at hs
    obtain ⟨d, m, hf', hw⟩ := hs
    rw [hf] at hf'; cases hf'
    have hd := Layout.dtOf_eq hf
    simp only [hd]
    rcases hw with ⟨m', i', hm⟩ | ⟨s', hs'⟩
    · simp only [hm, Val.is, decodeV, hf, decodeId]
      by_cases h0 : 0 ≤ m' <;> simp [h0, Val.toInt] <;> rfl
    · simp [hs', Val.is, decodeV, hf, decodeId]; rfl
  | .adt i as, g, hg, _, h, x, w, hx => by
    simp only [atomsT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hg
    obtain ⟨dn, hf, p, hp, rfl⟩ := hg
    refine Grown.Keeps.bind (hx _) fun h1 y hy => ?_
    refine (wfAlts_keeps (L := L) (T := T) _ 0 (TypeDecl.altsAt T i as) hp
      (fun a ha t ht p' hp' _ h' _ _ hy' => wfT_keeps t p' hp' h' hy') _ y).mono fun X hX hc M hs => ?_
    rw [Sorted] at hs
    obtain ⟨d, n, hf', hs⟩ := hs
    rw [hf] at hf'; cases hf'
    have e := hc M
    rw [hy X ((Grown.le _).trans hX) M trivial, Layout.dtOf_eq hf] at e
    rw [e hs, decodeV]
    simp only [hf, Option.isSome_map]
  | .tuple ts, g, hg, _, h, x, w, hx => by
    simp only [atomsT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hg
    obtain ⟨dn, hf, p, hp, rfl⟩ := hg
    refine Grown.Keeps.bind (hx _) fun h1 y hy => ?_
    refine (wfFields_keeps (L := L) (T := T) _ 0 ts hp (fun t ht p' hp' _ h' _ _ hy' => wfT_keeps t p' hp' h' hy')
      0 _ y).mono fun X hX hc M hs => ?_
    rw [Sorted] at hs
    obtain ⟨d, n, vals, hf', hw, hs⟩ := hs
    rw [hf] at hf'; cases hf'
    have e := hc M vals (by rw [hy X ((Grown.le _).trans hX) M trivial, hw, Layout.dtOf_eq hf]) (by simpa using hs)
    simp only [List.drop_zero] at e
    rw [e, hw, decodeV]
    simp [hf]; rfl
  | .bag t, g, hg, _, h, x, w, hx | .list t, g, hg, _, h, x, w, hx => by
    rw [atomsT] at hg
    split at hg
    case h_2 => cases hg
    rename_i d n dt p hco hi
    simp only [Option.some.injEq] at hg; subst hg
    refine (wfItems_keeps h hx fun h' _ _ hy' => wfT_keeps t p hi h' hy').mono fun X _ hc M hs => ?_
    rw [Sorted] at hs
    obtain ⟨d', n', dt', sv, hco', hsv, hQ⟩ := hs
    rw [hco] at hco'; cases hco'
    obtain ⟨hw, hn, hl⟩ := collView_eq hsv
    rw [decodeV]
    simp only [hco, hsv, Option.bind]
    exact (hc M sv (by rw [hw, Layout.dtOf_eq (Layout.coll?_eq.1 hco).1]) hn hl hQ fun _ => rfl).trans
      (mapM_isSome_iff _ _).symm
  | .table k v, g, hg, _, h, x, w, hx => by
    rw [atomsT] at hg
    split at hg
    case h_2 => cases hg
    rename_i d n dt pk pv hco hik hiv
    split at hg
    case isFalse => cases hg
    rename_i hk
    simp only [AtomCheck.wf, Bool.not_true, Bool.or_false] at hk
    simp only [Option.some.injEq] at hg; subst hg
    refine (entriesCheck_keeps (α := List Val) (E1 := fun vs z => vs[0]? = some z ∧ Sorted L T k z)
      (E2 := fun vs z => vs[1]? = some z ∧ Sorted L T v z)
      (R1 := fun _ vs => ∀ z, vs[0]? = some z → (decodeV (T := T) L k z).isSome = true)
      (R2 := fun _ vs => ∀ z, vs[1]? = some z → (decodeV (T := T) L v z).isSome = true) h hx
      (fun h' y => (wfT_keeps k pk hik h' (Read.gives_of y)).mono fun X hX hc M vs ⟨hz, hs⟩ => ?_)
      (fun h' y => (wfT_keeps v pv hiv h' (Read.gives_of y)).mono fun X hX hc M vs ⟨hz, hs⟩ => ?_)).mono
      fun X _ hc M hs => ?_
    case refine_1 | refine_2 =>
      rw [y.den_at ((Grown.le _).trans hX) M] at hs hz
      exact (hc M hs).trans ⟨fun h z hz' => by cases hz.symm.trans hz'; exact h, fun h => h _ hz⟩
    rw [Sorted] at hs
    obtain ⟨d', n', dt', sv, hco', hsv, hQ⟩ := hs
    rw [hco] at hco'; cases hco'
    obtain ⟨hw, hn, hl⟩ := collView_eq hsv
    let f2 : List Val → Option (k.den T × v.den T) := fun
      | [zk, zv] => (decodeV L k zk).bind fun a => (decodeV L v zv).map fun b => (a, b)
      | _ => none
    have two : ∀ vs ∈ occupied sv, ∃ zk zv, vs = [zk, zv] ∧ Sorted L T k zk ∧ Sorted L T v zv := fun vs hvs => by
      obtain ⟨⟨b, vs'⟩, hp, hb⟩ := List.mem_filterMap.1 hvs
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq] at hb
      subst hb
      match vs', hl _ hp with
      | [zk, zv], _ => exact ⟨zk, zv, rfl, hQ _ hp rfl zk zv rfl⟩
    have hall : (∀ vs ∈ occupied sv, (∀ z, vs[0]? = some z → (decodeV (T := T) L k z).isSome = true) ∧
        ∀ z, vs[1]? = some z → (decodeV (T := T) L v z).isSome = true) ↔
        ∀ vs ∈ occupied sv, (f2 vs).isSome = true := forall₂_congr fun vs hvs => by
      obtain ⟨zk, zv, rfl, -⟩ := two vs hvs
      simp only [f2, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, forall_eq']
      cases decodeV L k zk <;> cases decodeV L v zv <;> simp
    have hdec : (decodeV (T := T) L (.table k v) (w M)).isSome =
        (((occupied sv).mapM f2).bind (uniqueKeys (Ty.semWith (Dsl.val T) T k).2)).isSome := by
      rw [decodeV]; simp only [hco, hsv]; rfl
    rw [hc M sv (occupied sv) (by rw [hw, Layout.dtOf_eq (Layout.coll?_eq.1 hco).1]) hn hl (forall2_refl_of fun vs hvs => by
      obtain ⟨zk, zv, rfl, h1, h2⟩ := two vs hvs
      exact ⟨zk, zv, rfl, ⟨rfl, h1⟩, rfl, h2⟩), hall, hdec, ← mapM_isSome_iff f2 (occupied sv)]
    simp only [AtomCheck.wf, forall_const]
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

end Tazuna.Smt
