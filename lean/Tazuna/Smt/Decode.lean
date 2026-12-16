import Tazuna.Smt.EncodePrim

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

section
variable (L : Layout)

def slotsView (dt w : Nat) : List Val → Option (List (Bool × List Val))
  | [] => some []
  | .ctor d k (.bool b :: vs) :: rest =>
    if d = dt ∧ k = 0 ∧ vs.length = w then (slotsView dt w rest).map ((b, vs) :: ·) else none
  | _ :: _ => none

def collView (d dt n w : Nat) : Val → Option (List (Bool × List Val))
  | .ctor d' k vals => if d' = d ∧ k = 0 then (slotsView dt w vals).bind fun sv =>
      if sv.length = n then some sv else none else none
  | _ => none

def uniqueKeys {κ ν : Type} (f : κ → κ → Bool) (xs : List (κ × ν)) : Option { xs : List (κ × ν) // KeysUnique f xs } :=
  if h : xs.Pairwise (fun (a b : κ × ν) => f a.1 b.1 = false ∧ f b.1 a.1 = false) then some ⟨xs, h⟩ else none

def decodeId : Nat → List Val → Option IdV
  | 0, [.int s, .str i] => if 0 ≤ s then some (.fresh s.toNat i) else none
  | 1, [.str s] => some (.named s)
  | _, _ => none

/-- A tuple read item by item from `vals` by `f`, which gets each item's membership. -/
def decodesMem : (ts : List Ty) → List Val → ((t : Ty) → t ∈ ts → Val → Option (t.den T)) → Option (Ty.dens T ts)
  | [], [], _ => some ()
  | t :: ts, v :: vs, f => (f t List.mem_cons_self v).bind fun a =>
      (decodesMem ts vs fun u h => f u (List.mem_cons_of_mem _ h)).map fun b => (a, b)
  | _, _, _ => none

/-- A variants' value read from constructor `k` plus its variant's position of datatype `d`, the fields by `f`. -/
def decodeAltsMem (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → Val →
    ((a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Val → Option (t.den T)) → Option (Ty.alts T vs)
  | _, [], _, _ => none
  | k, a :: vs, v, f => match v with
    | .ctor d' k' vals => if d' = d ∧ k' = k then (decodesMem a.tys vals (f a List.mem_cons_self)).map .inl
      else (decodeAltsMem d (k + 1) vs v fun b h => f b (List.mem_cons_of_mem _ h)).map .inr
    | _ => none

def decodeV : (t : Ty) → Val → Option (t.den T)
  | .int, .int n | .span, .int n => some n
  | .str, .str s => some s
  | .point _, .int n => some n
  | .dsl .fresh _, .int n => if 0 ≤ n then some n.toNat else none
  | .id, .ctor d' k args => match L.find? .id with
    | some (d, _) => if d' = d then decodeId k args else none
    | none => none
  | .bool, .bool b => some b
  | .adt i as, v => match L.find? (.adt i as) with
    | some (d, _) => (decodeAltsMem d 0 (TypeDecl.altsAt T i as) v fun _ _ t _ z => decodeV t z).map Adt.ofAlts
    | none => none
  | .tuple ts, .ctor d' k vals => match L.find? (.tuple ts) with
    | some (d, _) => if d' = d ∧ k = 0 then decodesMem ts vals fun t _ z => decodeV t z else none
    | none => none
  | .bag t, v => match L.coll? (.bag t) [t] with
    | some (d, n, dt) => (collView d dt n 1 v).bind fun sv =>
      (occupied sv).mapM fun
        | [z] => decodeV t z
        | _ => none
    | none => none
  | .list t, v => match L.coll? (.list t) [t] with
    | some (d, n, dt) => (collView d dt n 1 v).bind fun sv =>
      (occupied sv).mapM fun
        | [z] => decodeV t z
        | _ => none
    | none => none
  | .table k w, v => match L.coll? (.table k w) [k, w] with
    | some (d, n, dt) => (collView d dt n 2 v).bind fun sv =>
      ((occupied sv).mapM fun
        | [zk, zv] => (decodeV k zk).bind fun a => (decodeV w zv).map fun b => (a, b)
        | _ => none).bind (uniqueKeys (Ty.semWith (Dsl.val T) T k).2)
    | none => none
  | _, _ => none
termination_by t => t.size T

abbrev decodeVs (ts : List Ty) (vals : List Val) : Option (Ty.dens T ts) := decodesMem ts vals fun t _ => decodeV L t
abbrev decodeAlts (d k : Nat) (vs : List (Alt Ty)) (v : Val) : Option (Ty.alts T vs) :=
  decodeAltsMem d k vs v fun _ _ t _ => decodeV L t

def Val.args : Val → List Val
  | .ctor _ _ vals => vals
  | _ => []

-- `intoSort` maps every value into its sort, so a slot the value lacks is mapped from `default`.
set_option linter.tazuna.silentDefault false in
def fixSlots (fix : List Val → List Val) : Nat → List Val → List (Bool × List Val)
  | 0, _ => []
  | n + 1, vals => (match vals.headD default with
    | .ctor _ _ (.bool b :: zs) => (b, fix zs)
    | _ => (false, fix [])) :: fixSlots fix n vals.tail

-- `intoSort` maps every value into its sort, so a field or slot the value lacks is mapped from `default`.
set_option linter.tazuna.silentDefault false in
/-- Each item of a tuple mapped into its sort by `f`, which gets each item's membership. -/
def intoSortsMem : (ts : List Ty) → List Val → ((t : Ty) → t ∈ ts → Val → Val) → List Val
  | [], _, _ => []
  | t :: ts, vals, f => f t List.mem_cons_self (vals.headD default) ::
      intoSortsMem ts vals.tail fun u h => f u (List.mem_cons_of_mem _ h)

/-- The fields of variant `k` mapped into their sorts by `f`. -/
def intoSortAltsMem : (vs : List (Alt Ty)) → Nat → List Val →
    ((a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Val → Val) → List Val
  | [], _, _, _ => []
  | a :: _, 0, vals, f => intoSortsMem a.tys vals (f a List.mem_cons_self)
  | _ :: vs, k + 1, vals, f => intoSortAltsMem vs k vals fun b h => f b (List.mem_cons_of_mem _ h)

-- A slot the value lacks is mapped from `default`, as in `fixSlots`.
set_option linter.tazuna.silentDefault false in
def intoSort (T : List TypeDecl) : Ty → Val → Val
  | .int, w | .point _, w | .dsl .fresh _, w | .span, w => match w with
    | .int n => .int n
    | _ => .int 0
  | .str, w => match w with
    | .str s => .str s
    | _ => .str default
  | .id, w => match L.find? .id with
    | some (d, _) => match w with
      | .ctor _ 0 [.int m, .str i] => .ctor d 0 [.int m, .str i]
      | .ctor _ 1 [.str s] => .ctor d 1 [.str s]
      | _ => .ctor d 1 [.str default]
    | none => w
  | .bool, w => match w with
    | .bool b => .bool b
    | _ => .bool false
  | .adt i as, w => match L.find? (.adt i as) with
    | some (d, _) => match w with
      | .ctor _ k vals => if k < (TypeDecl.altsAt T i as).length then
          .ctor d k (intoSortAltsMem (TypeDecl.altsAt T i as) k vals fun _ _ t _ z => intoSort T t z)
        else .ctor d 0 (intoSortAltsMem (TypeDecl.altsAt T i as) 0 [] fun _ _ t _ z => intoSort T t z)
      | _ => .ctor d 0 (intoSortAltsMem (TypeDecl.altsAt T i as) 0 [] fun _ _ t _ z => intoSort T t z)
    | none => w
  | .tuple ts, w => match L.find? (.tuple ts) with
    | some (d, _) => .ctor d 0 (intoSortsMem ts w.args fun t _ z => intoSort T t z)
    | none => w
  | .bag t, w => match L.coll? (.bag t) [t] with
    | some (d, n, dt) => slotsVal d dt (fixSlots (fun zs => [intoSort T t (zs.headD default)]) n w.args)
    | none => w
  | .list t, w => match L.coll? (.list t) [t] with
    | some (d, n, dt) => slotsVal d dt (fixSlots (fun zs => [intoSort T t (zs.headD default)]) n w.args)
    | none => w
  | .table k v, w => match L.coll? (.table k v) [k, v] with
    | some (d, n, dt) =>
      slotsVal d dt (fixSlots (fun zs => [intoSort T k (zs.headD default), intoSort T v (zs.tail.headD default)]) n w.args)
    | none => w
  | _, w => w
termination_by t => t.size T

abbrev intoSorts (T : List TypeDecl) (ts : List Ty) (vals : List Val) : List Val :=
  intoSortsMem ts vals fun t _ => intoSort L T t
abbrev intoSortAlts (T : List TypeDecl) (vs : List (Alt Ty)) (k : Nat) (vals : List Val) : List Val :=
  intoSortAltsMem vs k vals fun _ _ t _ => intoSort L T t

def fillSlots (n : Nat) (item : List Val) (zs : List (List Val)) : Option (List (Bool × List Val)) :=
  if zs.length ≤ n then some (zs.map (true, ·) ++ List.replicate (n - zs.length) (false, item)) else none

/-- A tuple's items embedded by `f`, which gets each item's membership. -/
def embedsMem : (ts : List Ty) → Ty.dens T ts → ((t : Ty) → t ∈ ts → t.den T → Option Val) → Option (List Val)
  | [], _, _ => some []
  | t :: ts, (x, xs), f => (f t List.mem_cons_self x).bind fun a =>
      (embedsMem ts xs fun u h => f u (List.mem_cons_of_mem _ h)).map (a :: ·)

/-- A variants' value embedded as constructor `k` plus its variant's position of datatype `d`, the fields by `f`. -/
def embedAltsMem (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → Ty.alts T vs →
    ((a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → t.den T → Option Val) → Option Val
  | k, a :: _, .inl x, f => (embedsMem a.tys x (f a List.mem_cons_self)).map (.ctor d k)
  | k, _ :: vs, .inr y, f => embedAltsMem d (k + 1) vs y fun b h => f b (List.mem_cons_of_mem _ h)

def embedV : (t : Ty) → t.den T → Option Val
  | .int, n | .span, n => some (.int n)
  | .str, s => some (.str (s : Str))
  | .point _, n => some (.int n)
  | .dsl .fresh _, n => some (.int (Int.ofNat n))
  | .id, x => (L.find? .id).map fun (d, _) => idVal d x
  | .bool, x => some (.bool x)
  | .adt i as, x => match L.find? (.adt i as) with
    | some (d, _) => embedAltsMem d 0 _ (Adt.toAlts x) fun _ _ t _ y => embedV t y
    | none => none
  | .tuple ts, x => match L.find? (.tuple ts) with
    | some (d, _) => (embedsMem ts x fun t _ y => embedV t y).map (.ctor d 0)
    | none => none
  | .bag t, xs => match L.coll? (.bag t) [t] with
    | some (d, n, dt) =>
      ((xs.mapM fun x => (embedV t x).map ([·])).bind (fillSlots n [intoSort L T t default])).map (slotsVal d dt)
    | none => none
  | .list t, xs => match L.coll? (.list t) [t] with
    | some (d, n, dt) =>
      ((xs.mapM fun x => (embedV t x).map ([·])).bind (fillSlots n [intoSort L T t default])).map (slotsVal d dt)
    | none => none
  | .table k w, x => match L.coll? (.table k w) [k, w] with
    | some (d, n, dt) =>
      ((x.1.mapM fun e => (embedV k e.1).bind fun a => (embedV w e.2).map fun b => [a, b]).bind
        (fillSlots n [intoSort L T k default, intoSort L T w default])).map (slotsVal d dt)
    | none => none
  | _, _ => none
termination_by t => t.size T

abbrev embedVs (ts : List Ty) (x : Ty.dens T ts) : Option (List Val) := embedsMem ts x fun t _ => embedV L t
abbrev embedAlts (d k : Nat) (vs : List (Alt Ty)) (x : Ty.alts T vs) : Option Val :=
  embedAltsMem d k vs x fun _ _ t _ => embedV L t

end

section
variable {L : Layout}

theorem slotsView_eq {dt w : Nat} : {vals : List Val} → {sv : List (Bool × List Val)} → slotsView dt w vals = some sv →
    vals = sv.map (fun (b, vs) => .ctor dt 0 (.bool b :: vs)) ∧ ∀ p ∈ sv, p.2.length = w
  | [], sv, h => by simp only [slotsView, Option.some.injEq] at h; subst h; simp
  | .ctor d k (.bool b :: vs) :: rest, sv, h => by
    simp only [slotsView] at h
    split at h
    · rename_i hc
      obtain ⟨sv', h', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, h2⟩ := slotsView_eq h'
      obtain ⟨rfl, rfl, hl⟩ := hc
      refine ⟨by simp [h1], ?_⟩
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hl
      · exact h2 p hp
    · cases h
  | .int _ :: _, _, h | .bool _ :: _, _, h | .str _ :: _, _, h | .ctor _ _ [] :: _, _, h
  | .ctor _ _ (.int _ :: _) :: _, _, h | .ctor _ _ (.str _ :: _) :: _, _, h
  | .ctor _ _ (.ctor .. :: _) :: _, _, h => by simp [slotsView] at h

theorem collView_eq {d dt n w : Nat} {v : Val} {sv : List (Bool × List Val)} (h : collView d dt n w v = some sv) :
    v = slotsVal d dt sv ∧ sv.length = n ∧ ∀ p ∈ sv, p.2.length = w := by
  unfold collView at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨sv', h1, h2⟩ := Option.bind_eq_some_iff.1 h
      split at h2
      · cases h2
        obtain ⟨rfl, rfl⟩ := hc
        obtain ⟨hv, hw⟩ := slotsView_eq h1
        exact ⟨by simp [slotsVal, hv], by assumption, hw⟩
      · cases h2
    · cases h
  · cases h

theorem slotsView_map {dt w : Nat} : (sv : List (Bool × List Val)) → (∀ p ∈ sv, p.2.length = w) →
    slotsView dt w (sv.map fun (b, vs) => .ctor dt 0 (.bool b :: vs)) = some sv
  | [], _ => rfl
  | (b, vs) :: sv, hw => by
    have hl : vs.length = w := hw (b, vs) (by simp)
    simp only [List.map_cons, slotsView, hl, and_self, ite_true]
    rw [slotsView_map sv (fun p hp => hw p (by simp [hp]))]; rfl

theorem collView_slots {d dt w : Nat} (sv : List (Bool × List Val)) (hw : ∀ p ∈ sv, p.2.length = w) :
    collView d dt sv.length w (slotsVal d dt sv) = some sv := by
  simp [collView, slotsVal, slotsView_map sv hw]

theorem occupied_fill (n : Nat) (item : List Val) (zs : List (List Val)) (sv : List (Bool × List Val))
    (h : fillSlots n item zs = some sv) :
    occupied sv = zs ∧ sv.length = n := by
  unfold fillSlots at h
  split at h
  · cases h
    refine ⟨?_, by simp; omega⟩
    simp [occupied, List.filterMap_append, Function.comp_def]
  · cases h

theorem fill_width {n w : Nat} {item : List Val} {zs : List (List Val)} {sv : List (Bool × List Val)}
    (hz : ∀ z ∈ zs, z.length = w) (hi : item.length = w) (h : fillSlots n item zs = some sv) : ∀ p ∈ sv, p.2.length = w := by
  unfold fillSlots at h
  split at h
  · cases h
    intro p hp
    simp only [List.mem_append, List.mem_map, List.mem_replicate] at hp
    rcases hp with ⟨z, hz', rfl⟩ | ⟨_, rfl⟩
    · exact hz z hz'
    · exact hi
  · cases h

theorem bind_some {α β : Type} {o : Option α} {f : α → Option β} {b : β} :
    o.bind f = some b ↔ ∃ a, o = some a ∧ f a = some b := Option.bind_eq_some_iff

theorem map_some {α β : Type} {o : Option α} {f : α → β} {b : β} :
    o.map f = some b ↔ ∃ a, o = some a ∧ f a = b := Option.map_eq_some_iff

theorem decodeId_val (d : Nat) {k : Nat} {args : List Val} {x : IdV} (h : decodeId k args = some x) :
    Val.ctor d k args = idVal d x := by
  unfold decodeId at h
  split at h
  · split at h
    · cases h; simp [idVal]; omega
    · cases h
  · cases h; rfl
  · cases h

theorem decodesMem_rel : (ts : List Ty) → (vals : List Val) → (f : (t : Ty) → t ∈ ts → Val → Option (t.den T)) →
    (r : (t : Ty) → t ∈ ts → t.den T → Val → Prop) → (∀ t h v x, f t h v = some x → r t h x v) →
    (x : Ty.dens T ts) → decodesMem ts vals f = some x → RelsMem ts x vals r
  | [], [], _, _, _, _, _ => rfl
  | t :: ts, v :: vs, f, r, ih, x, h => by
    obtain ⟨y, hy, h⟩ := bind_some.1 h
    obtain ⟨ys, hys, rfl⟩ := map_some.1 h
    exact ⟨v, vs, rfl, ih t _ v y hy, decodesMem_rel ts vs _ _ (fun u hu => ih u _) ys hys⟩
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by simp [decodesMem] at h

theorem decodeAltsMem_rel (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (v : Val) →
    (f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Val → Option (t.den T)) →
    (r : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → t.den T → Val → Prop) →
    (∀ a ha t ht v x, f a ha t ht v = some x → r a ha t ht x v) →
    (x : Ty.alts T vs) → decodeAltsMem d k vs v f = some x → AltsRelMem d k vs x v r
  | _, [], _, _, _, _, _, h => by simp [decodeAltsMem] at h
  | k, a :: vs, .ctor d' k' vals, f, r, ih, x, h => by
    simp only [decodeAltsMem] at h
    split at h
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨y, hy, rfl⟩ := map_some.1 h
      exact ⟨vals, rfl, decodesMem_rel a.tys vals _ _ (ih a _) y hy⟩
    · obtain ⟨y, hy, rfl⟩ := map_some.1 h
      exact decodeAltsMem_rel d (k + 1) vs _ _ _ (fun b hb => ih b _) y hy
  | _, _ :: _, .int _, _, _, _, _, h | _, _ :: _, .bool _, _, _, _, _, h | _, _ :: _, .str _, _, _, _, _, h => by
    simp [decodeAltsMem] at h

theorem decode_rel : (t : Ty) → (v : Val) → (x : t.den T) → decodeV L t v = some x → RelV L t x v
  | .int, v, x, h => by
    cases v <;> simp only [decodeV, reduceCtorEq] at h
    cases h; exact (RelWith_int L).2 rfl
  | .span, v, x, h => by
    cases v <;> simp only [decodeV, reduceCtorEq] at h
    cases h; exact (RelWith_span L).2 rfl
  | .point _, v, x, h => by
    cases v <;> simp only [decodeV, reduceCtorEq] at h
    cases h; exact (RelWith_point L).2 rfl
  | .str, v, x, h => by
    cases v <;> simp only [decodeV, reduceCtorEq] at h
    cases h; exact (RelWith_str L).2 rfl
  | .bool, v, x, h => by
    cases v <;> simp only [decodeV, reduceCtorEq] at h
    cases h; exact (RelWith_bool L).2 rfl
  | .dsl k a, v, x, h => by
    refine (RelWith_dsl L).2 ?_
    cases k <;> cases v <;> simp only [decodeV, reduceCtorEq] at h
    split at h
    · rename_i h0; cases h
      show Val.int _ = Val.int (Int.ofNat _); rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg h0]
    · cases h
  | .id, v, x, h => by
    cases v
    case ctor d' k args =>
      rw [decodeV] at h
      split at h
      · rename_i d n hf
        by_cases hd : d' = d
        · subst hd; simp only at h; exact (RelWith_id L).2 ⟨d', n, hf, decodeId_val d' h⟩
        · simp [hd] at h
      · cases h
    all_goals simp [decodeV] at h
  | .adt i as, v, x, h => by
    rw [decodeV] at h
    split at h
    · rename_i d n hf
      obtain ⟨y, hy, rfl⟩ := map_some.1 h
      refine (RelWith_adt L).2 ⟨d, n, hf, ?_⟩
      rw [Adt.toAlts_ofAlts]
      exact decodeAltsMem_rel d 0 _ v _ _ (fun _ _ t _ z w hz => decode_rel t z w hz) y hy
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
          exact (RelWith_tuple L).2
            ⟨d', n, vals, hf, rfl, decodesMem_rel ts vals _ _ (fun t _ z w hz => decode_rel t z w hz) x h⟩
        · simp [hc] at h
      · cases h
    all_goals simp [decodeV] at h
  | .bag t, v, x, h => by
    rw [decodeV] at h
    split at h
    · rename_i d n dt hco
      obtain ⟨sv, hsv, h⟩ := bind_some.1 h
      obtain ⟨hv, hn, hw⟩ := collView_eq hsv
      refine (RelWith_bag L).2 ⟨d, n, dt, sv, hco, hn, hv, hw, x, List.Perm.refl _, ?_⟩
      refine forall2_flip (forall2_imp (fun b a hb => ?_) (mapM_forall2 h))
      match b, hb with
      | [z], hb => exact ⟨z, rfl, decode_rel t z a hb⟩
    · cases h
  | .list t, v, x, h => by
    rw [decodeV] at h
    split at h
    · rename_i d n dt hco
      obtain ⟨sv, hsv, h⟩ := bind_some.1 h
      obtain ⟨hv, hn, hw⟩ := collView_eq hsv
      refine (RelWith_list L).2 ⟨d, n, dt, sv, hco, hn, hv, hw, ?_⟩
      refine forall2_flip (forall2_imp (fun b a hb => ?_) (mapM_forall2 h))
      match b, hb with
      | [z], hb => exact ⟨z, rfl, decode_rel t z a hb⟩
    · cases h
  | .table k w, v, x, h => by
    rw [decodeV] at h
    split at h
    · rename_i d n dt hco
      obtain ⟨sv, hsv, h⟩ := bind_some.1 h
      obtain ⟨xs, hxs, h⟩ := bind_some.1 h
      obtain ⟨hv, hn, hw⟩ := collView_eq hsv
      unfold uniqueKeys at h
      split at h
      · cases h
        refine (RelWith_table L).2 ⟨d, n, dt, sv, hco, hn, hv, hw, xs, List.Perm.refl _, ?_⟩
        refine forall2_flip (forall2_imp (fun b a hb => ?_) (mapM_forall2 hxs))
        match b, hb with
        | [zk, zv], hb =>
          obtain ⟨y1, h1, h⟩ := bind_some.1 hb
          obtain ⟨y2, h2, rfl⟩ := map_some.1 h
          exact ⟨zk, zv, rfl, decode_rel k zk y1 h1, decode_rel w zv y2 h2⟩
      · cases h
    · cases h
  | .fn _ _, v, x, h | .param _, v, x, h => by simp [decodeV] at h
termination_by t => t.size T

theorem mapM_inverse {α β : Type} {f : α → Option β} {g : β → Option α} (hfg : ∀ a b, f a = some b → g b = some a) :
    (as : List α) → (bs : List β) → as.mapM f = some bs → bs.mapM g = some as
  | [], bs, h => by simp only [List.mapM_nil] at h; cases h; rfl
  | a :: as, bs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs', hbs, rfl⟩ := h
    simp [hfg a b hb, mapM_inverse hfg as bs' hbs]

theorem mapM_lengths {α : Type} {f : α → Option (List Val)} {w : Nat} (hf : ∀ a z, f a = some z → z.length = w) :
    (as : List α) → (zs : List (List Val)) → as.mapM f = some zs → ∀ z ∈ zs, z.length = w
  | [], zs, h => by simp only [List.mapM_nil] at h; cases h; simp
  | a :: as, zs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs', hbs, rfl⟩ := h
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hf a z hb
    · exact mapM_lengths hf as bs' hbs z hz

theorem embedAltsMem_ctor (d : Nat) :
    (k : Nat) → (vs : List (Alt Ty)) → (x : Ty.alts T vs) → (f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → t.den T → Option Val) →
    (v : Val) → embedAltsMem d k vs x f = some v → ∃ d' k' vals, v = .ctor d' k' vals ∧ k ≤ k'
  | k, _ :: _, .inl x, _, v, h => by
    obtain ⟨vals, _, rfl⟩ := map_some.1 h
    exact ⟨d, k, vals, rfl, Nat.le_refl k⟩
  | k, _ :: vs, .inr y, _, v, h => by
    obtain ⟨d', k', vals, rfl, hk⟩ := embedAltsMem_ctor d (k + 1) vs y _ v h
    exact ⟨d', k', vals, rfl, by omega⟩

theorem decodesMem_embedsMem : (ts : List Ty) → (x : Ty.dens T ts) →
    (e : (t : Ty) → t ∈ ts → t.den T → Option Val) → (g : (t : Ty) → t ∈ ts → Val → Option (t.den T)) →
    (∀ t h y v, e t h y = some v → g t h v = some y) →
    (vals : List Val) → embedsMem ts x e = some vals → decodesMem ts vals g = some x
  | [], (), _, _, _, vals, h => by cases h; rfl
  | t :: ts, (x, xs), e, g, ih, vals, h => by
    obtain ⟨v, hv, h⟩ := bind_some.1 h
    obtain ⟨vs, hvs, rfl⟩ := map_some.1 h
    simp only [decodesMem, ih t _ x v hv,
      decodesMem_embedsMem ts xs _ _ (fun u hu => ih u _) vs hvs]; rfl

theorem decodeAltsMem_embedAltsMem (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (x : Ty.alts T vs) →
    (e : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → t.den T → Option Val) →
    (g : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Val → Option (t.den T)) →
    (∀ a ha t ht y v, e a ha t ht y = some v → g a ha t ht v = some y) →
    (v : Val) → embedAltsMem d k vs x e = some v → decodeAltsMem d k vs v g = some x
  | k, a :: _, .inl x, e, g, ih, v, h => by
    obtain ⟨vals, hv, rfl⟩ := map_some.1 h
    simp only [decodeAltsMem, and_self, ite_true, decodesMem_embedsMem a.tys x _ _ (ih a _) vals hv]; rfl
  | k, _ :: vs, .inr y, e, g, ih, v, h => by
    have h' : embedAltsMem d (k + 1) vs y _ = some v := h
    have hy := decodeAltsMem_embedAltsMem d (k + 1) vs y _ _ (fun b hb => ih b _) v h'
    obtain ⟨d', k', vals, rfl, hk⟩ := embedAltsMem_ctor d (k + 1) vs y _ _ h'
    have hne : ¬(d' = d ∧ k' = k) := fun ⟨_, h⟩ => by omega
    simp only [decodeAltsMem, hne, ite_false, hy]; rfl

theorem decode_embed : (t : Ty) → (x : t.den T) → (v : Val) → embedV L t x = some v → decodeV L t v = some x
  | .int, x, v, h => by rw [embedV] at h; cases h; apply decodeV.eq_1
  | .span, x, v, h => by rw [embedV] at h; cases h; apply decodeV.eq_2
  | .point _, x, v, h => by rw [embedV] at h; cases h; apply decodeV.eq_4
  | .str, x, v, h => by rw [embedV] at h; cases h; apply decodeV.eq_3
  | .bool, x, v, h => by rw [embedV] at h; cases h; apply decodeV.eq_7
  | .dsl k a, x, v, h => by
    cases k
    case fresh =>
      rw [embedV] at h; cases h; apply decodeV.eq_5
    all_goals simp [embedV] at h
  | .id, x, v, h => by
    rw [embedV] at h
    obtain ⟨⟨d, n⟩, hf, rfl⟩ := map_some.1 h
    cases x <;> simp [idVal, decodeV, hf, decodeId] <;> rfl
  | .adt i as, x, v, h => by
    rw [embedV] at h
    split at h
    · rename_i d n hf
      rw [decodeV]; simp only [hf]
      rw [decodeAltsMem_embedAltsMem d 0 _ (Adt.toAlts x) _ _ (fun _ _ t _ y w hy => decode_embed t y w hy) v h]
      simp
    · cases h
  | .tuple ts, x, v, h => by
    rw [embedV] at h
    split at h
    · rename_i d n hf
      obtain ⟨vals, hv, rfl⟩ := map_some.1 h
      rw [decodeV]
      simp [hf, decodesMem_embedsMem ts x _ _ (fun t _ y w hy => decode_embed t y w hy) vals hv]; rfl
    · cases h
  | .bag t, xs, v, h => by
    rw [embedV] at h
    split at h
    · rename_i d n dt hco
      obtain ⟨sv, h1, rfl⟩ := map_some.1 h
      obtain ⟨zs, hzs, hsv⟩ := bind_some.1 h1
      have hw := fill_width (mapM_lengths (w := 1) (fun a z hz => by
        obtain ⟨_, _, rfl⟩ := map_some.1 hz; rfl) _ _ hzs) rfl hsv
      obtain ⟨hocc, hn⟩ := occupied_fill n _ zs sv hsv
      have hc := collView_slots (d := d) (dt := dt) sv hw
      rw [hn] at hc
      rw [decodeV]; simp only [hco, hc]
      show (occupied sv).mapM (fun | [z] => decodeV L t z | _ => none) = some xs
      rw [hocc]
      refine mapM_inverse (fun a z hz => ?_) _ _ hzs
      obtain ⟨z', hz', rfl⟩ := map_some.1 hz
      exact decode_embed t a z' hz'
    · cases h
  | .list t, xs, v, h => by
    rw [embedV] at h
    split at h
    · rename_i d n dt hco
      obtain ⟨sv, h1, rfl⟩ := map_some.1 h
      obtain ⟨zs, hzs, hsv⟩ := bind_some.1 h1
      have hw := fill_width (mapM_lengths (w := 1) (fun a z hz => by
        obtain ⟨_, _, rfl⟩ := map_some.1 hz; rfl) _ _ hzs) rfl hsv
      obtain ⟨hocc, hn⟩ := occupied_fill n _ zs sv hsv
      have hc := collView_slots (d := d) (dt := dt) sv hw
      rw [hn] at hc
      rw [decodeV]; simp only [hco, hc]
      show (occupied sv).mapM (fun | [z] => decodeV L t z | _ => none) = some xs
      rw [hocc]
      refine mapM_inverse (fun a z hz => ?_) _ _ hzs
      obtain ⟨z', hz', rfl⟩ := map_some.1 hz
      exact decode_embed t a z' hz'
    · cases h
  | .table k w, x, v, h => by
    rw [embedV] at h
    split at h
    · rename_i d n dt hco
      obtain ⟨sv, h1, rfl⟩ := map_some.1 h
      obtain ⟨zs, hzs, hsv⟩ := bind_some.1 h1
      have hw := fill_width (mapM_lengths (w := 2) (fun a z hz => by
        obtain ⟨_, _, h⟩ := bind_some.1 hz
        obtain ⟨_, _, rfl⟩ := map_some.1 h; rfl) _ _ hzs) rfl hsv
      obtain ⟨hocc, hn⟩ := occupied_fill n _ zs sv hsv
      have hc := collView_slots (d := d) (dt := dt) sv hw
      rw [hn] at hc
      have hx : zs.mapM (fun
          | [zk, zv] => (decodeV L k zk).bind fun a => (decodeV L w zv).map fun b => (a, b)
          | _ => none) = some x.1 := by
        refine mapM_inverse (fun a z hz => ?_) _ _ hzs
        obtain ⟨z1, hz1, h⟩ := bind_some.1 hz
        obtain ⟨z2, hz2, rfl⟩ := map_some.1 h
        simp [decode_embed k a.1 z1 hz1, decode_embed w a.2 z2 hz2]
      rw [decodeV]; simp only [hco, hc]
      show ((occupied sv).mapM (fun
          | [zk, zv] => (decodeV L k zk).bind fun a => (decodeV L w zv).map fun b => (a, b)
          | _ => none)).bind (uniqueKeys (Ty.semWith (Dsl.val T) T k).2) = some x
      rw [hocc]; erw [hx]
      exact dite_eq_left x.2
    · cases h
  | .fn _ _, x, v, h | .param _, x, v, h => by simp [embedV] at h
termination_by t => t.size T

theorem embed_rel (t : Ty) (x : t.den T) (v : Val) (h : embedV L t x = some v) : RelV L t x v :=
  decode_rel t v x (decode_embed t x v h)

end

end Tazuna.Smt
