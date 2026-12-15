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

mutual
def decodeV : (t : Ty) → Val → Option (t.den T)
  | .int, .int n | .span, .int n => some n
  | .str, .str s => some s
  | .point _, .int n => some n
  | .dsl .fresh _, .int n => if 0 ≤ n then some n.toNat else none
  | .id, .ctor d' k args => match L.find? .id with
    | some (d, _) => if d' = d then decodeId k args else none
    | none => none
  | .bool, .bool b => some b
  | .adt i a vs, v => match L.find? (.adt i a vs) with
    | some (d, _) => decodeAlts d 0 vs v
    | none => none
  | .tuple ts, .ctor d' k vals => match L.find? (.tuple ts) with
    | some (d, _) => if d' = d ∧ k = 0 then decodeVs ts vals else none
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
        | _ => none).bind (uniqueKeys (Ty.semWith (Dsl.val T) k).2)
    | none => none
  | _, _ => none
def decodeVs : (ts : List Ty) → List Val → Option (Ty.dens T ts)
  | [], [] => some ()
  | t :: ts, v :: vs => (decodeV t v).bind fun a => (decodeVs ts vs).map fun b => (a, b)
  | _, _ => none
def decodeAlts (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → Val → Option (Ty.alts T vs)
  | _, [], _ => none
  | k, ⟨_, fs⟩ :: vs, v => match v with
    | .ctor d' k' vals => if d' = d ∧ k' = k then (decodeFields fs vals).map .inl else (decodeAlts d (k + 1) vs v).map .inr
    | _ => none
def decodeFields : (ts : List (Field Ty)) → List Val → Option (Ty.fdens T ts)
  | [], [] => some ()
  | ⟨_, t⟩ :: ts, v :: vs => (decodeV t v).bind fun a => (decodeFields ts vs).map fun b => (a, b)
  | _, _ => none
end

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
mutual
def intoSort : Ty → Val → Val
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
  | .adt i a vs, w => match L.find? (.adt i a vs) with
    | some (d, _) => match w with
      | .ctor _ k vals => if k < vs.length then .ctor d k (intoSortAlts vs k vals) else .ctor d 0 (intoSortAlts vs 0 [])
      | _ => .ctor d 0 (intoSortAlts vs 0 [])
    | none => w
  | .tuple ts, w => match L.find? (.tuple ts) with
    | some (d, _) => .ctor d 0 (intoSorts ts w.args)
    | none => w
  | .bag t, w => match L.coll? (.bag t) [t] with
    | some (d, n, dt) => slotsVal d dt (fixSlots (fun zs => [intoSort t (zs.headD default)]) n w.args)
    | none => w
  | .list t, w => match L.coll? (.list t) [t] with
    | some (d, n, dt) => slotsVal d dt (fixSlots (fun zs => [intoSort t (zs.headD default)]) n w.args)
    | none => w
  | .table k v, w => match L.coll? (.table k v) [k, v] with
    | some (d, n, dt) =>
      slotsVal d dt (fixSlots (fun zs => [intoSort k (zs.headD default), intoSort v (zs.tail.headD default)]) n w.args)
    | none => w
  | _, w => w
def intoSorts : List Ty → List Val → List Val
  | [], _ => []
  | t :: ts, vals => intoSort t (vals.headD default) :: intoSorts ts vals.tail
def intoSortAlts : List (Alt Ty) → Nat → List Val → List Val
  | [], _, _ => []
  | ⟨_, fs⟩ :: _, 0, vals => intoSortFields fs vals
  | _ :: vs, k + 1, vals => intoSortAlts vs k vals
def intoSortFields : List (Field Ty) → List Val → List Val
  | [], _ => []
  | ⟨_, t⟩ :: ts, vals => intoSort t (vals.headD default) :: intoSortFields ts vals.tail
end

def fillSlots (n : Nat) (item : List Val) (zs : List (List Val)) : Option (List (Bool × List Val)) :=
  if zs.length ≤ n then some (zs.map (true, ·) ++ List.replicate (n - zs.length) (false, item)) else none

mutual
def embedV : (t : Ty) → t.den T → Option Val
  | .int, n | .span, n => some (.int n)
  | .str, s => some (.str (s : Str))
  | .point _, n => some (.int n)
  | .dsl .fresh _, n => some (.int (Int.ofNat n))
  | .id, x => (L.find? .id).map fun (d, _) => idVal d x
  | .bool, x => some (.bool x)
  | .adt i a vs, x => match L.find? (.adt i a vs) with
    | some (d, _) => embedAlts d 0 vs x
    | none => none
  | .tuple ts, x => match L.find? (.tuple ts) with
    | some (d, _) => (embedVs ts x).map (.ctor d 0)
    | none => none
  | .bag t, xs => match L.coll? (.bag t) [t] with
    | some (d, n, dt) =>
      ((xs.mapM fun x => (embedV t x).map ([·])).bind (fillSlots n [intoSort L t default])).map (slotsVal d dt)
    | none => none
  | .list t, xs => match L.coll? (.list t) [t] with
    | some (d, n, dt) =>
      ((xs.mapM fun x => (embedV t x).map ([·])).bind (fillSlots n [intoSort L t default])).map (slotsVal d dt)
    | none => none
  | .table k w, x => match L.coll? (.table k w) [k, w] with
    | some (d, n, dt) =>
      ((x.1.mapM fun e => (embedV k e.1).bind fun a => (embedV w e.2).map fun b => [a, b]).bind
        (fillSlots n [intoSort L k default, intoSort L w default])).map (slotsVal d dt)
    | none => none
  | _, _ => none
def embedVs : (ts : List Ty) → Ty.dens T ts → Option (List Val)
  | [], _ => some []
  | t :: ts, (x, xs) => (embedV t x).bind fun a => (embedVs ts xs).map (a :: ·)
def embedAlts (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → Ty.alts T vs → Option Val
  | k, ⟨_, fs⟩ :: _, .inl x => (embedFields fs x).map (.ctor d k)
  | k, _ :: vs, .inr y => embedAlts d (k + 1) vs y
def embedFields : (ts : List (Field Ty)) → Ty.fdens T ts → Option (List Val)
  | [], _ => some []
  | ⟨_, t⟩ :: ts, (x, xs) => (embedV t x).bind fun a => (embedFields ts xs).map (a :: ·)
end

theorem embedFields_toDens : (fs : List (Field Ty)) → (x : Ty.fdens T fs) →
    embedFields L fs x = embedVs L (fs.map Field.ty) (Fields.toDens x)
  | [], _ => rfl
  | ⟨_, _⟩ :: fs, (_, xs) => by simp only [embedFields]; rw [embedFields_toDens fs xs]; rfl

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

mutual
theorem decode_rel : (t : Ty) → (v : Val) → (x : t.den T) → decodeV L t v = some x → RelV L t x v
  | .int, .int n, x, h | .point _, .int n, x, h | .span, .int n, x, h => by cases h; rfl
  | .str, .str s, x, h => by cases h; rfl
  | .dsl .fresh _, .int n, x, h => by
    simp only [decodeV] at h
    split at h
    · rename_i h0; cases h; show Val.int n = Val.int (Int.ofNat n.toNat); rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg h0]
    · cases h
  | .id, .ctor d' k args, x, h => by
    simp only [decodeV] at h
    split at h
    · rename_i d n hf
      by_cases hd : d' = d
      · subst hd; simp only at h; exact ⟨d', n, hf, decodeId_val d' h⟩
      · simp [hd] at h
    · cases h
  | .bool, .bool b, x, h => by cases h; rfl
  | .adt i a vs, v, x, h => by
    simp only [decodeV] at h
    split at h
    · rename_i d n hf; exact ⟨d, n, hf, decodeAlts_rel d 0 vs v x h⟩
    · cases h
  | .tuple ts, .ctor d' k vals, x, h => by
    simp only [decodeV] at h
    split at h
    · rename_i d n hf
      by_cases hc : d' = d ∧ k = 0
      · obtain ⟨rfl, rfl⟩ := hc
        simp only [and_self] at h
        exact ⟨d', n, vals, hf, rfl, decodeVs_rel ts vals x h⟩
      · simp [hc] at h
    · cases h
  | .bag t, v, x, h => by
    simp only [decodeV] at h
    split at h
    · rename_i d n dt hco
      obtain ⟨sv, hsv, h⟩ := bind_some.1 h
      obtain ⟨hv, hn, hw⟩ := collView_eq hsv
      refine ⟨d, n, dt, sv, hco, hn, hv, hw, x, List.Perm.refl _, ?_⟩
      refine forall2_flip (forall2_imp (fun b a hb => ?_) (mapM_forall2 h))
      match b, hb with
      | [z], hb => exact ⟨z, rfl, decode_rel t z a hb⟩
    · cases h
  | .list t, v, x, h => by
    simp only [decodeV] at h
    split at h
    · rename_i d n dt hco
      obtain ⟨sv, hsv, h⟩ := bind_some.1 h
      obtain ⟨hv, hn, hw⟩ := collView_eq hsv
      refine ⟨d, n, dt, sv, hco, hn, hv, hw, ?_⟩
      refine forall2_flip (forall2_imp (fun b a hb => ?_) (mapM_forall2 h))
      match b, hb with
      | [z], hb => exact ⟨z, rfl, decode_rel t z a hb⟩
    · cases h
  | .table k w, v, x, h => by
    simp only [decodeV] at h
    split at h
    · rename_i d n dt hco
      obtain ⟨sv, hsv, h⟩ := bind_some.1 h
      obtain ⟨xs, hxs, h⟩ := bind_some.1 h
      obtain ⟨hv, hn, hw⟩ := collView_eq hsv
      unfold uniqueKeys at h
      split at h
      · cases h
        refine ⟨d, n, dt, sv, hco, hn, hv, hw, xs, List.Perm.refl _, ?_⟩
        refine forall2_flip (forall2_imp (fun b a hb => ?_) (mapM_forall2 hxs))
        match b, hb with
        | [zk, zv], hb =>
          obtain ⟨y1, h1, h⟩ := bind_some.1 hb
          obtain ⟨y2, h2, rfl⟩ := map_some.1 h
          exact ⟨zk, zv, rfl, decode_rel k zk y1 h1, decode_rel w zv y2 h2⟩
      · cases h
    · cases h
theorem decodeVs_rel : (ts : List Ty) → (vals : List Val) → (x : Ty.dens T ts) → decodeVs L ts vals = some x →
    RelVs L ts x vals
  | [], [], _, _ => rfl
  | t :: ts, v :: vs, x, h => by
    obtain ⟨y, hy, h⟩ := bind_some.1 h
    obtain ⟨ys, hys, rfl⟩ := map_some.1 h
    exact ⟨v, vs, rfl, decode_rel t v y hy, decodeVs_rel ts vs ys hys⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [decodeVs] at h
theorem decodeAlts_rel (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (v : Val) → (x : Ty.alts T vs) →
    decodeAlts L d k vs v = some x → RelAlts L d k vs x v
  | _, [], _, _, h => by simp [decodeAlts] at h
  | k, ⟨_, fs⟩ :: vs, .ctor d' k' vals, x, h => by
    simp only [decodeAlts] at h
    split at h
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨y, hy, rfl⟩ := map_some.1 h
      exact ⟨vals, rfl, decodeFields_rel fs vals y hy⟩
    · obtain ⟨y, hy, rfl⟩ := map_some.1 h
      exact decodeAlts_rel d (k + 1) vs _ y hy
  | _, _ :: _, .int _, _, h | _, _ :: _, .bool _, _, h | _, _ :: _, .str _, _, h => by simp [decodeAlts] at h
theorem decodeFields_rel : (ts : List (Field Ty)) → (vals : List Val) → (x : Ty.fdens T ts) → decodeFields L ts vals = some x →
    RelFieldsV L ts x vals
  | [], [], _, _ => rfl
  | ⟨_, t⟩ :: ts, v :: vs, x, h => by
    obtain ⟨y, hy, h⟩ := bind_some.1 h
    obtain ⟨ys, hys, rfl⟩ := map_some.1 h
    exact ⟨v, vs, rfl, decode_rel t v y hy, decodeFields_rel ts vs ys hys⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [decodeFields] at h
end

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

mutual
theorem decode_embed : (t : Ty) → (x : t.den T) → (v : Val) → embedV L t x = some v → decodeV L t v = some x
  | .int, x, v, h | .point _, x, v, h | .span, x, v, h => by cases h; rfl
  | .str, x, v, h => by cases h; rfl
  | .dsl .fresh _, x, v, h => by
    cases h
    have hm : ∀ m : Nat, (if 0 ≤ Int.ofNat m then some (Int.ofNat m).toNat else none) = some m := by intro m; simp
    exact hm x
  | .id, x, v, h => by
    obtain ⟨⟨d, n⟩, hf, rfl⟩ := map_some.1 h
    cases x <;> simp [idVal, decodeV, hf, decodeId] <;> rfl
  | .bool, x, v, h => by cases h; rfl
  | .adt i a vs, x, v, h => by
    simp only [embedV] at h
    split at h
    · rename_i d n hf
      simp only [decodeV, hf]
      exact decodeAlts_embed d 0 vs x v h
    · cases h
  | .tuple ts, x, v, h => by
    simp only [embedV] at h
    split at h
    · rename_i d n hf
      obtain ⟨vals, hv, rfl⟩ := map_some.1 h
      simp [decodeV, hf, decodeVs_embed ts x vals hv]; rfl
    · cases h
  | .bag t, xs, v, h => by
    simp only [embedV] at h
    split at h
    · rename_i d n dt hco
      obtain ⟨sv, h1, rfl⟩ := map_some.1 h
      obtain ⟨zs, hzs, hsv⟩ := bind_some.1 h1
      have hw := fill_width (mapM_lengths (w := 1) (fun a z hz => by
        obtain ⟨_, _, rfl⟩ := map_some.1 hz; rfl) _ _ hzs) rfl hsv
      obtain ⟨hocc, hn⟩ := occupied_fill n _ zs sv hsv
      have hc := collView_slots (d := d) (dt := dt) sv hw
      rw [hn] at hc
      simp only [decodeV, hco, hc]
      show (occupied sv).mapM (fun | [z] => decodeV L t z | _ => none) = some xs
      rw [hocc]
      refine mapM_inverse (fun a z hz => ?_) _ _ hzs
      obtain ⟨z', hz', rfl⟩ := map_some.1 hz
      exact decode_embed t a z' hz'
    · cases h
  | .list t, xs, v, h => by
    simp only [embedV] at h
    split at h
    · rename_i d n dt hco
      obtain ⟨sv, h1, rfl⟩ := map_some.1 h
      obtain ⟨zs, hzs, hsv⟩ := bind_some.1 h1
      have hw := fill_width (mapM_lengths (w := 1) (fun a z hz => by
        obtain ⟨_, _, rfl⟩ := map_some.1 hz; rfl) _ _ hzs) rfl hsv
      obtain ⟨hocc, hn⟩ := occupied_fill n _ zs sv hsv
      have hc := collView_slots (d := d) (dt := dt) sv hw
      rw [hn] at hc
      simp only [decodeV, hco, hc]
      show (occupied sv).mapM (fun | [z] => decodeV L t z | _ => none) = some xs
      rw [hocc]
      refine mapM_inverse (fun a z hz => ?_) _ _ hzs
      obtain ⟨z', hz', rfl⟩ := map_some.1 hz
      exact decode_embed t a z' hz'
    · cases h
  | .table k w, x, v, h => by
    simp only [embedV] at h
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
      simp only [decodeV, hco, hc]
      show ((occupied sv).mapM (fun
          | [zk, zv] => (decodeV L k zk).bind fun a => (decodeV L w zv).map fun b => (a, b)
          | _ => none)).bind (uniqueKeys (Ty.semWith (Dsl.val T) k).2) = some x
      rw [hocc]; erw [hx]
      exact dite_eq_left x.2
    · cases h
theorem decodeVs_embed : (ts : List Ty) → (x : Ty.dens T ts) → (vals : List Val) → embedVs L ts x = some vals →
    decodeVs L ts vals = some x
  | [], (), vals, h => by cases h; rfl
  | t :: ts, (x, xs), vals, h => by
    obtain ⟨v, hv, h⟩ := bind_some.1 h
    obtain ⟨vs, hvs, rfl⟩ := map_some.1 h
    simp [decodeVs, decode_embed t x v hv, decodeVs_embed ts xs vs hvs]; rfl
theorem decodeAlts_embed (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (x : Ty.alts T vs) → (v : Val) →
    embedAlts L d k vs x = some v → decodeAlts L d k vs v = some x
  | k, ⟨_, fs⟩ :: _, .inl x, v, h => by
    obtain ⟨vals, hv, rfl⟩ := map_some.1 h
    simp [decodeAlts, decodeFields_embed fs x vals hv]; rfl
  | k, _ :: vs, .inr y, v, h => by
    have h' : embedAlts L d (k + 1) vs y = some v := h
    have hy := decodeAlts_embed d (k + 1) vs y v h'
    obtain ⟨d', k', vals, rfl, hk⟩ := embedAlts_ctor d (k + 1) vs y _ h'
    have hne : ¬(d' = d ∧ k' = k) := fun ⟨_, h⟩ => by omega
    simp [decodeAlts, hne, hy]; rfl
theorem embedAlts_ctor (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (x : Ty.alts T vs) → (v : Val) →
    embedAlts L d k vs x = some v → ∃ d' k' vals, v = .ctor d' k' vals ∧ k ≤ k'
  | k, ⟨_, fs⟩ :: _, .inl x, v, h => by
    obtain ⟨vals, _, rfl⟩ := map_some.1 h
    exact ⟨d, k, vals, rfl, Nat.le_refl k⟩
  | k, _ :: vs, .inr y, v, h => by
    obtain ⟨d', k', vals, rfl, hk⟩ := embedAlts_ctor d (k + 1) vs y v h
    exact ⟨d', k', vals, rfl, by omega⟩
theorem decodeFields_embed : (ts : List (Field Ty)) → (x : Ty.fdens T ts) → (vals : List Val) → embedFields L ts x = some vals →
    decodeFields L ts vals = some x
  | [], (), vals, h => by cases h; rfl
  | ⟨_, t⟩ :: ts, (x, xs), vals, h => by
    obtain ⟨v, hv, h⟩ := bind_some.1 h
    obtain ⟨vs, hvs, rfl⟩ := map_some.1 h
    simp [decodeFields, decode_embed t x v hv, decodeFields_embed ts xs vs hvs]; rfl
end

theorem embed_rel (t : Ty) (x : t.den T) (v : Val) (h : embedV L t x = some v) : RelV L t x v :=
  decode_rel t v x (decode_embed t x v h)

end

end Tazuna.Smt
