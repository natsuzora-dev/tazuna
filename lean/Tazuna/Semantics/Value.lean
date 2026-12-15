import Tazuna.Semantics.Structure

namespace Tazuna.Ir

variable {T : List TypeDecl}

abbrev Ty.sem (T : List TypeDecl) (t : Ty) : Carrier := Ty.semWith (Dsl.val T) t
abbrev Ty.den (T : List TypeDecl) (t : Ty) : Type := (t.sem T).1
abbrev Ty.dens (T : List TypeDecl) (ts : List Ty) : Type := (Ty.semsWith (Dsl.val T) ts).1
abbrev Ty.alts (T : List TypeDecl) (vs : List (Alt Ty)) : Type := (Ty.semAltsWith (Dsl.val T) vs).1
abbrev Ty.fdens (T : List TypeDecl) (fs : List (Field Ty)) : Type := (Ty.semFieldsWith (Dsl.val T) fs).1
abbrev Ty.deq (T : List TypeDecl) (t : Ty) : t.den T → t.den T → Bool := (t.sem T).2

def Var.get : {Γ : List Ty} → {t : Ty} → Var Γ t → Ty.dens T Γ → t.den T
  | _ :: _, _, .here, (x, _) => x
  | _ :: _, _, .there v, (_, xs) => v.get xs

namespace Dens

def append : {a b : List Ty} → Ty.dens T a → Ty.dens T b → Ty.dens T (a ++ b)
  | [], _, (), ys => ys
  | _ :: _, _, (x, xs), ys => (x, append xs ys)

def get : {ts : List Ty} → Ty.dens T ts → (k : Fin ts.length) → (ts.get k).den T
  | _ :: _, (x, _), ⟨0, _⟩ => x
  | _ :: _, (_, xs), ⟨k + 1, h⟩ => get xs ⟨k, Nat.lt_of_succ_lt_succ h⟩

def field : {ts : List Ty} → {t : Ty} → Ty.dens T ts → (k : Nat) → ts[k]? = some t → t.den T
  | [], _, _, _, h => nomatch h
  | _ :: _, _, (x, _), 0, h => by simp at h; exact h ▸ x
  | _ :: _, _, (_, xs), k + 1, h => field xs k (by simpa using h)

end Dens

namespace Alts

def inj : {vs : List (Alt Ty)} → (v : Fin vs.length) → Ty.dens T (vs.get v).tys → Ty.alts T vs
  | _ :: _, ⟨0, _⟩, x => .inl (Fields.ofDens x)
  | _ :: _, ⟨k + 1, h⟩, x => .inr (inj ⟨k, Nat.lt_of_succ_lt_succ h⟩ x)

def view : {vs : List (Alt Ty)} → Ty.alts T vs → (v : Fin vs.length) × Ty.dens T (vs.get v).tys
  | [], e => nomatch e
  | _ :: _, .inl x => ⟨⟨0, by simp⟩, Fields.toDens x⟩
  | _ :: _, .inr y =>
    let ⟨⟨k, h⟩, x⟩ := view y
    ⟨⟨k + 1, by simp; omega⟩, x⟩

def proj : {vs : List (Alt Ty)} → Ty.alts T vs → (v : Fin vs.length) → Option (Ty.dens T (vs.get v).tys)
  | _ :: _, .inl x, ⟨0, _⟩ => some (Fields.toDens x)
  | _ :: _, .inr y, ⟨k + 1, h⟩ => proj y ⟨k, Nat.lt_of_succ_lt_succ h⟩
  | _ :: _, .inl _, ⟨_ + 1, _⟩ | _ :: _, .inr _, ⟨0, _⟩ => none

def only {a : Alt Ty} : Ty.alts T [a] → Ty.dens T a.tys
  | .inl x => Fields.toDens x

theorem view_inj : {vs : List (Alt Ty)} → (v : Fin vs.length) → (x : Ty.dens T (vs.get v).tys) → (view (inj v x)).1 = v
  | _ :: _, ⟨0, _⟩, _ => rfl
  | _ :: _, ⟨k + 1, h⟩, x => by
    have := view_inj (v := ⟨k, Nat.lt_of_succ_lt_succ h⟩) x
    simp only [inj, view, this]

theorem inj_view : {vs : List (Alt Ty)} → (x : Ty.alts T vs) → inj (view x).1 (view x).2 = x
  | [], e => nomatch e
  | _ :: _, .inl x => congrArg Sum.inl (Fields.ofDens_toDens x)
  | _ :: _, .inr y => by
    have := inj_view y
    simp only [view, inj]
    exact congrArg Sum.inr this

end Alts

def Ty.ofBool (b : Bool) : Ty.bool.den T := b

def Ty.toBool (b : Bool) : Bool := b


theorem bagBeq_perm {α : Type} (f : α → α → Bool) {xs xs' ys ys' : List α} (hx : xs.Perm xs') (hy : ys.Perm ys') :
    bagBeq f xs ys = bagBeq f xs' ys' := by
  simp only [bagBeq, countBy, hx.length_eq, hy.length_eq, hx.all_eq, fun z => (hx.filter (f z)).length_eq,
    fun z => (hy.filter (f z)).length_eq]

theorem Ty.deq_bag_perm (t : Ty) {xs ys : List (t.den T)} (h : xs.Perm ys) : Ty.deq T (.bag t) xs ys = true := by
  show bagBeq (Ty.deq T t) xs ys = true
  simp only [bagBeq, countBy, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  exact ⟨h.length_eq, fun x _ => (h.filter _).length_eq⟩

end Tazuna.Ir
