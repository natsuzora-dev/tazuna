import Tazuna.Smt.TermTable

/-! Handles typed by the table they are in, and values built from a table. A builder takes handles of `t` and gives a
`Grown t F`: the bigger table, the proof that it keeps `t`, and its value typed by that table. A handle moves to a
table that keeps its own with `lift`, which costs nothing at run time and keeps its value (`TmIn.den_lift`), so what a
claim says of a built value holds in every later table without restating it. -/

namespace Tazuna.Smt

namespace Tm

/-- `x` names a node of sort `s` in `t`. -/
def Valid {s : SmtSort} (t : TermTable) (x : Tm s) : Prop := x.id < t.size ∧ t.sortAt x.id = s

instance {s : SmtSort} {t : TermTable} {x : Tm s} : Decidable (x.Valid t) := inferInstanceAs (Decidable (_ ∧ _))

theorem Valid.le {s : SmtSort} {t t' : TermTable} {x : Tm s} (h : x.Valid t) (hle : t.Le t') : x.Valid t' :=
  ⟨hle.lt h.1, by rw [TermTable.sortAt_eq, TermTable.unfold_le hle h.1, ← TermTable.sortAt_eq]; exact h.2⟩

end Tm

/-- A node of sort `s` in `t`. Its table is in its type, so it is read only in tables that keep `t`; at run time it is
its id. -/
structure TmIn (t : TermTable) (s : SmtSort) where
  id : Nat
  valid : (⟨id⟩ : Tm s).Valid t

namespace TmIn

variable {t t' : TermTable} {s : SmtSort}

/-- The handle for layers not typed by their table yet. -/
@[inline] def tm (x : TmIn t s) : Tm s := ⟨x.id⟩

@[inline] def lift (x : TmIn t s) (h : t.Le t') : TmIn t' s := ⟨x.id, x.valid.le h⟩

@[simp] theorem lift_id (x : TmIn t s) (h : t.Le t') : (x.lift h).id = x.id := rfl

theorem id_lt (x : TmIn t s) : x.id < t.size := x.valid.1

theorem sortAt_id (x : TmIn t s) : t.sortAt x.id = s := x.valid.2

/-- The node at the handle, as the table stores it. -/
@[inline] def node (x : TmIn t s) : Node := t.node x.id x.valid.1

noncomputable def den (x : TmIn t s) (M : SolverModel) : Val := t.den M x.id

@[simp] theorem den_lift (x : TmIn t s) (h : t.Le t') (M : SolverModel) : (x.lift h).den M = x.den M :=
  TermTable.den_le h M x.valid.1

end TmIn

/-- A value built from `t`: the table it is in, which keeps `t`'s nodes. -/
structure Grown (t : TermTable) (F : TermTable → Type) where
  tab : TermTable
  le : t.Le tab
  val : F tab

namespace Grown

variable {t : TermTable} {F G : TermTable → Type} {s : SmtSort}

@[inline] def pure (a : F t) : Grown t F := ⟨t, .refl t, a⟩

/-- The continuation gets the growth proof, with which it lifts the handles it still uses. -/
@[inline] def bind (x : Grown t F) (k : {t' : TermTable} → t.Le t' → F t' → Grown t' G) : Grown t G :=
  let r := k x.le x.val
  ⟨r.tab, x.le.trans r.le, r.val⟩

/-- `bind` whose continuation also gets the claim `hx` on the value, for values whose own proofs need it. -/
@[inline] def bindSat {P : {t' : TermTable} → F t' → Prop} (x : Grown t F) (hx : P x.val)
    (k : {t' : TermTable} → t.Le t' → (a : F t') → P a → Grown t' G) : Grown t G :=
  let r := k x.le x.val hx
  ⟨r.tab, x.le.trans r.le, r.val⟩

/-- The value at a built handle: an observation that does not depend on the table's type, so it rewrites through
`bind`. -/
noncomputable def den (x : Grown t (TmIn · s)) (M : SolverModel) : Val := x.val.den M

/-- A claim on the built value. -/
def Sat (x : Grown t F) (P : {t' : TermTable} → F t' → Prop) : Prop := P x.val

@[simp] theorem val_den (x : Grown t (TmIn · s)) (M : SolverModel) : x.val.den M = x.den M := rfl

@[simp] theorem bind_den (x : Grown t F) (k : {t' : TermTable} → t.Le t' → F t' → Grown t' (TmIn · s))
    (M : SolverModel) : (x.bind k).den M = (k x.le x.val).den M := rfl

@[simp] theorem bindSat_den {P : {t' : TermTable} → F t' → Prop} (x : Grown t F) (hx : P x.val)
    (k : {t' : TermTable} → t.Le t' → (a : F t') → P a → Grown t' (TmIn · s)) (M : SolverModel) :
    (x.bindSat hx k).den M = (k x.le x.val hx).den M := rfl

@[simp] theorem pure_den (a : TmIn t s) (M : SolverModel) : (Grown.pure (F := (TmIn · s)) a).den M = a.den M := rfl

@[simp] theorem bind_sat (x : Grown t F) (k : {t' : TermTable} → t.Le t' → F t' → Grown t' G)
    (P : {t' : TermTable} → G t' → Prop) : (x.bind k).Sat P ↔ (k x.le x.val).Sat P := Iff.rfl

end Grown

end Tazuna.Smt
