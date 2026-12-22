import Tazuna.Smt.TermTable

/-! Handles typed by the table they are in, and values built from a table. A builder takes handles of `t` and gives a
`Build t F`: the bigger table, the proof that it keeps `t`, and its value typed by that table. A handle moves to a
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

/-- `V` keeps holding in every table that keeps the one it holds in. -/
class Stays {α : Type} (V : TermTable → α → Prop) : Prop where
  le {t t' : TermTable} {x : α} : V t x → t.Le t' → V t' x

/-- A plain value whose handles are in `t`, with one proof, so moving it to a table that keeps `t` costs nothing. `V`
says what it is for a value's handles to be in a table. -/
structure In {α : Type} (V : TermTable → α → Prop) (t : TermTable) where
  val : α
  valid : V t val

namespace In

variable {α : Type} {V : TermTable → α → Prop} {t t' : TermTable}

@[inline] def lift [Stays V] (x : In V t) (h : t.Le t') : In V t' := ⟨x.val, Stays.le x.valid h⟩

@[simp] theorem lift_val [Stays V] (x : In V t) (h : t.Le t') : (x.lift h).val = x.val := rfl

end In

instance {s : SmtSort} : Stays (@Tm.Valid s) := ⟨Tm.Valid.le⟩

/-- Each member of `xs` is in `t`. -/
abbrev AllIn {β : Type} (V : TermTable → β → Prop) (t : TermTable) (xs : List β) : Prop := ∀ x ∈ xs, V t x

theorem AllIn.le {β : Type} {V : TermTable → β → Prop} [Stays V] {t t' : TermTable} {xs : List β} (h : AllIn V t xs)
    (hle : t.Le t') : AllIn V t' xs := fun x hx => Stays.le (h x hx) hle

instance {β : Type} {V : TermTable → β → Prop} [Stays V] : Stays (AllIn V) := ⟨AllIn.le⟩

theorem AllIn.nil {β : Type} {V : TermTable → β → Prop} {t : TermTable} : AllIn V t [] := fun _ h => nomatch h

theorem AllIn.cons_iff {β : Type} {V : TermTable → β → Prop} {t : TermTable} {x : β} {xs : List β} :
    AllIn V t (x :: xs) ↔ V t x ∧ AllIn V t xs := List.forall_mem_cons

theorem AllIn.append_iff {β : Type} {V : TermTable → β → Prop} {t : TermTable} {xs ys : List β} :
    AllIn V t (xs ++ ys) ↔ AllIn V t xs ∧ AllIn V t ys := List.forall_mem_append

@[inline] def In.append {β : Type} {V : TermTable → β → Prop} {t : TermTable} (a b : In (AllIn V) t) : In (AllIn V) t :=
  ⟨a.val ++ b.val, fun x hx => (List.mem_append.1 hx).elim (a.valid x) (b.valid x)⟩

instance {β : Type} {V : TermTable → β → Prop} {t : TermTable} : Append (In (AllIn V) t) := ⟨In.append⟩

/-- A node of sort `s` in `t`. Its table is in its type, so it is read only in tables that keep `t`; at run time it is
its id. -/
structure TmIn (t : TermTable) (s : SmtSort) where
  id : Nat
  valid : (⟨id⟩ : Tm s).Valid t

namespace TmIn

variable {t t' : TermTable} {s : SmtSort}

/-- The handle without its table, as the records that keep one proof for all their handles hold it. -/
@[inline] def tm (x : TmIn t s) : Tm s := ⟨x.id⟩

@[inline] def lift (x : TmIn t s) (h : t.Le t') : TmIn t' s := ⟨x.id, x.valid.le h⟩

/-- The plain handle with its proof, as lists of handles hold it. -/
@[inline, reducible] def plain (x : TmIn t s) : In (@Tm.Valid s) t := ⟨x.tm, x.valid⟩

/-- The handle at a sort equal to its own. -/
@[inline] def cast {s' : SmtSort} (h : s = s') (x : TmIn t s) : TmIn t s' := ⟨x.id, h ▸ x.valid⟩

@[simp] theorem tm_mk (x : Tm s) (h : (⟨x.id⟩ : Tm s).Valid t) : (⟨x.id, h⟩ : TmIn t s).tm = x := rfl

@[simp] theorem lift_id (x : TmIn t s) (h : t.Le t') : (x.lift h).id = x.id := rfl

@[simp] theorem lift_tm (x : TmIn t s) (h : t.Le t') : (x.lift h).tm = x.tm := rfl

theorem id_lt (x : TmIn t s) : x.id < t.size := x.valid.1

theorem sortAt_id (x : TmIn t s) : t.sortAt x.id = s := x.valid.2

/-- The node at the handle, as the table stores it. -/
@[inline] def node (x : TmIn t s) : Node := t.node x.id x.valid.1

noncomputable def den (x : TmIn t s) (M : SolverModel) : Val := t.den M x.id

@[simp] theorem den_lift (x : TmIn t s) (h : t.Le t') (M : SolverModel) : (x.lift h).den M = x.den M :=
  TermTable.den_le h M x.valid.1

/-- A handle's value read in a table that keeps its own. -/
theorem den_at (x : TmIn t s) (h : t.Le t') (M : SolverModel) : t'.den M x.id = x.den M :=
  TermTable.den_le h M x.valid.1

end TmIn

/-- A value built from `t`: the table it is in, which keeps `t`'s nodes. -/
structure Build (t : TermTable) (F : TermTable → Type) where
  tab : TermTable
  le : t.Le tab
  val : F tab

namespace Build

variable {t : TermTable} {F G : TermTable → Type} {s : SmtSort}

@[inline] def pure (a : F t) : Build t F := ⟨t, .refl t, a⟩

/-- The continuation gets the growth proof, with which it lifts the handles it still uses. -/
@[inline] def bind (x : Build t F) (k : {t' : TermTable} → t.Le t' → F t' → Build t' G) : Build t G :=
  let r := k x.le x.val
  ⟨r.tab, x.le.trans r.le, r.val⟩

/-- `bind` whose continuation also gets the claim `hx` on the value, for values whose own proofs need it. -/
@[inline] def bindSat {P : {t' : TermTable} → F t' → Prop} (x : Build t F) (hx : P x.val)
    (k : {t' : TermTable} → t.Le t' → (a : F t') → P a → Build t' G) : Build t G :=
  let r := k x.le x.val hx
  ⟨r.tab, x.le.trans r.le, r.val⟩

/-- The value at a built handle: an observation that does not depend on the table's type, so it rewrites through
`bind`. -/
noncomputable def den (x : Build t (TmIn · s)) (M : SolverModel) : Val := x.val.den M

/-- `x` as built from a table that `x`'s start keeps: from a fork, whose nodes go to a segment of their own, or from
the empty table, for a value whose start no reader needs (`Rooted`). -/
@[inline] def weaken {t₀ : TermTable} (h : t₀.Le t) (x : Build t F) : Build t₀ F := ⟨x.tab, h.trans x.le, x.val⟩

@[simp] theorem weaken_den {t₀ : TermTable} (h : t₀.Le t) (x : Build t (TmIn · s)) (M : SolverModel) :
    (x.weaken h).den M = x.den M := rfl

/-- A claim on the built value. -/
def Sat (x : Build t F) (P : {t' : TermTable} → F t' → Prop) : Prop := P x.val

@[simp] theorem val_den (x : Build t (TmIn · s)) (M : SolverModel) : x.val.den M = x.den M := rfl

@[simp] theorem bind_den (x : Build t F) (k : {t' : TermTable} → t.Le t' → F t' → Build t' (TmIn · s))
    (M : SolverModel) : (x.bind k).den M = (k x.le x.val).den M := rfl

@[simp] theorem bindSat_den {P : {t' : TermTable} → F t' → Prop} (x : Build t F) (hx : P x.val)
    (k : {t' : TermTable} → t.Le t' → (a : F t') → P a → Build t' (TmIn · s)) (M : SolverModel) :
    (x.bindSat hx k).den M = (k x.le x.val hx).den M := rfl

@[simp] theorem pure_den (a : TmIn t s) (M : SolverModel) : (Build.pure (F := (TmIn · s)) a).den M = a.den M := rfl

/-- The claim `Q` on the built value, in every table that keeps the one it is in: the form of a claim that speaks of
tables, read where later values are built. -/
def Keeps (x : Build t F) (Q : {u : TermTable} → TermTable → F u → Prop) : Prop := ∀ X, x.tab.Le X → Q X x.val

variable {Q Q' : {u : TermTable} → TermTable → F u → Prop}

/-- What is built, with a claim that holds of it. -/
@[inline] def sure (x : Build t F) {P : {u : TermTable} → F u → Prop} (h : x.Sat P) : Build t fun u => { a : F u // P a } :=
  ⟨x.tab, x.le, x.val, h⟩

/-- A claim on what a `bind` builds is one on what its continuation builds. -/
theorem keeps_bind {x : Build t F} {k : {t' : TermTable} → t.Le t' → F t' → Build t' G}
    {Q : {u : TermTable} → TermTable → G u → Prop} (h : (k x.le x.val).Keeps Q) : (x.bind k).Keeps Q := h

theorem Keeps.mono {x : Build t F} (h : x.Keeps Q) (hq : ∀ X, x.tab.Le X → Q X x.val → Q' X x.val) : x.Keeps Q' :=
  fun X hX => hq X hX (h X hX)

theorem Keeps.and {x : Build t F} (h : x.Keeps Q) (h' : x.Keeps Q') : x.Keeps fun X r => Q X r ∧ Q' X r :=
  fun X hX => ⟨h X hX, h' X hX⟩

/-- A claim of each `i`, as one claim of them all. -/
theorem Keeps.forall {ι : Type} {x : Build t F} {Q : ι → {t' : TermTable} → TermTable → F t' → Prop} (h : ∀ i, x.Keeps (Q i)) :
    x.Keeps fun X r => ∀ i, Q i X r := fun X hX i => h i X hX

theorem Keeps.weaken {t₀ : TermTable} {x : Build t F} (h : x.Keeps Q) (hle : t₀.Le t) : (x.weaken hle).Keeps Q := h

/-- A claim on what a `bind` builds, from the claim `hx` on what it binds, which the continuation's proof gets. -/
theorem Keeps.bind {x : Build t F} {k : {t' : TermTable} → t.Le t' → F t' → Build t' G}
    {Q : {u : TermTable} → TermTable → G u → Prop} (hx : x.Keeps Q')
    (hk : ∀ {t' : TermTable} (h : t.Le t') (a : F t'), (∀ X, t'.Le X → Q' X a) → (k h a).Keeps Q) :
    (x.bind k).Keeps Q :=
  hk x.le x.val hx

end Build

/-- A build that any table can take. -/
abbrev Make (F : TermTable → Type) := (t : TermTable) → Build t F

/-- Values whose nodes are in a table of their own, with no start a reader needs. -/
abbrev Rooted (F : TermTable → Type) := Build .empty F

/-- `a` with its table. -/
@[inline] def Rooted.of {F : TermTable → Type} (t : TermTable) (a : F t) : Rooted F := ⟨t, TermTable.empty_le t, a⟩

@[simp] theorem Rooted.of_tab {F : TermTable → Type} (t : TermTable) (a : F t) : (Rooted.of t a).tab = t := rfl

@[simp] theorem Rooted.of_val {F : TermTable → Type} (t : TermTable) (a : F t) : (Rooted.of t a).val = a := rfl

end Tazuna.Smt
