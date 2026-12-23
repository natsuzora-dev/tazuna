import Tazuna.Smt.Encode.Colls
import Tazuna.Smt.Errors
import Tazuna.Smt.Kept

/-! Builds whose claim is their type: conditions exact for a proposition, and several builds whose gaps are all reported. -/
namespace Tazuna.Smt
variable {t : TermTable}

/-- `c` is built in `X` and holds in a model exactly where `φ` does. -/
def Decides (φ : Prop) (X : TermTable) (c : Tm .bool) : Prop := c.Valid X ∧ ∀ M, (X.Holds M c ↔ φ)

theorem Decides.le {φ : Prop} {X Y : TermTable} {c : Tm .bool} (h : Decides φ X c) (hle : X.Le Y) : Decides φ Y c :=
  ⟨h.1.le hle, fun M => (TermTable.Holds.le hle h.1.1).trans (h.2 M)⟩

/-- A condition that decides `φ`. -/
abbrev Exact (φ : Prop) := In (Decides φ)

namespace Exact
variable {φ ψ : Prop}

@[inline, reducible] def term (c : Exact φ t) : TmIn t .bool := ⟨c.val.id, c.valid.1⟩

def true : Build t (Exact True) :=
  let r := G.lit (t := t) .true
  ⟨r.tab, r.le, r.val.tm, r.val.valid, fun M => iff_of_true ((G.lit_holds .true _ (.refl _) M).2 rfl) trivial⟩

def and (a : Exact φ t) (b : Exact ψ t) : Build t (Exact (φ ∧ ψ)) :=
  let r := G.andT a.term b.term
  ⟨r.tab, r.le, r.val.tm, r.val.valid, fun M => (G.andT_holds _ _ _ (.refl _) M).trans (and_congr ((a.valid.le r.le).2 M) ((b.valid.le r.le).2 M))⟩

@[inline] def of_iff (h : φ ↔ ψ) (c : Exact φ t) : Exact ψ t := ⟨c.val, c.valid.1, fun M => (c.valid.2 M).trans h⟩
end Exact

/-- A build that reports every gap it meets. -/
abbrev Report (t : TermTable) (F : TermTable → Type) := Build t fun u => Except (List EncodeGaps) (F u)

/-- Each element's value is what `P` says. -/
def AllItems {α : Type} {β : α → Type} (P : TermTable → (x : α) → β x → Prop) {xs : List α} (X : TermTable) (p : PerItem β xs) : Prop :=
  ∀ q ∈ p.toSigma, P X q.1 q.2

instance {α : Type} {β : α → Type} {P : TermTable → (x : α) → β x → Prop} [h : ∀ x, Stays fun X b => P X x b] {xs : List α} :
    Stays (AllItems P (xs := xs)) := ⟨fun hp hle q hq => (h q.1).le (hp q hq) hle⟩

namespace Report
variable {α β : Type} {P : TermTable → α → Prop} {Q : TermTable → β → Prop}

instance : Stays fun _ (_ : α) => True := ⟨fun _ _ => trivial⟩

/-- A build, its gap as a one-element list. -/
@[inline] def one {F : TermTable → Type} (x : BuildE t F) : Report t F := ⟨x.tab, x.le, single x.val⟩

/-- A value checked before anything is built. -/
@[inline] def check (x : Except (List EncodeGaps) α) : Report t (In fun _ (_ : α) => True) :=
  .pure (match x with | .ok a => .ok ⟨a, trivial⟩ | .error e => .error e)

/-- What `k` reports on what `x` builds, or `x`'s gaps. -/
@[inline] def andThen {F G : TermTable → Type} (x : Report t F) (k : {u : TermTable} → t.Le u → F u → Report u G) : Report t G :=
  x.bind fun h a => match a with | .ok a => k h a | .error e => .pure (.error e)

/-- What `k` reports on a part of the layout, or that part's gap. -/
@[inline] def look {F : TermTable → Type} (x : Except EncodeGaps α) (k : α → Report t F) : Report t F :=
  match x with | .ok a => k a | .error e => .pure (single (.error e))

/-- Both builds, or every gap of the two. -/
@[inline] def both [Stays P] (x : Report t (In P)) (y : {u : TermTable} → t.Le u → Report u (In Q)) : Report t (In (BothIn P Q)) :=
  x.bind fun h0 a => (y h0).bind fun h b => .pure ((fun p => ⟨(p.1.val, p.2.val), Stays.le p.1.valid h, p.2.valid⟩) <$> Smt.both a b)

@[inline] def map (f : α → β) (h : ∀ {X a}, P X a → Q X (f a)) (x : Report t (In P)) : Report t (In Q) :=
  ⟨x.tab, x.le, (fun a => ⟨f a.val, h a.valid⟩) <$> x.val⟩

/-- A build for each element of a list, or every element's gaps. -/
def ofMemAll {β : α → Type} {P : TermTable → (x : α) → β x → Prop} [∀ x, Stays fun X b => P X x b] : {xs : List α} → {t : TermTable} →
    (f : {u : TermTable} → t.Le u → (x : α) → x ∈ xs → Report u (In fun X b => P X x b)) →
    Report t (In (AllItems P (xs := xs)))
  | [], _, _ => .pure (.ok ⟨.nil, fun _ h => nomatch h⟩)
  | _ :: _, _, f => (f (.refl _) _ List.mem_cons_self).bind fun h0 a =>
    (ofMemAll fun h y hy => f (h0.trans h) y (List.mem_cons_of_mem _ hy)).bind fun h b =>
    .pure ((fun p => ⟨.cons p.1.val p.2.val, fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Stays.le (V := fun X b => P X _ b) p.1.valid h
      · exact p.2.valid q hq⟩) <$> Smt.both a b)

end Report
end Tazuna.Smt
