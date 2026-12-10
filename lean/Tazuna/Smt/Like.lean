import Tazuna.Smt.Kept

namespace Tazuna.Smt

open Tazuna.Ir

/-- `y` has a value wherever `x` has one, the two related by `R`: the encoders' gaps do not depend on the terms they
are given (`encode_like`), only on the types and the code. -/
def Fwd {ε α β : Type} (R : α → β → Prop) : Except ε α → Except ε β → Prop
  | .ok a, y => ∃ b, y = .ok b ∧ R a b
  | .error _, _ => True

section
variable {ε α β γ δ : Type}

theorem fwd_placed {α β : Type} {R : α → β → Prop} {pl : SpecPlace} {x : Except EncodeGap α} {y : Except EncodeGap β}
    (h : Fwd R x y) : Fwd R (placed pl x) (placed pl y) := by
  cases x with
  | error _ => trivial
  | ok a => obtain ⟨b, rfl, hr⟩ := h; exact ⟨b, rfl, hr⟩

theorem fwd_ok {R : α → β → Prop} {a : α} {b : β} (h : R a b) : Fwd R (.ok a : Except ε α) (.ok b) := ⟨b, rfl, h⟩

theorem fwd_bind {R : α → β → Prop} {R' : γ → δ → Prop} {x : Except ε α} {y : Except ε β}
    {f : α → Except ε γ} {g : β → Except ε δ} (h : Fwd R x y) (hf : ∀ a b, R a b → Fwd R' (f a) (g b)) :
    Fwd R' (x >>= f) (y >>= g) := by
  cases x with
  | error _ => trivial
  | ok a => obtain ⟨b, rfl, hab⟩ := h; exact hf a b hab

theorem fwd_same (x : Except ε α) : Fwd Eq x x := by
  cases x with
  | error _ => trivial
  | ok a => exact ⟨a, rfl, rfl⟩

theorem fwd_bind_same {R' : γ → δ → Prop} {x : Except ε α} {f : α → Except ε γ} {g : α → Except ε δ}
    (hf : ∀ a, Fwd R' (f a) (g a)) : Fwd R' (x >>= f) (x >>= g) :=
  fwd_bind (fwd_same x) fun a _ h => h ▸ hf a

theorem fwd_mono {R R' : α → β → Prop} {x : Except ε α} {y : Except ε β} (h : Fwd R x y)
    (hR : ∀ a b, R a b → R' a b) : Fwd R' x y := by
  cases x with
  | error _ => trivial
  | ok a => obtain ⟨b, rfl, hab⟩ := h; exact ⟨b, rfl, hR a b hab⟩

theorem fwd_need {R : α → β → Prop} {r : EncodeGap} {o : Option α} {o' : Option β}
    (h : ∀ a, o = some a → ∃ b, o' = some b ∧ R a b) : Fwd R (need r o) (need r o') := by
  cases o with
  | none => trivial
  | some a => obtain ⟨b, hb, hab⟩ := h a rfl; subst hb; exact ⟨b, rfl, hab⟩

theorem fwd_ok_of {R : α → β → Prop} {x : Except ε α} {y : Except ε β} (h : Fwd R x y) {a : α} (hx : x = .ok a) :
    ∃ b, y = .ok b ∧ R a b := by
  subst hx; exact h

theorem fwd_mapM {R : α → β → Prop} {R' : γ → δ → Prop} {f : α → Except ε γ} {g : β → Except ε δ}
    (hf : ∀ a b, R a b → Fwd R' (f a) (g b)) :
    {xs : List α} → {ys : List β} → Forall2 R xs ys → Fwd (Forall2 R') (xs.mapM f) (ys.mapM g)
  | [], [], _ => fwd_ok trivial
  | _ :: _, [], h | [], _ :: _, h => h.elim
  | x :: xs, y :: ys, ⟨h, hs⟩ => by
    simp only [List.mapM_cons]
    exact fwd_bind (hf x y h) fun a b hab => fwd_bind (fwd_mapM hf hs) fun as bs habs => fwd_ok ⟨hab, habs⟩

end

theorem forall2_refl {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) : (xs : List α) → Forall2 R xs xs
  | [] => trivial
  | _ :: xs => ⟨h _, forall2_refl h xs⟩

theorem forall2_true {α β : Type} : {xs : List α} → {ys : List β} → xs.length = ys.length →
    Forall2 (fun _ _ => True) xs ys
  | [], [], _ => trivial
  | _ :: _, [], h | [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, h => ⟨trivial, forall2_true (by simpa using h)⟩

def Term.strLit? {s : SmtSort} : Term s → Option Str
  | .str n => some n
  | _ => none

/-- Where `x` is a string literal, so is `y`, the same one: the one shape of a term an encoder reads, a name given to an
external or own handle (`primCode`). -/
def TermLike {s : SmtSort} (x y : Term s) : Prop := ∀ n, x.strLit? = some n → y.strLit? = some n

section
variable {s : SmtSort}

theorem termLike_refl (x : Term s) : TermLike x x := fun _ h => h

theorem termLike_of_none {x y : Term s} (h : x.strLit? = none) : TermLike x y := fun _ hn => by simp [h] at hn

theorem strLit?_eq_none (hs : s ≠ .str) (x : Term s) : x.strLit? = none := by
  cases x <;> first | rfl | exact absurd rfl hs

theorem termLike_share {x y : Term s} (h : TermLike x y) : TermLike x.share y.share := by
  have e : ∀ t : Term s, t.share.strLit? = t.strLit? := fun t => by cases t <;> rfl
  intro n hn; rw [e] at hn ⊢; exact h n hn

end

section
variable {L : Layout}

def DslCoding.Like {s : SmtSort} : (c : DslCoding) → c.Code s → c.Code s → Prop
  | .closure, x, y => x.key = y.key
  | .name, x, y => x = y
  | .nameEnsures, x, y => x.1 = y.1 ∧ x.2.key = y.2.key
  | .term, _, _ => True

mutual
/-- Two codes of a type that the encoders treat alike: a function's give values wherever the other's do, at codes
alike; a closure's keys and a name are the same; a string's literal is the same. -/
def Like : (t : Ty) → Code L t → Code L t → Prop
  | .fn ps r, f, g => ∀ xs ys, Likes ps xs ys → Fwd (fun a b => Like r a.1 b.1) (f xs) (g ys)
  | .dsl k _, x, y => k.coding.Like x y
  | .str, x, y => TermLike x y
  | .list _, _, _ | .int, _, _ | .tuple _, _, _ | .adt .., _, _ | .param _, _, _ | .bag _, _, _ | .table .., _, _
  | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => True
def Likes : (ts : List Ty) → Codes L ts → Codes L ts → Prop
  | [], _, _ => True
  | t :: ts, (x, xs), (y, ys) => Like t x y ∧ Likes ts xs ys
end

abbrev EncLike (t : Ty) : Code L t × Term .bool → Code L t × Term .bool → Prop := fun a b => Like t a.1 b.1

def ItemsLike : {ss : List SmtSort} → SlotItems ss → SlotItems ss → Prop
  | [], _, _ => True
  | _ :: _, (a, xs), (b, ys) => TermLike a b ∧ ItemsLike xs ys

abbrev SlotLike {ss : List SmtSort} (a b : Slot ss) : Prop := ItemsLike a.2 b.2

theorem DslCoding.like_refl {s : SmtSort} : (c : DslCoding) → (x : c.Code s) → c.Like x x
  | .closure, _ => rfl
  | .name, _ => rfl
  | .nameEnsures, _ => ⟨rfl, rfl⟩
  | .term, _ => trivial

theorem DslCoding.like_share {s : SmtSort} : (c : DslCoding) → {x y : c.Code s} → c.Like x y →
    c.Like (c.share x) (c.share y)
  | .closure, _, _, h | .name, _, _, h | .nameEnsures, _, _, h | .term, _, _, h => h

theorem like_share : (t : Ty) → {x y : Code L t} → Like t x y → Like t (Code.share t x) (Code.share t y)
  | .fn .., _, _, h => h
  | .dsl k _, _, _, h => DslCoding.like_share k.coding h
  | .str, _, _, h => termLike_share h
  | .list _, _, _, _ | .int, _, _, _ | .tuple _, _, _, _ | .adt .., _, _, _ | .param _, _, _, _ | .bag _, _, _, _
  | .table .., _, _, _ | .point _, _, _, _ | .id, _, _, _ | .span, _, _, _ | .bool, _, _, _ => trivial

theorem likes_share : (ts : List Ty) → {xs ys : Codes L ts} → Likes ts xs ys →
    Likes ts (Codes.share ts xs) (Codes.share ts ys)
  | [], _, _, _ => trivial
  | t :: ts, (_, _), (_, _), ⟨h, hs⟩ => ⟨like_share t h, likes_share ts hs⟩

theorem likes_append : {a b : List Ty} → {xs xs' : Codes L a} → {ys ys' : Codes L b} → Likes a xs xs' →
    Likes b ys ys' → Likes (a ++ b) (Codes.append xs ys) (Codes.append xs' ys')
  | [], _, (), (), _, _, _, h => h
  | _ :: _, _, (_, _), (_, _), _, _, ⟨h, hs⟩, h' => ⟨h, likes_append hs h'⟩

theorem like_var : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → {σ σ' : Codes L Γ} → Likes Γ σ σ' →
    Like t (v.code σ) (v.code σ')
  | _ :: _, _, .here, (_, _), (_, _), ⟨h, _⟩ => h
  | _ :: _, _, .there v, (_, _), (_, _), ⟨_, h⟩ => like_var v h

/-- A term-coded type's codes are alike wherever their terms are. -/
theorem like_ofSorted? : {t : Ty} → {x y : Term (L.sort t)} → {c : Code L t} → Code.ofSorted? t x = some c →
    TermLike x y → ∃ c', Code.ofSorted? t y = some c' ∧ Like t c c'
  | .fn .., _, _, _, h, _ => by simp [Code.ofSorted?] at h
  | .dsl k _, _, _, _, h, _ => by
    cases k <;> first | exact ⟨_, rfl, trivial⟩ | simp [Code.ofSorted?, Dsl.coding, DslCoding.ofSorted?] at h
  | .str, _, _, _, h, hl => by cases h; exact ⟨_, rfl, hl⟩
  | .list _, _, _, _, h, _ | .int, _, _, _, h, _ | .tuple _, _, _, _, h, _ | .adt .., _, _, _, h, _
  | .param _, _, _, _, h, _ | .bag _, _, _, _, h, _ | .table .., _, _, _, h, _ | .point _, _, _, _, h, _
  | .id, _, _, _, h, _ | .span, _, _, _, h, _ | .bool, _, _, _, h, _ => by cases h; exact ⟨_, rfl, trivial⟩

theorem like_sorted? : {t : Ty} → {c c' : Code L t} → {x : Term (L.sort t)} → Code.sorted? t c = some x →
    Like t c c' → ∃ y, Code.sorted? t c' = some y ∧ TermLike x y
  | .fn .., _, _, _, h, _ => by simp [Code.sorted?] at h
  | .dsl k _, _, _, _, h, _ => by
    cases k <;> first | exact ⟨_, rfl, termLike_of_none (strLit?_eq_none (by simp [Layout.sort]) _)⟩ |
      simp [Code.sorted?, Dsl.coding, DslCoding.sorted?] at h
  | .str, _, _, _, h, hl => by cases h; exact ⟨_, rfl, hl⟩
  | .list _, _, _, _, h, _ | .tuple _, _, _, _, h, _ | .adt .., _, _, _, h, _
  | .param _, _, _, _, h, _ | .bag _, _, _, _, h, _ | .table .., _, _, _, h, _ | .id, _, _, _, h, _ => by
    cases h; exact ⟨_, rfl, termLike_of_none (strLit?_eq_none (by simp [Layout.sort]) _)⟩
  | .int, _, _, _, h, _ | .span, _, _, _, h, _ | .point _, _, _, _, h, _ | .bool, _, _, _, h, _ => by
    cases h; exact ⟨_, rfl, termLike_of_none (strLit?_eq_none (by simp [Layout.sort]) _)⟩

theorem fwd_sortedE {t : Ty} {c c' : Code L t} (h : Like t c c') :
    Fwd TermLike (Code.sortedE t c) (Code.sortedE t c') := by
  simp only [Code.sortedE]
  exact fwd_need fun _ hx => like_sorted? hx h

theorem fwd_ofSorted {t : Ty} {r : EncodeGap} {x y : Term (L.sort t)} (h : TermLike x y) :
    Fwd (Like t) (need r (Code.ofSorted? t x)) (need r (Code.ofSorted? t y)) := by
  exact fwd_need fun _ hc => like_ofSorted? hc h

theorem like_ofSorted {t : Ty} {x y : Term (L.sort t)} {h : t.termCoded = true} (hl : TermLike x y) :
    Like t (Code.ofSorted t x h) (Code.ofSorted t y h) := by
  obtain ⟨c', hc', hl'⟩ := like_ofSorted? (Code.ofSorted?_some (h := h)) hl
  rw [Code.ofSorted?_some (h := h)] at hc'
  cases hc'; exact hl'

theorem like_refl_of_termCoded : {t : Ty} → t.termCoded = true → (x : Code L t) → Like t x x
  | .fn .., h, _ => by simp [Ty.termCoded] at h
  | .dsl k _, _, x => DslCoding.like_refl k.coding x
  | .str, _, x => termLike_refl x
  | .list _, _, _ | .int, _, _ | .tuple _, _, _ | .adt .., _, _ | .param _, _, _ | .bag _, _, _ | .table .., _, _
  | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => trivial

theorem itemsLike_sels (dt k : Nat) (x y : Term (.dt dt)) : (ss : List SmtSort) → (j : Nat) →
    ItemsLike (SlotItems.sels dt k x ss j) (SlotItems.sels dt k y ss j)
  | [], _ => trivial
  | _ :: ss, j => ⟨termLike_of_none rfl, itemsLike_sels dt k x y ss (j + 1)⟩

theorem itemsLike_selItems (d k : Nat) (x y : Term (.dt d)) : (ts : List Ty) → (j : Nat) →
    ItemsLike (selItems (L := L) d k x ts j) (selItems d k y ts j)
  | [], _ => trivial
  | _ :: ts, j => ⟨termLike_of_none rfl, itemsLike_selItems d k x y ts (j + 1)⟩

theorem itemsLike_cast {ss ss' : List SmtSort} (e : ss = ss') {xs ys : SlotItems ss} (h : ItemsLike xs ys) :
    ItemsLike (xs.cast e) (ys.cast e) := by
  subst e; exact h

theorem likes_ofItems? : {ts : List Ty} → {xs ys : SlotItems (ts.map L.sort)} → {cs : Codes L ts} →
    Codes.ofItems? ts xs = some cs → ItemsLike xs ys → ∃ cs', Codes.ofItems? ts ys = some cs' ∧ Likes ts cs cs'
  | [], _, _, _, h, _ => by cases h; exact ⟨(), rfl, trivial⟩
  | _ :: _, (x, xs), (y, ys), _, h, ⟨hl, hls⟩ => by
    simp only [Codes.ofItems?] at h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨cs, hcs, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨c', hc', hl'⟩ := like_ofSorted? hc hl
    obtain ⟨cs', hcs', hls'⟩ := likes_ofItems? hcs hls
    exact ⟨(c', cs'), by simp [Codes.ofItems?, hc', hcs'], hl', hls'⟩

theorem fwd_ofItems {ts : List Ty} {r : EncodeGap} {xs ys : SlotItems (ts.map L.sort)} (h : ItemsLike xs ys) :
    Fwd (Likes ts) (need r (Codes.ofItems? ts xs)) (need r (Codes.ofItems? ts ys)) := by
  exact fwd_need fun _ hc => likes_ofItems? hc h

theorem codes_sorted?_isSome : {ts : List Ty} → {xs ys : Codes L ts} → {zs : List (Σ s, Term s)} →
    Codes.sorted? ts xs = some zs → Likes ts xs ys → ∃ zs', Codes.sorted? ts ys = some zs'
  | [], _, _, _, _, _ => ⟨[], rfl⟩
  | _ :: _, (x, xs), (y, ys), _, h, ⟨hl, hls⟩ => by
    simp only [Codes.sorted?] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨as, has, -⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, -⟩ := like_sorted? ha hl
    obtain ⟨bs, hbs⟩ := codes_sorted?_isSome has hls
    exact ⟨⟨L.sort _, b⟩ :: bs, by simp [Codes.sorted?, hb, hbs]⟩

theorem fwd_codesSorted {ts : List Ty} {r : EncodeGap} {xs ys : Codes L ts} (h : Likes ts xs ys) :
    Fwd (fun _ _ => True) (need r (Codes.sorted? ts xs)) (need r (Codes.sorted? ts ys)) := by
  exact fwd_need fun _ hz => (codes_sorted?_isSome hz h).imp fun _ h => ⟨h, trivial⟩

theorem termLike_fieldT {s : SmtSort} (d j : Nat) (x y : Term (.dt d)) (k n : Nat) :
    TermLike (s := s) (fieldT d j x k n) (fieldT d j y k n) := by
  cases n <;> exact termLike_of_none rfl

end

section
variable {L : Layout}

theorem fwd_adtCtor (i : Nat) (args : List Ty) (vs : List (Alt Ty)) (k : Nat) (fs fs' : List (Σ s, Term s)) :
    Fwd (fun _ _ => True) (adtCtor L i args vs k fs) (adtCtor L i args vs k fs') := by
  unfold adtCtor
  split
  · exact fwd_ok trivial
  · trivial

theorem fwd_ctorOf (t : Ty) (k : Nat) (fs fs' : List (Σ s, Term s)) :
    Fwd (fun _ _ => True) (ctorOf L t k fs) (ctorOf L t k fs') := by
  cases t <;> first | exact fwd_adtCtor _ _ _ _ _ _ | trivial

mutual
theorem encodePat_like : {t : Ty} → {Δ : List Ty} → (p : Pat t Δ) → {s s' : Code L t} → Like t s s' →
    Fwd (fun a b => Likes Δ a.2 b.2) (encodePat L p s) (encodePat L p s')
  | _, _, .wild, _, _, _ => fwd_ok trivial
  | _, _, .bind, _, _, h => fwd_ok ⟨h, trivial⟩
  | _, _, .int _, _, _, _ => fwd_ok trivial
  | _, _, .str _, _, _, _ => fwd_ok trivial
  | _, _, .bool _, _, _, _ => fwd_ok trivial
  | _, _, .tuple ps, s, s', _ => by
    simp only [encodePat]
    exact fwd_bind_same fun F => fwd_bind (fwd_ofItems (itemsLike_selItems _ _ _ _ _ _)) fun _ _ h =>
      encodePats_like ps h
  | _, _, .ctor v ps, s, s', _ => by
    simp only [encodePat]
    exact fwd_bind_same fun F => fwd_bind (fwd_ofItems (itemsLike_selItems _ _ _ _ _ _)) fun _ _ h =>
      fwd_bind (encodePats_like ps h) fun ⟨_, _⟩ ⟨_, _⟩ h => fwd_ok h
  | _, _, .as p, s, s', h => by
    simp only [encodePat]
    exact fwd_bind (encodePat_like p h) fun ⟨_, _⟩ ⟨_, _⟩ h' => fwd_ok (likes_append h' ⟨h, trivial⟩)
theorem encodePats_like : {ts : List Ty} → {Δ : List Ty} → (ps : Pats ts Δ) → {ss ss' : Codes L ts} → Likes ts ss ss' →
    Fwd (fun a b => Likes Δ a.2 b.2) (encodePats L ps ss) (encodePats L ps ss')
  | _, _, .nil, (), (), _ => fwd_ok trivial
  | _, _, .cons p ps, (_, _), (_, _), ⟨h, hs⟩ => by
    simp only [encodePats]
    exact fwd_bind (encodePat_like p h) fun ⟨_, _⟩ ⟨_, _⟩ h1 =>
      fwd_bind (encodePats_like ps hs) fun ⟨_, _⟩ ⟨_, _⟩ h2 => fwd_ok (likes_append h1 h2)
end

theorem fwd_eqCode (t : Ty) {x x' y y' : Code L t} (hx : Like t x x') (hy : Like t y y') :
    Fwd (fun _ _ => True) (eqCode L t x y) (eqCode L t x' y') := by
  unfold eqCode
  exact fwd_bind_same fun _ => fwd_bind (fwd_sortedE hx) fun _ _ _ => fwd_bind (fwd_sortedE hy) fun _ _ _ =>
    fwd_ok trivial

theorem fwd_encodeBin {a b c : Ty} (op : BinOp a b c) {x x' : Code L a} {y y' : Code L b} (hx : Like a x x')
    (hy : Like b y y') : Fwd (Like c) (encodeBin L op x y) (encodeBin L op x' y') := by
  cases op <;> simp only [encodeBin] <;>
    first | exact fwd_ok trivial | exact fwd_ok (termLike_of_none rfl) |
      exact fwd_bind (fwd_eqCode _ hx hy) fun _ _ _ => fwd_ok trivial

theorem fwd_collOf (c : Ty) (item : List Ty) (S S' : List (Slot (item.map L.sort))) (hs : L.sort c = .dt (L.dtOf c)) :
    Fwd (fun _ _ => True) (collOf L c item S hs) (collOf L c item S' hs) := by
  unfold collOf
  exact fwd_bind_same fun _ => fwd_bind_same fun _ => fwd_ok trivial

theorem fwd_listOf (t : Ty) {ts ts' : List (Term (L.sort t))} (h : ts.length = ts'.length) :
    Fwd (fun _ _ => True) (listOf L t ts) (listOf L t ts') := by
  unfold listOf
  refine fwd_bind_same fun _ => fwd_bind_same fun _ => ?_
  rw [h]
  split <;> exact fwd_ok trivial

theorem fwd_slotApply {ps : List Ty} {r : Ty} {f g : Code L (.fn ps r)} (hf : Like (.fn ps r) f g)
    {xs ys : SlotItems (ps.map L.sort)} (h : ItemsLike xs ys) : Fwd (EncLike r) (slotApply f xs) (slotApply g ys) := by
  unfold slotApply
  exact fwd_bind (fwd_ofItems h) fun _ _ hl => hf _ _ hl

theorem fwd_slotTerms {ps : List Ty} {r : Ty} {ss : List SmtSort} {f g : Code L (.fn ps r)} (hf : Like (.fn ps r) f g)
    {S S' : List (Slot ss)} (h : Forall2 SlotLike S S') (hss : ps.map L.sort = ss) :
    Fwd (Forall2 fun a b => TermLike a.1 b.1) (slotTerms f S hss) (slotTerms g S' hss) := by
  unfold slotTerms
  refine fwd_mapM (fun sl sl' hsl => ?_) h
  exact fwd_bind (fwd_slotApply hf (itemsLike_cast _ hsl)) fun ⟨_, _⟩ ⟨_, _⟩ hv =>
    fwd_bind (fwd_sortedE hv) fun _ _ ht => fwd_ok ht

theorem slotsLike_slotsOf (d dt n : Nat) (ss : List SmtSort) (x y : Term (.dt d)) :
    Forall2 SlotLike (slotsOf d dt n ss x) (slotsOf d dt n ss y) := by
  unfold slotsOf
  generalize List.range n = l
  induction l with
  | nil => trivial
  | cons i l ih => exact ⟨itemsLike_sels _ _ _ _ _ _, ih⟩

theorem termLike_pickT {s : SmtSort} (dv : Term s) : {xs ys : List (Term .bool × Term .bool × Term s)} →
    xs.length = ys.length → TermLike (Term.pickT dv xs) (Term.pickT dv ys)
  | [], [], _ => termLike_refl dv
  | _ :: _, _ :: _, _ => termLike_of_none rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem fwd_lookupCode (k v : Ty) {t t' : Term (L.sort (.table k v))} {key key' : Term (L.sort k)} :
    Fwd (fun a b => TermLike a.2 b.2) (lookupCode L k v t key) (lookupCode L k v t' key') := by
  unfold lookupCode
  refine fwd_bind_same fun ⟨_, n, dt⟩ => fwd_bind_same fun _ => fwd_bind_same fun _ => fwd_ok ?_
  exact termLike_pickT _ (by simp [hitQs, slotsOf])

theorem fwd_effectT (key : EffectKey) (input input' : Term (L.sort key.input)) (ens ens' answer answer' : List (Σ s, Term s)) :
    Fwd (fun _ _ => True) (effectT L key input ens answer) (effectT L key input' ens' answer') := by
  unfold effectT
  exact fwd_bind_same fun _ => fwd_bind_same fun _ => fwd_bind_same fun _ => fwd_bind_same fun _ => fwd_ok trivial

theorem fwd_ownT (key : OwnKey) (input input' : Term (L.sort key.input)) (answer answer' : List (Σ s, Term s)) :
    Fwd (fun _ _ => True) (ownT L key input answer) (ownT L key input' answer') := by
  unfold ownT
  exact fwd_bind_same fun _ => fwd_bind_same fun _ => fwd_bind_same fun _ => fwd_ok trivial

theorem fwd_pickCode (lt : Term .int → Term .int → Term .bool) (a : Ty) {b b' : Term (L.sort (.bag a))}
    {f g : Code L (.fn [a] .int)} (hf : Like (.fn [a] .int) f g) :
    Fwd (fun _ _ => True) (pickCode L lt a b f) (pickCode L lt a b' g) := by
  unfold pickCode
  refine fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind (fwd_slotTerms hf (slotsLike_slotsOf _ _ _ _ _ _) rfl) fun _ _ _ => ?_
  refine fwd_bind_same fun _ => ?_
  repeat (first | exact fwd_ok trivial | refine fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => ?_)

theorem eq_str_of_like {n : Str} {x : Term .str} (h : TermLike (.str n) x) : x = .str n := by
  have := h n rfl
  cases x <;> simp_all [Term.strLit?]

theorem primCode_like (p : Prim) (args : List Ty) (h : p.ok args = true) :
    Fwd (Like (p.ty.inst args)) (primCode L p args h) (primCode L p args h) := by
  match p, args, h with
  | .length, _, _ | .dateFromEpochDay, _, _ | .dateAddDays, _, _ | .dateDaysBetween, _, _
  | .durationMilliseconds, _, _ | .durationSeconds, _, _ | .durationMinutes, _, _ | .durationHours, _, _
  | .durationAdd, _, _ | .instantAdd, _, _ | .instantDiff, _, _ | .instantIsBefore, _, _ | .instantIsAfter, _, _ =>
    exact fwd_ok fun _ _ _ => fwd_ok trivial
  | .require, args, _ =>
    refine fwd_ok fun ⟨_, rej, next, ()⟩ ⟨_, rej', next', ()⟩ ⟨_, hr, hn, _⟩ => ?_
    exact fwd_bind (hn () () trivial) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_bind (fwd_sortedE hr) fun _ _ _ =>
      fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => fwd_ok trivial
  | .bagSize, args, _ =>
    exact fwd_ok fun _ _ _ => fwd_bind_same fun ⟨_, _, _⟩ => fwd_ok trivial
  | .bagFilter, args, _ | .bagCount, args, _ | .bagSum, args, _ | .bagAny, args, _ | .bagAll, args, _
  | .tableFilter, args, _ | .tableCount, args, _ | .tableAny, args, _ | .tableAll, args, _ =>
    refine fwd_ok fun ⟨_, f, ()⟩ ⟨_, g, ()⟩ ⟨_, hf, _⟩ => ?_
    exact fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind (fwd_slotTerms hf (slotsLike_slotsOf _ _ _ _ _ _) rfl) fun _ _ _ =>
      fwd_ok trivial
  | .bagMap, args, _ | .tableMap, args, _ =>
    refine fwd_ok fun ⟨_, f, ()⟩ ⟨_, g, ()⟩ ⟨_, hf, _⟩ => ?_
    exact fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind (fwd_slotTerms hf (slotsLike_slotsOf _ _ _ _ _ _) rfl) fun _ _ _ =>
      fwd_bind (fwd_collOf _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  | .bagInsert, args, _ =>
    refine fwd_ok fun ⟨_, x, ()⟩ ⟨_, x', ()⟩ ⟨_, hx, _⟩ => ?_
    exact fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind (fwd_sortedE hx) fun _ _ _ => fwd_ok trivial
  | .bagContains, args, _ =>
    refine fwd_ok fun ⟨_, x, ()⟩ ⟨_, x', ()⟩ ⟨_, hx, _⟩ => ?_
    exact fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind_same fun _ => fwd_bind (fwd_sortedE hx) fun _ _ _ => fwd_ok trivial
  | .bagMinBy, args, _ | .bagMaxBy, args, _ =>
    refine fwd_ok fun ⟨_, f, ()⟩ ⟨_, g, ()⟩ ⟨_, hf, _⟩ => ?_
    exact fwd_mono (fwd_pickCode _ _ hf) fun _ _ _ => trivial
  | .tableNew, args, _ =>
    exact fwd_ok fun _ _ _ => fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind_same fun _ => fwd_ok trivial
  | .tableSize, args, _ =>
    exact fwd_ok fun _ _ _ => fwd_bind_same fun ⟨_, _, _⟩ => fwd_ok trivial
  | .tableKeys, args, _ | .tableValues, args, _ =>
    exact fwd_ok fun _ _ _ => fwd_bind_same fun ⟨_, _, _⟩ => fwd_mono (fwd_collOf _ _ _ _ _) fun _ _ _ => trivial
  | .tableRemove, args, _ =>
    refine fwd_ok fun ⟨_, x, ()⟩ ⟨_, x', ()⟩ ⟨_, hx, _⟩ => ?_
    exact fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind_same fun _ => fwd_bind (fwd_sortedE hx) fun _ _ _ => fwd_ok trivial
  | .tableInsert, args, _ =>
    refine fwd_ok fun ⟨_, x, y, ()⟩ ⟨_, x', y', ()⟩ ⟨_, hx, hy, _⟩ => ?_
    exact fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind_same fun _ => fwd_bind (fwd_sortedE hx) fun _ _ _ =>
      fwd_bind (fwd_sortedE hy) fun _ _ _ => fwd_ok trivial
  | .bagFromList, args, _ =>
    exact fwd_ok fun _ _ _ => fwd_bind_same fun ⟨_, _, _⟩ => fwd_mono (fwd_collOf _ _ _ _ _) fun _ _ _ => trivial
  | .tableFromList, args, _ =>
    exact fwd_ok fun _ _ _ => fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind_same fun _ =>
      fwd_bind_same fun _ => fwd_bind_same fun _ => fwd_ok trivial
  | .tableGet, args, _ =>
    refine fwd_ok fun ⟨_, x, ()⟩ ⟨_, x', ()⟩ ⟨_, hx, _⟩ => ?_
    refine fwd_bind (fwd_sortedE hx) fun _ _ _ => fwd_bind (fwd_lookupCode _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    repeat (first | exact fwd_ok trivial | refine fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => ?_)
  | .tableLookup, args, _ =>
    refine fwd_ok fun ⟨_, x, rej, next, ()⟩ ⟨_, x', rej', next', ()⟩ ⟨_, hx, hr, hn, _⟩ => ?_
    refine fwd_bind (fwd_sortedE hx) fun _ _ _ => fwd_bind (fwd_lookupCode _ _) fun ⟨_, _⟩ ⟨_, _⟩ hf => ?_
    refine fwd_bind (fwd_ofSorted hf) fun _ _ hfc => fwd_bind (hn _ _ ⟨hfc, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    refine fwd_bind (fwd_sortedE hr) fun _ _ _ => ?_
    repeat (first | exact fwd_ok trivial | refine fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => ?_)
  | .fresh, _, _ | .outsideId, _, _ =>
    exact fwd_ok fun _ _ _ => fwd_bind_same fun _ => fwd_ok trivial
  | .externalCommand, args, _ | .command, args, _ =>
    refine fwd_ok fun nm nm' hn => ?_
    obtain ⟨n, _⟩ := nm
    obtain ⟨n', _⟩ := nm'
    cases n with
    | str s => cases eq_str_of_like hn.1; exact fwd_ok rfl
    | _ => trivial
  | .query, args, _ =>
    refine fwd_ok fun nm nm' hn => ?_
    obtain ⟨n, _⟩ := nm
    obtain ⟨n', _⟩ := nm'
    cases n with
    | str s => cases eq_str_of_like hn.1; exact fwd_ok rfl
    | _ => trivial
  | .externalQuery, args, _ =>
    refine fwd_ok fun ⟨n, ens, ()⟩ ⟨n', ens', ()⟩ ⟨hn, he, _⟩ => ?_
    cases n with
    | str s => cases eq_str_of_like hn; exact fwd_ok ⟨rfl, he⟩
    | _ => trivial
  | .requestCommand, args, _ =>
    refine fwd_ok fun ⟨name, input, oa, ()⟩ ⟨name', input', oa', ()⟩ ⟨hn, hi, ho, _⟩ => ?_
    change name = name' at hn
    obtain ⟨k, _⟩ := oa
    obtain ⟨k', _⟩ := oa'
    change k = k' at ho
    subst hn ho
    refine fwd_bind (fwd_sortedE hi) fun _ _ _ => ?_
    exact fwd_bind (fwd_effectT _ _ _ _ _ _ _) fun _ _ _ => fwd_ok trivial
  | .requestQuery, args, _ =>
    refine fwd_ok fun ⟨⟨name, ens⟩, input, oa, ()⟩ ⟨⟨name', ens'⟩, input', oa', ()⟩ ⟨⟨hn, he⟩, hi, ho, _⟩ => ?_
    change name = name' at hn
    obtain ⟨k, _⟩ := oa
    obtain ⟨k', _⟩ := oa'
    obtain ⟨ke, _⟩ := ens
    obtain ⟨ke', _⟩ := ens'
    change k = k' at ho
    change ke = ke' at he
    subst hn ho he
    refine fwd_bind (fwd_sortedE hi) fun _ _ _ => ?_
    exact fwd_bind (fwd_effectT _ _ _ _ _ _ _) fun _ _ _ => fwd_ok trivial
  | .sendCommand, args, _ | .sendQuery, args, _ =>
    refine fwd_ok fun ⟨name, input, oa, ()⟩ ⟨name', input', oa', ()⟩ ⟨hn, hi, ho, _⟩ => ?_
    change name = name' at hn
    obtain ⟨k, _⟩ := oa
    obtain ⟨k', _⟩ := oa'
    change k = k' at ho
    subst hn ho
    refine fwd_bind (fwd_sortedE hi) fun _ _ _ => ?_
    exact fwd_bind (fwd_ownT _ _ _ _ _) fun _ _ _ => fwd_ok trivial
  | .outside, _, _ | .own, _, _ | .outsideAndOwn, _, _ => exact fwd_ok fun _ _ _ => fwd_ok rfl
  | .rule, _, _ => exact fwd_ok fun _ _ _ => fwd_ok trivial
  | .spec, _, _ | .service, _, _ | .anyService, _, _ | .machine, _, _ | .anyMachine, _, _ | .timers, _, _ | .noTimers, _, _ | .lateByAtMost, _, _
  | .noBound, _, _ | .reaction, _, _
  | .external, _, _ | .source, _, _ | .declareCommand, _, _ | .declareQuery, _, _ | .declareSource, _, _ | .declareExternalCommand, _, _
  | .declareExternalQuery, _, _ | .subscribe, _, _ | .model, _, _ | .scope, _, _ | .bounds, _, _ | .values, _, _ | .explore, _, _ | .search, _, _
  | .commandInput, _, _ | .queryInput, _, _ | .sourceInput, _, _ | .externalCommandInput, _, _ | .externalQueryInput, _, _ | .budgets, _, _ | .atMost, _, _ | .noLimit, _, _ | .bound, _, _ | .tableField, _, _ | .bagField, _, _ | .listField, _, _ | .machineInstances, _, _ | .response, _, _
  | .scenario, _, _ | .stepCommand, _, _ | .stepQuery, _, _ | .stepWait, _, _ | .stepTimer, _, _ | .stepAnswerCommand, _, _
  | .stepAnswerQuery, _, _ | .stepEvent, _, _ | .fromMachine, _, _ | .fromReaction, _, _
  | .stepCommandThen, _, _ => trivial

end

section
variable {L : Layout} {G : List Ty} (gs : GlobalEncodings L G)

/-- Every global's code is alike to itself: a function global gives values alike on arguments alike. -/
def GlobsLike : Prop := ∀ {t : Ty} (v : Var G t), Fwd (EncLike t) (v.enc gs) (v.enc gs)

variable {gs}

theorem like_placed {pl : SpecPlace} : {t : Ty} → {a b : Code L t} → Like t a b → Like t (Code.placed pl t a) (Code.placed pl t b)
  | .fn _ _, _, _, h => fun xs ys hl => fwd_placed (h xs ys hl)
  | .dsl _ _, _, _, h | .list _, _, _, h | .int, _, _, h | .str, _, _, h | .tuple _, _, _, h | .adt .., _, _, h
  | .param _, _, _, h | .bag _, _, _, h | .table .., _, _, h | .point _, _, _, h | .id, _, _, h | .span, _, _, h | .bool, _, _, h => h

theorem like_ite? {r : Ty} {m m' : Term .bool} {a a' b b' c : Code L r} (h : Code.ite? r m a b = some c)
    (ha : Like r a a') (hb : Like r b b') : ∃ c', Code.ite? r m' a' b' = some c' ∧ Like r c c' := by
  simp only [Code.ite?] at h ⊢
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x', hx', -⟩ := like_sorted? hx ha
  obtain ⟨y', hy', -⟩ := like_sorted? hy hb
  obtain ⟨c', hc', hl⟩ := like_ofSorted? (y := .ite m' x' y') h (termLike_of_none rfl)
  exact ⟨c', by simp [hx', hy', hc'], hl⟩

theorem fwd_ite {r : Ty} {e : EncodeGap} {m m' : Term .bool} {a a' b b' : Code L r} (ha : Like r a a')
    (hb : Like r b b') : Fwd (Like r) (need e (Code.ite? r m a b)) (need e (Code.ite? r m' a' b')) :=
  fwd_need fun _ hc => like_ite? hc ha hb

def OptLike {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

mutual
theorem encode_like (hg : GlobsLike gs) : {Γ : List Ty} → {t : Ty} → (e : Expr G Γ t) → {σ σ' : Codes L Γ} →
    Likes Γ σ σ' → Fwd (EncLike t) (encode L gs e σ) (encode L gs e σ')
  | _, _, .int _, _, _, _ => fwd_ok trivial
  | _, _, .str _, _, _, _ => fwd_ok (termLike_refl _)
  | _, _, .bool _, _, _, _ => fwd_ok trivial
  | _, _, .var v, _, _, h => fwd_ok (like_var v h)
  | _, _, .global v, _, _, _ => hg v
  | _, _, .ctor v es _, _, _, h => by
    simp only [encode]
    refine fwd_placed ?_
    exact fwd_bind (encodes_like hg es h) fun ⟨_, _⟩ ⟨_, _⟩ hs => fwd_bind (fwd_codesSorted hs) fun _ _ _ =>
      fwd_bind (fwd_adtCtor _ _ _ _ _ _) fun _ _ _ => fwd_ok trivial
  | _, _, .field _ k _ e _, _, _, h => by
    simp only [encode]
    refine fwd_placed ?_
    refine fwd_bind (encode_like hg e h) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    split
    · exact fwd_bind (fwd_ofSorted (termLike_fieldT _ _ _ _ _ _)) fun _ _ hl => fwd_ok hl
    · trivial
  | _, _, .index e k _, _, _, h => by
    simp only [encode]
    refine fwd_placed ?_
    exact fwd_bind (encode_like hg e h) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_bind_same fun _ =>
      fwd_bind (fwd_ofSorted (termLike_of_none rfl)) fun _ _ hl => fwd_ok hl
  | _, _, .update e p _, _, _, h => by
    simp only [encode]
    refine fwd_placed ?_
    refine fwd_bind (encode_like hg e h) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    split
    · exact fwd_bind (encodePatch_like hg p h _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
    · trivial
  | _, _, .call f args, _, _, h => by
    simp only [encode]
    exact fwd_bind (encode_like hg f h) fun ⟨_, _⟩ ⟨_, _⟩ hf => fwd_bind (encodes_like hg args h) fun ⟨_, _⟩ ⟨_, _⟩ ha =>
      fwd_bind (hf _ _ (likes_share _ ha)) fun ⟨_, _⟩ ⟨_, _⟩ hr => fwd_ok hr
  | _, _, .lam body, _, _, h => by
    simp only [encode]
    exact fwd_ok fun _ _ hxs => encode_like hg body (likes_append hxs h)
  | _, _, .let_ e body, _, _, h => by
    simp only [encode]
    exact fwd_bind (encode_like hg e h) fun ⟨_, _⟩ ⟨_, _⟩ hx =>
      fwd_bind (encode_like hg body ⟨like_share _ hx, h⟩) fun ⟨_, _⟩ ⟨_, _⟩ hr => fwd_ok hr
  | _, _, .case e cs _ _, _, _, h => by
    simp only [encode]
    refine fwd_placed ?_
    exact fwd_bind (encode_like hg e h) fun ⟨_, _⟩ ⟨_, _⟩ hx =>
      fwd_bind (encodeCase_like hg cs rfl h (like_share _ hx)) fun ⟨_, _⟩ ⟨_, _⟩ hr => fwd_ok hr
  | _, _, .list items _, _, _, h => by
    simp only [encode]
    refine fwd_placed ?_
    exact fwd_bind (encodeItems_like hg items h) fun ⟨_, _⟩ ⟨_, _⟩ hs =>
      fwd_bind (fwd_mapM (fun _ _ hl => fwd_sortedE hl) hs) fun _ _ ht =>
        fwd_bind (fwd_listOf _ (forall2_length ht)) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  | _, _, .tuple es _, _, _, h => by
    simp only [encode]
    refine fwd_placed ?_
    exact fwd_bind (encodes_like hg es h) fun ⟨_, _⟩ ⟨_, _⟩ hs => fwd_bind (fwd_codesSorted hs) fun _ _ _ =>
      fwd_bind_same fun _ => fwd_ok trivial
  | _, _, .bin op l r _, _, _, h => by
    simp only [encode]
    refine fwd_placed ?_
    exact fwd_bind (encode_like hg l h) fun ⟨_, _⟩ ⟨_, _⟩ hx => fwd_bind (encode_like hg r h) fun ⟨_, _⟩ ⟨_, _⟩ hy =>
      fwd_bind (fwd_encodeBin op hx hy) fun _ _ hr => fwd_ok hr
  | _, _, .not e, _, _, h => by
    simp only [encode]
    exact fwd_bind (encode_like hg e h) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  | _, _, .neg e, _, _, h => by
    simp only [encode]
    exact fwd_bind (encode_like hg e h) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  | _, _, .prim p args hp _, _, _, _ => by
    simp only [encode]
    refine fwd_placed ?_
    exact fwd_bind (primCode_like p args hp) fun _ _ hc => fwd_ok (like_placed hc)
  | _, _, .close site env _ _ _ _, _, _, h => by
    simp only [encode]
    refine fwd_placed ?_
    exact fwd_bind (encodes_like hg env h) fun ⟨_, _⟩ ⟨_, _⟩ hs => fwd_bind (fwd_codesSorted hs) fun _ _ _ =>
      fwd_ok rfl
  | _, _, .closeEffect .., _, _, _ => trivial
theorem encodes_like (hg : GlobsLike gs) : {Γ : List Ty} → {ts : List Ty} → (es : Exprs G Γ ts) → {σ σ' : Codes L Γ} →
    Likes Γ σ σ' → Fwd (fun a b => Likes ts a.1 b.1) (encodes L gs es σ) (encodes L gs es σ')
  | _, _, .nil, _, _, _ => fwd_ok trivial
  | _, _, .cons e es, _, _, h => by
    simp only [encodes]
    exact fwd_bind (encode_like hg e h) fun ⟨_, _⟩ ⟨_, _⟩ h1 =>
      fwd_bind (encodes_like hg es h) fun ⟨_, _⟩ ⟨_, _⟩ h2 => fwd_ok ⟨h1, h2⟩
theorem encodeItems_like (hg : GlobsLike gs) : {Γ : List Ty} → {t : Ty} → (es : Items G Γ t) → {σ σ' : Codes L Γ} →
    Likes Γ σ σ' → Fwd (fun a b => Forall2 (Like t) a.1 b.1) (encodeItems L gs es σ) (encodeItems L gs es σ')
  | _, _, .nil, _, _, _ => fwd_ok trivial
  | _, _, .cons e es, _, _, h => by
    simp only [encodeItems]
    exact fwd_bind (encode_like hg e h) fun ⟨_, _⟩ ⟨_, _⟩ h1 =>
      fwd_bind (encodeItems_like hg es h) fun ⟨_, _⟩ ⟨_, _⟩ h2 => fwd_ok ⟨h1, h2⟩
theorem encodePatch_like (hg : GlobsLike gs) : {Γ : List Ty} → {ts : List Ty} → (p : Patch G Γ ts) →
    {σ σ' : Codes L Γ} → Likes Γ σ σ' → (d : Nat) → (x x' : Term (.dt d)) → (j : Nat) →
    Fwd (fun _ _ => True) (encodePatch L gs p σ d x j) (encodePatch L gs p σ' d x' j)
  | _, _, .nil, _, _, _, _, _, _, _ => fwd_ok trivial
  | _, _, .keep rest, _, _, h, d, x, x', j => by
    simp only [encodePatch]
    exact fwd_bind (encodePatch_like hg rest h d x x' _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  | _, _, .set e rest, _, _, h, d, x, x', j => by
    simp only [encodePatch]
    exact fwd_bind (encode_like hg e h) fun ⟨_, _⟩ ⟨_, _⟩ hv => fwd_bind (fwd_sortedE hv) fun _ _ _ =>
      fwd_bind (encodePatch_like hg rest h d x x' _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
theorem encodeClauses_like (hg : GlobsLike gs) : {Γ : List Ty} → {t r : Ty} → {sh : List Shape} → {ne : Bool} →
    (cs : Clauses G Γ t r sh ne) → {σ σ' : Codes L Γ} → Likes Γ σ σ' → {s s' : Code L t} → Like t s s' →
    Fwd (OptLike fun p q => Like r p.1 q.1) (encodeClauses L gs cs σ s) (encodeClauses L gs cs σ' s')
  | _, _, _, _, _, .nil, _, _, _, _, _, _ => fwd_ok trivial
  | _, _, _, _, _, .cons p body rest, _, _, h, _, _, hs => by
    simp only [encodeClauses]
    refine fwd_bind (encodePat_like p hs) fun ⟨_, _⟩ ⟨_, _⟩ hδ => ?_
    refine fwd_bind (encode_like hg body (likes_append hδ h)) fun ⟨_, _⟩ ⟨_, _⟩ hb => ?_
    refine fwd_bind (encodeClauses_like hg rest h hs) fun o o' ho => ?_
    cases o <;> cases o' <;> simp only [OptLike] at ho
    · exact fwd_ok hb
    · exact fwd_bind (fwd_ite hb ho) fun _ _ hc => fwd_ok hc
  | _, _, _, _, _, .guarded p g body rest, _, _, h, _, _, hs => by
    simp only [encodeClauses]
    refine fwd_bind (encodePat_like p hs) fun ⟨_, _⟩ ⟨_, _⟩ hδ => ?_
    refine fwd_bind (encode_like hg g (likes_append hδ h)) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    refine fwd_bind (encode_like hg body (likes_append hδ h)) fun ⟨_, _⟩ ⟨_, _⟩ hb => ?_
    refine fwd_bind (encodeClauses_like hg rest h hs) fun o o' ho => ?_
    cases o <;> cases o' <;> simp only [OptLike] at ho
    · exact fwd_ok hb
    · exact fwd_bind (fwd_ite hb ho) fun _ _ hc => fwd_ok hc
theorem encodeCase_like (hg : GlobsLike gs) : {Γ : List Ty} → {t r : Ty} → {sh : List Shape} → {ne : Bool} →
    (cs : Clauses G Γ t r sh ne) → (hne : ne = true) → {σ σ' : Codes L Γ} → Likes Γ σ σ' → {s s' : Code L t} →
    Like t s s' → Fwd (EncLike r) (encodeCase L gs cs hne σ s) (encodeCase L gs cs hne σ' s')
  | _, _, _, _, _, .nil, hne, _, _, _, _, _, _ => nomatch hne
  | _, _, _, _, _, .cons p body rest, _, _, _, h, _, _, hs => by
    simp only [encodeCase]
    refine fwd_bind (encodePat_like p hs) fun ⟨_, _⟩ ⟨_, _⟩ hδ => ?_
    refine fwd_bind (encode_like hg body (likes_append hδ h)) fun ⟨_, _⟩ ⟨_, _⟩ hb => ?_
    refine fwd_bind (encodeClauses_like hg rest h hs) fun o o' ho => ?_
    cases o <;> cases o' <;> simp only [OptLike] at ho
    · exact fwd_ok hb
    · exact fwd_bind (fwd_ite hb ho) fun _ _ hc => fwd_ok hc
  | _, _, _, _, _, .guarded p g body rest, _, _, _, h, _, _, hs => by
    simp only [encodeCase]
    refine fwd_bind (encodePat_like p hs) fun ⟨_, _⟩ ⟨_, _⟩ hδ => ?_
    refine fwd_bind (encode_like hg g (likes_append hδ h)) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    refine fwd_bind (encode_like hg body (likes_append hδ h)) fun ⟨_, _⟩ ⟨_, _⟩ hb => ?_
    refine fwd_bind (encodeClauses_like hg rest h hs) fun o o' ho => ?_
    cases o <;> cases o' <;> simp only [OptLike] at ho
    · exact fwd_ok hb
    · exact fwd_bind (fwd_ite hb ho) fun _ _ hc => fwd_ok hc
end

end

section
variable {L : Layout}

theorem globsLike_encode : {G : List Ty} → (defs : Defs G) → GlobsLike (defs.encode L)
  | _ :: _, .snoc defs u body, _, .here => by
    show Fwd _ (if u.outsideSteps = true then .error (.unencodable (.unsortable u)) else encode L (defs.encode L) body ())
      (if u.outsideSteps = true then .error (.unencodable (.unsortable u)) else encode L (defs.encode L) body ())
    split
    · trivial
    · exact encode_like (globsLike_encode defs) body (show Likes [] () () from trivial)
  | _ :: _, .snoc defs _ _, _, .there v => globsLike_encode defs v

theorem Source.code_like {Γ : List Ty} {t : Ty} (s : Source Γ t) {σ σ' : Codes L Γ} (h : Likes Γ σ σ') :
    Fwd (EncLike t) (s.code L σ) (s.code L σ') :=
  encode_like (globsLike_encode s.defs) s.body h

theorem likes_envCodes : (Γ : List Ty) → (hd : Ty.isDatas Γ = true) → (hf : Ty.holdsFns Γ = false) → (ρ : Ty.dens Γ) →
    Fwd (fun a b => a = b ∧ Likes Γ a b) (envCodes L Γ hd hf ρ) (envCodes L Γ hd hf ρ)
  | [], _, _, () => fwd_ok ⟨rfl, trivial⟩
  | _ :: Γ, _, _, (_, xs) => by
    simp only [envCodes]
    exact fwd_bind_same fun _ => fwd_bind (likes_envCodes Γ _ _ xs) fun _ _ ⟨e, hl⟩ =>
      fwd_ok ⟨by rw [e], like_refl_of_termCoded (Ty.termCoded_of_data (isDatas_cons ‹_›).1 (holdsFns_cons ‹_›).1) _,
        e ▸ hl⟩

/-- A closure's code is alike to itself. -/
theorem Closure.code_like {t : Ty} (f : Closure t) : Fwd (EncLike t) (f.code L) (f.code L) := by
  unfold Closure.code
  exact fwd_bind (likes_envCodes _ _ _ _) fun _ _ ⟨e, hl⟩ => e ▸ Source.code_like f.source (e ▸ hl)

end

end Tazuna.Smt
