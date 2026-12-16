import Tazuna.Smt.Kept

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- `y` has a value wherever `x` has one, the two related by `R`, and the gap of `x` wherever `x` has one: the encoders'
gaps, and whether they have one, do not depend on the terms they are given (`encode_like`), only on the types and the
code. -/
def Fwd {ε α β : Type} (R : α → β → Prop) : Except ε α → Except ε β → Prop
  | .ok a, y => ∃ b, y = .ok b ∧ R a b
  | .error e, y => y = .error e

section
variable {ε α β γ δ : Type}

theorem fwd_placed {α β : Type} {R : α → β → Prop} {pl : SpecPlace} {x : Except EncodeGap α} {y : Except EncodeGap β}
    (h : Fwd R x y) : Fwd R (placed pl x) (placed pl y) := by
  cases x with
  | error _ => cases h; rfl
  | ok a => obtain ⟨b, rfl, hr⟩ := h; exact ⟨b, rfl, hr⟩

theorem fwd_ok {R : α → β → Prop} {a : α} {b : β} (h : R a b) : Fwd R (.ok a : Except ε α) (.ok b) := ⟨b, rfl, h⟩

theorem fwd_bind {R : α → β → Prop} {R' : γ → δ → Prop} {x : Except ε α} {y : Except ε β}
    {f : α → Except ε γ} {g : β → Except ε δ} (h : Fwd R x y) (hf : ∀ a b, R a b → Fwd R' (f a) (g b)) :
    Fwd R' (x >>= f) (y >>= g) := by
  cases x with
  | error _ => cases h; rfl
  | ok a => obtain ⟨b, rfl, hab⟩ := h; exact hf a b hab

theorem fwd_same (x : Except ε α) : Fwd Eq x x := by
  cases x with
  | error _ => rfl
  | ok a => exact ⟨a, rfl, rfl⟩

theorem fwd_bind_same {R' : γ → δ → Prop} {x : Except ε α} {f : α → Except ε γ} {g : α → Except ε δ}
    (hf : ∀ a, Fwd R' (f a) (g a)) : Fwd R' (x >>= f) (x >>= g) :=
  fwd_bind (fwd_same x) fun a _ h => h ▸ hf a

theorem fwd_mono {R R' : α → β → Prop} {x : Except ε α} {y : Except ε β} (h : Fwd R x y)
    (hR : ∀ a b, R a b → R' a b) : Fwd R' x y := by
  cases x with
  | error _ => exact h
  | ok a => obtain ⟨b, rfl, hab⟩ := h; exact ⟨b, rfl, hR a b hab⟩

theorem fwd_need {R : α → β → Prop} {r : EncodeGap} {o : Option α} {o' : Option β}
    (h : ∀ a, o = some a → ∃ b, o' = some b ∧ R a b) (h' : ∀ b, o' = some b → ∃ a, o = some a) :
    Fwd R (need r o) (need r o') := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some b => obtain ⟨_, ⟨⟩⟩ := h' b rfl
  | some a => obtain ⟨b, hb, hab⟩ := h a rfl; subst hb; exact ⟨b, rfl, hab⟩

theorem fwd_error {R : α → β → Prop} {x : Except ε α} {y : Except ε β} {e : ε} (h : Fwd R x y) (hx : x = .error e) :
    y = .error e := by
  subst hx; exact h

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

section
variable {L : Layout}

def DslCoding.Like {s : SmtSort} : (c : DslCoding) → c.Code s → c.Code s → Prop
  | .closure, x, y => x.key = y.key
  | .name, x, y => x = y
  | .nameEnsures, x, y => x.1 = y.1 ∧ x.2.key = y.2.key
  | .term, _, _ => True

mutual
/-- Two codes of a type that the encoders treat alike: a function's give values wherever the other's do, at codes
alike; a closure's keys and a name are the same. -/
def Like : (t : Ty) → Code L t → Code L t → Prop
  | .fn ps r, f, g => ∀ xs ys, Likes ps xs ys → Fwd (fun a b => Like r a.1 b.1) (f xs) (g ys)
  | .dsl k _, x, y => k.coding.Like x y
  | .list _, _, _ | .int, _, _ | .str, _, _ | .tuple _, _, _ | .adt .., _, _ | .param _, _, _ | .bag _, _, _
  | .table .., _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => True
def Likes : (ts : List Ty) → Codes L ts → Codes L ts → Prop
  | [], _, _ => True
  | t :: ts, (x, xs), (y, ys) => Like t x y ∧ Likes ts xs ys
end

abbrev EncLike (t : Ty) : Code L t × Term .bool → Code L t × Term .bool → Prop := fun a b => Like t a.1 b.1

theorem DslCoding.like_share {s : SmtSort} : (c : DslCoding) → {x y : c.Code s} → c.Like x y →
    c.Like (c.share x) (c.share y)
  | .closure, _, _, h | .name, _, _, h | .nameEnsures, _, _, h | .term, _, _, h => h

theorem like_share : (t : Ty) → {x y : Code L t} → Like t x y → Like t (Code.share t x) (Code.share t y)
  | .fn .., _, _, h => h
  | .dsl k _, _, _, h => DslCoding.like_share k.coding h
  | .list _, _, _, _ | .int, _, _, _ | .str, _, _, _ | .tuple _, _, _, _ | .adt .., _, _, _ | .param _, _, _, _
  | .bag _, _, _, _ | .table .., _, _, _ | .point _, _, _, _ | .id, _, _, _ | .span, _, _, _ | .bool, _, _, _ => trivial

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

theorem like_ofSorted? : {t : Ty} → {x : Term (L.sort t)} → {c : Code L t} → Code.ofSorted? t x = some c →
    (y : Term (L.sort t)) → ∃ c', Code.ofSorted? t y = some c' ∧ Like t c c'
  | .fn .., _, _, h, _ => by simp [Code.ofSorted?] at h
  | .dsl k _, _, _, h, _ => by
    cases k <;> first | exact ⟨_, rfl, trivial⟩ | simp [Code.ofSorted?, Dsl.coding, DslCoding.ofSorted?] at h
  | .list _, _, _, h, _ | .int, _, _, h, _ | .str, _, _, h, _ | .tuple _, _, _, h, _ | .adt .., _, _, h, _
  | .param _, _, _, h, _ | .bag _, _, _, h, _ | .table .., _, _, h, _ | .point _, _, _, h, _
  | .id, _, _, h, _ | .span, _, _, h, _ | .bool, _, _, h, _ => by cases h; exact ⟨_, rfl, trivial⟩

theorem Code.sorted?_of_some : {t : Ty} → {c : Code L t} → {x : Term (L.sort t)} → Code.sorted? t c = some x →
    (c' : Code L t) → ∃ y, Code.sorted? t c' = some y
  | .fn .., _, _, h, _ => by simp [Code.sorted?] at h
  | .dsl k _, _, _, h, _ => by
    cases k <;> first | exact ⟨_, rfl⟩ | simp [Code.sorted?, Dsl.coding, DslCoding.sorted?] at h
  | .list _, _, _, _, _ | .int, _, _, _, _ | .str, _, _, _, _ | .tuple _, _, _, _, _ | .adt .., _, _, _, _
  | .param _, _, _, _, _ | .bag _, _, _, _, _ | .table .., _, _, _, _ | .point _, _, _, _, _
  | .id, _, _, _, _ | .span, _, _, _, _ | .bool, _, _, _, _ => ⟨_, rfl⟩

theorem fwd_sortedE {t : Ty} {c c' : Code L t} : Fwd (fun _ _ => True) (Code.sortedE t c) (Code.sortedE t c') := by
  simp only [Code.sortedE]
  exact fwd_need (fun _ hx => (Code.sorted?_of_some hx c').imp fun _ h => ⟨h, trivial⟩)
    fun _ hx => Code.sorted?_of_some hx c

theorem fwd_ofSorted {t : Ty} {r : EncodeGap} {x y : Term (L.sort t)} :
    Fwd (Like t) (need r (Code.ofSorted? t x)) (need r (Code.ofSorted? t y)) :=
  fwd_need (fun _ hc => like_ofSorted? hc y) fun _ hc => (like_ofSorted? hc x).imp fun _ h => h.1

theorem like_of_termCoded : {t : Ty} → t.termCoded = true → (x y : Code L t) → Like t x y
  | .fn .., h, _, _ => by simp [Ty.termCoded] at h
  | .dsl k _, _, _, _ => by cases k <;> trivial
  | .list _, _, _, _ | .int, _, _, _ | .str, _, _, _ | .tuple _, _, _, _ | .adt .., _, _, _ | .param _, _, _, _
  | .bag _, _, _, _ | .table .., _, _, _ | .point _, _, _, _ | .id, _, _, _ | .span, _, _, _ | .bool, _, _, _ => trivial

theorem like_ofSorted {t : Ty} {x y : Term (L.sort t)} {h : t.termCoded = true} :
    Like t (Code.ofSorted t x h) (Code.ofSorted t y h) :=
  like_of_termCoded h _ _

theorem likes_ofItems? : {ts : List Ty} → {xs : SlotItems (ts.map L.sort)} → {cs : Codes L ts} →
    Codes.ofItems? ts xs = some cs → (ys : SlotItems (ts.map L.sort)) →
    ∃ cs', Codes.ofItems? ts ys = some cs' ∧ Likes ts cs cs'
  | [], _, _, h, _ => by cases h; exact ⟨(), rfl, trivial⟩
  | _ :: _, (x, xs), _, h, (y, ys) => by
    simp only [Codes.ofItems?] at h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨cs, hcs, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨c', hc', hl'⟩ := like_ofSorted? hc y
    obtain ⟨cs', hcs', hls'⟩ := likes_ofItems? hcs ys
    exact ⟨(c', cs'), by simp [Codes.ofItems?, hc', hcs'], hl', hls'⟩

theorem fwd_ofItems {ts : List Ty} {r : EncodeGap} {xs ys : SlotItems (ts.map L.sort)} :
    Fwd (Likes ts) (need r (Codes.ofItems? ts xs)) (need r (Codes.ofItems? ts ys)) :=
  fwd_need (fun _ hc => likes_ofItems? hc ys) fun _ hc => (likes_ofItems? hc xs).imp fun _ h => h.1

theorem codes_sorted?_isSome : {ts : List Ty} → {xs : Codes L ts} → {zs : List (Σ s, Term s)} →
    Codes.sorted? ts xs = some zs → (ys : Codes L ts) → ∃ zs', Codes.sorted? ts ys = some zs'
  | [], _, _, _, _ => ⟨[], rfl⟩
  | _ :: _, (x, xs), _, h, (y, ys) => by
    simp only [Codes.sorted?] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨as, has, -⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb⟩ := Code.sorted?_of_some ha y
    obtain ⟨bs, hbs⟩ := codes_sorted?_isSome has ys
    exact ⟨⟨L.sort _, b⟩ :: bs, by simp [Codes.sorted?, hb, hbs]⟩

theorem fwd_codesSorted {ts : List Ty} {r : EncodeGap} {xs ys : Codes L ts} :
    Fwd (fun _ _ => True) (need r (Codes.sorted? ts xs)) (need r (Codes.sorted? ts ys)) :=
  fwd_need (fun _ hz => (codes_sorted?_isSome hz ys).imp fun _ h => ⟨h, trivial⟩) fun _ hz => codes_sorted?_isSome hz xs

end

section
variable {L : Layout}

theorem fwd_adtCtor (i : Nat) (args : List Ty) (k : Nat) (fs fs' : List (Σ s, Term s)) :
    Fwd (fun _ _ => True) (adtCtor L T i args k fs) (adtCtor L T i args k fs') := by
  unfold adtCtor
  split
  · exact fwd_ok trivial
  · rfl

theorem fwd_ctorOf (t : Ty) (k : Nat) (fs fs' : List (Σ s, Term s)) :
    Fwd (fun _ _ => True) (ctorOf L T t k fs) (ctorOf L T t k fs') := by
  cases t <;> first | exact fwd_adtCtor _ _ _ _ _ | rfl

mutual
theorem encodePat_like : {t : Ty} → {Δ : List Ty} → (p : Pat T t Δ) → {s s' : Code L t} → Like t s s' →
    Fwd (fun a b => Likes Δ a.2 b.2) (encodePat L p s) (encodePat L p s')
  | _, _, .wild, _, _, _ => fwd_ok trivial
  | _, _, .bind, _, _, h => fwd_ok ⟨h, trivial⟩
  | _, _, .int _, _, _, _ => fwd_ok trivial
  | _, _, .str _, _, _, _ => fwd_ok trivial
  | _, _, .bool _, _, _, _ => fwd_ok trivial
  | _, _, .tuple ps, s, s', _ => by
    simp only [encodePat]
    exact fwd_bind_same fun F => fwd_bind fwd_ofItems fun _ _ h =>
      encodePats_like ps h
  | _, _, .ctor v ps, s, s', _ => by
    simp only [encodePat]
    exact fwd_bind_same fun F => fwd_bind fwd_ofItems fun _ _ h =>
      fwd_bind (encodePats_like ps h) fun ⟨_, _⟩ ⟨_, _⟩ h => fwd_ok h
  | _, _, .as p, s, s', h => by
    simp only [encodePat]
    exact fwd_bind (encodePat_like p h) fun ⟨_, _⟩ ⟨_, _⟩ h' => fwd_ok (likes_append h' ⟨h, trivial⟩)
theorem encodePats_like : {ts : List Ty} → {Δ : List Ty} → (ps : Pats T ts Δ) → {ss ss' : Codes L ts} → Likes ts ss ss' →
    Fwd (fun a b => Likes Δ a.2 b.2) (encodePats L ps ss) (encodePats L ps ss')
  | _, _, .nil, (), (), _ => fwd_ok trivial
  | _, _, .cons p ps, (_, _), (_, _), ⟨h, hs⟩ => by
    simp only [encodePats]
    exact fwd_bind (encodePat_like p h) fun ⟨_, _⟩ ⟨_, _⟩ h1 =>
      fwd_bind (encodePats_like ps hs) fun ⟨_, _⟩ ⟨_, _⟩ h2 => fwd_ok (likes_append h1 h2)
end

theorem fwd_eqCode {t : Ty} {x x' y y' : Code L t} : Fwd (fun _ _ => True) (eqCode L T t x y) (eqCode L T t x' y') := by
  unfold eqCode
  exact fwd_bind_same fun _ => fwd_bind fwd_sortedE fun _ _ _ => fwd_bind fwd_sortedE fun _ _ _ => fwd_ok trivial

theorem fwd_encodeBin {a b c : Ty} (op : BinOp T a b c) {x x' : Code L a} {y y' : Code L b} :
    Fwd (Like c) (encodeBin L op x y) (encodeBin L op x' y') := by
  cases op <;> simp only [encodeBin] <;>
    first | exact fwd_ok trivial | exact fwd_bind fwd_eqCode fun _ _ _ => fwd_ok trivial

theorem fwd_collOf (c : Ty) (item : List Ty) (S S' : List (Slot (item.map L.sort))) (hs : L.sort c = .dt (L.dtOf c)) :
    Fwd (fun _ _ => True) (collOf L T c item S hs) (collOf L T c item S' hs) := by
  unfold collOf
  exact fwd_bind_same fun _ => fwd_bind_same fun _ => fwd_ok trivial

theorem fwd_listOf (t : Ty) {ts ts' : List (Term (L.sort t))} (h : ts.length = ts'.length) :
    Fwd (fun _ _ => True) (listOf L T t ts) (listOf L T t ts') := by
  unfold listOf
  refine fwd_bind_same fun _ => fwd_bind_same fun _ => ?_
  rw [h]
  split <;> exact fwd_ok trivial

theorem fwd_slotApply {ps : List Ty} {r : Ty} {f g : Code L (.fn ps r)} (hf : Like (.fn ps r) f g)
    {xs ys : SlotItems (ps.map L.sort)} : Fwd (EncLike r) (slotApply f xs) (slotApply g ys) := by
  unfold slotApply
  exact fwd_bind fwd_ofItems fun _ _ hl => hf _ _ hl

theorem fwd_slotTerms {ps : List Ty} {r : Ty} {ss : List SmtSort} {f g : Code L (.fn ps r)} (hf : Like (.fn ps r) f g)
    {S S' : List (Slot ss)} (h : S.length = S'.length) (hss : ps.map L.sort = ss) :
    Fwd (fun _ _ => True) (slotTerms f S hss) (slotTerms g S' hss) := by
  unfold slotTerms
  refine fwd_mono (fwd_mapM (R := fun _ _ => True) (R' := fun _ _ => True) (fun _ _ _ => ?_) (forall2_true h))
    fun _ _ _ => trivial
  exact fwd_bind (fwd_slotApply hf) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_bind fwd_sortedE fun _ _ _ => fwd_ok trivial

theorem slotsOf_length (d dt n : Nat) (ss : List SmtSort) (x y : Term (.dt d)) :
    (slotsOf d dt n ss x).length = (slotsOf d dt n ss y).length := by
  simp [slotsOf]

theorem fwd_lookupCode (k v : Ty) {t t' : Term (L.sort (.table k v))} {key key' : Term (L.sort k)} :
    Fwd (fun _ _ => True) (lookupCode L T k v t key) (lookupCode L T k v t' key') := by
  unfold lookupCode
  exact fwd_bind_same fun ⟨_, n, dt⟩ => fwd_bind_same fun _ => fwd_bind_same fun _ => fwd_ok trivial

theorem fwd_externalT (key : ExternalKey) (payload payload' : Term (L.sort key.payload)) (ens ens' response response' : List (Σ s, Term s)) :
    Fwd (fun _ _ => True) (externalT L T key payload ens response) (externalT L T key payload' ens' response') := by
  unfold externalT
  exact fwd_bind_same fun _ => fwd_bind_same fun _ => fwd_bind_same fun _ => fwd_bind_same fun _ => fwd_ok trivial

theorem fwd_ownT (key : OwnKey) (payload payload' : Term (L.sort key.payload)) (response response' : List (Σ s, Term s)) :
    Fwd (fun _ _ => True) (ownT L T key payload response) (ownT L T key payload' response') := by
  unfold ownT
  exact fwd_bind_same fun _ => fwd_bind_same fun _ => fwd_bind_same fun _ => fwd_ok trivial

theorem fwd_pickCode (lt : Term .int → Term .int → Term .bool) (a : Ty) {b b' : Term (L.sort (.bag a))}
    {f g : Code L (.fn [a] .int)} (hf : Like (.fn [a] .int) f g) :
    Fwd (fun _ _ => True) (pickCode L T lt a b f) (pickCode L T lt a b' g) := by
  unfold pickCode
  refine fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind (fwd_slotTerms hf (slotsOf_length _ _ _ _ _ _) rfl) fun _ _ _ => ?_
  refine fwd_bind_same fun _ => ?_
  repeat (first | exact fwd_ok trivial | refine fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => ?_)

theorem primCode_like (p : Prim) (lit : p.Lit) (args : List Ty) (h : p.ok T args = true) :
    Fwd (Like (p.ty.inst args)) (primCode L p lit args h) (primCode L p lit args h) := by
  match p, lit, args, h with
  | .length, _, _, _ | .dateFromEpochDay, _, _, _ | .dateAddDays, _, _, _ | .dateDaysBetween, _, _, _
  | .durationMilliseconds, _, _, _ | .durationSeconds, _, _, _ | .durationMinutes, _, _, _ | .durationHours, _, _, _
  | .durationAdd, _, _, _ | .instantAdd, _, _, _ | .instantDiff, _, _, _ | .instantIsBefore, _, _, _ | .instantIsAfter, _, _, _ =>
    exact fwd_ok fun _ _ _ => fwd_ok trivial
  | .require, _, args, _ =>
    refine fwd_ok fun ⟨_, rej, next, ()⟩ ⟨_, rej', next', ()⟩ ⟨_, hr, hn, _⟩ => ?_
    exact fwd_bind (hn () () trivial) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_bind fwd_sortedE fun _ _ _ =>
      fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => fwd_ok trivial
  | .bagSize, _, args, _ =>
    exact fwd_ok fun _ _ _ => fwd_bind_same fun ⟨_, _, _⟩ => fwd_ok trivial
  | .bagFilter, _, args, _ | .bagCount, _, args, _ | .bagSum, _, args, _ | .bagAny, _, args, _ | .bagAll, _, args, _
  | .tableFilter, _, args, _ | .tableCount, _, args, _ | .tableAny, _, args, _ | .tableAll, _, args, _ =>
    refine fwd_ok fun ⟨_, f, ()⟩ ⟨_, g, ()⟩ ⟨_, hf, _⟩ => ?_
    exact fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind (fwd_slotTerms hf (slotsOf_length _ _ _ _ _ _) rfl) fun _ _ _ =>
      fwd_ok trivial
  | .bagMap, _, args, _ | .tableMap, _, args, _ =>
    refine fwd_ok fun ⟨_, f, ()⟩ ⟨_, g, ()⟩ ⟨_, hf, _⟩ => ?_
    exact fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind (fwd_slotTerms hf (slotsOf_length _ _ _ _ _ _) rfl) fun _ _ _ =>
      fwd_bind (fwd_collOf _ _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  | .bagInsert, _, args, _ =>
    refine fwd_ok fun ⟨_, x, ()⟩ ⟨_, x', ()⟩ ⟨_, hx, _⟩ => ?_
    exact fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind fwd_sortedE fun _ _ _ => fwd_ok trivial
  | .bagContains, _, args, _ =>
    refine fwd_ok fun ⟨_, x, ()⟩ ⟨_, x', ()⟩ ⟨_, hx, _⟩ => ?_
    exact fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind_same fun _ => fwd_bind fwd_sortedE fun _ _ _ => fwd_ok trivial
  | .bagMinBy, _, args, _ | .bagMaxBy, _, args, _ =>
    refine fwd_ok fun ⟨_, f, ()⟩ ⟨_, g, ()⟩ ⟨_, hf, _⟩ => ?_
    exact fwd_mono (fwd_pickCode _ _ hf) fun _ _ _ => trivial
  | .tableNew, _, args, _ =>
    exact fwd_ok fun _ _ _ => fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind_same fun _ => fwd_ok trivial
  | .tableSize, _, args, _ =>
    exact fwd_ok fun _ _ _ => fwd_bind_same fun ⟨_, _, _⟩ => fwd_ok trivial
  | .tableKeys, _, args, _ | .tableValues, _, args, _ =>
    exact fwd_ok fun _ _ _ => fwd_bind_same fun ⟨_, _, _⟩ => fwd_mono (fwd_collOf _ _ _ _ _) fun _ _ _ => trivial
  | .tableRemove, _, args, _ =>
    refine fwd_ok fun ⟨_, x, ()⟩ ⟨_, x', ()⟩ ⟨_, hx, _⟩ => ?_
    exact fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind_same fun _ => fwd_bind fwd_sortedE fun _ _ _ => fwd_ok trivial
  | .tableInsert, _, args, _ =>
    refine fwd_ok fun ⟨_, x, y, ()⟩ ⟨_, x', y', ()⟩ ⟨_, hx, hy, _⟩ => ?_
    exact fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind_same fun _ => fwd_bind fwd_sortedE fun _ _ _ =>
      fwd_bind fwd_sortedE fun _ _ _ => fwd_ok trivial
  | .bagFromList, _, args, _ =>
    exact fwd_ok fun _ _ _ => fwd_bind_same fun ⟨_, _, _⟩ => fwd_mono (fwd_collOf _ _ _ _ _) fun _ _ _ => trivial
  | .tableFromList, _, args, _ =>
    exact fwd_ok fun _ _ _ => fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind_same fun ⟨_, _, _⟩ => fwd_bind_same fun _ =>
      fwd_bind_same fun _ => fwd_bind_same fun _ => fwd_ok trivial
  | .tableGet, _, args, _ =>
    refine fwd_ok fun ⟨_, x, ()⟩ ⟨_, x', ()⟩ ⟨_, hx, _⟩ => ?_
    refine fwd_bind fwd_sortedE fun _ _ _ => fwd_bind (fwd_lookupCode _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    repeat (first | exact fwd_ok trivial | refine fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => ?_)
  | .tableLookup, _, args, _ =>
    refine fwd_ok fun ⟨_, x, rej, next, ()⟩ ⟨_, x', rej', next', ()⟩ ⟨_, hx, hr, hn, _⟩ => ?_
    refine fwd_bind fwd_sortedE fun _ _ _ => fwd_bind (fwd_lookupCode _ _) fun ⟨_, _⟩ ⟨_, _⟩ hf => ?_
    refine fwd_bind fwd_ofSorted fun _ _ hfc => fwd_bind (hn _ _ ⟨hfc, trivial⟩) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    refine fwd_bind fwd_sortedE fun _ _ _ => ?_
    repeat (first | exact fwd_ok trivial | refine fwd_bind (fwd_ctorOf _ _ _ _) fun _ _ _ => ?_)
  | .fresh, _, _, _ | .outsideId, _, _, _ =>
    exact fwd_ok fun _ _ _ => fwd_bind_same fun _ => fwd_ok trivial
  | .externalCommand, _, _, _ | .command, _, _, _ | .query, _, _, _ | .ownCommand, _, _, _ | .ownQuery, _, _, _ =>
    exact fwd_ok fun _ _ _ => fwd_ok rfl
  | .externalQuery, _, _, _ => exact fwd_ok fun ⟨_, ()⟩ ⟨_, ()⟩ ⟨he, _⟩ => fwd_ok ⟨rfl, he⟩
  | .requestExternalCommand, _, args, _ =>
    refine fwd_ok fun ⟨name, payload, oa, ()⟩ ⟨name', payload', oa', ()⟩ ⟨hn, hi, ho, _⟩ => ?_
    change name = name' at hn
    obtain ⟨k, _⟩ := oa
    obtain ⟨k', _⟩ := oa'
    change k = k' at ho
    subst hn ho
    refine fwd_bind fwd_sortedE fun _ _ _ => ?_
    exact fwd_bind (fwd_externalT _ _ _ _ _ _ _) fun _ _ _ => fwd_ok trivial
  | .requestExternalQuery, _, args, _ =>
    refine fwd_ok fun ⟨⟨name, ens⟩, payload, oa, ()⟩ ⟨⟨name', ens'⟩, payload', oa', ()⟩ ⟨⟨hn, he⟩, hi, ho, _⟩ => ?_
    change name = name' at hn
    obtain ⟨k, _⟩ := oa
    obtain ⟨k', _⟩ := oa'
    obtain ⟨ke, _⟩ := ens
    obtain ⟨ke', _⟩ := ens'
    change k = k' at ho
    change ke = ke' at he
    subst hn ho he
    refine fwd_bind fwd_sortedE fun _ _ _ => ?_
    exact fwd_bind (fwd_externalT _ _ _ _ _ _ _) fun _ _ _ => fwd_ok trivial
  | .requestCommand, _, args, _ | .requestQuery, _, args, _ =>
    refine fwd_ok fun ⟨name, payload, oa, ()⟩ ⟨name', payload', oa', ()⟩ ⟨hn, hi, ho, _⟩ => ?_
    change name = name' at hn
    obtain ⟨k, _⟩ := oa
    obtain ⟨k', _⟩ := oa'
    change k = k' at ho
    subst hn ho
    refine fwd_bind fwd_sortedE fun _ _ _ => ?_
    exact fwd_bind (fwd_ownT _ _ _ _ _) fun _ _ _ => fwd_ok trivial
  | .outside, _, _, _ => exact fwd_ok fun _ _ _ => fwd_ok rfl
  | .rule, _, _, _ => exact fwd_ok fun _ _ _ => fwd_ok trivial
  | .spec, _, _, _ | .service, _, _, _ | .anyService, _, _, _ | .machine, _, _, _ | .timers, _, _, _ | .noTimers, _, _, _ | .lateByAtMost, _, _, _
  | .unbounded, _, _, _ | .reaction, _, _, _
  | .external, _, _, _ | .topic, _, _, _ | .declareCommand, _, _, _ | .declareQuery, _, _, _ | .declareOwnCommand, _, _, _
  | .declareOwnQuery, _, _, _ | .declareTopic, _, _, _ | .declareExternalCommand, _, _, _
  | .declareExternalQuery, _, _, _ | .subscribe, _, _, _ | .model, _, _, _ | .scope, _, _, _ | .bounds, _, _, _ | .values, _, _, _ | .valuesFor, _, _, _ | .explore, _, _, _ | .search, _, _, _
  | .commandInput, _, _, _ | .queryInput, _, _, _ | .topicInput, _, _, _ | .externalCommandInput, _, _, _ | .externalQueryInput, _, _, _ | .budgets, _, _, _ | .bound, _, _, _ | .instancesBound, _, _, _ | .deadline, _, _, _ => rfl

end

section
variable {L : Layout} {G : List Ty} (gs : GlobalEncodings L G)

def GlobsLike : Prop := ∀ {t : Ty} (v : Var G t), Fwd (EncLike t) (v.enc gs) (v.enc gs)

variable {gs}

theorem like_placed {pl : SpecPlace} : {t : Ty} → {a b : Code L t} → Like t a b → Like t (Code.placed pl t a) (Code.placed pl t b)
  | .fn _ _, _, _, h => fun xs ys hl => fwd_placed (h xs ys hl)
  | .dsl _ _, _, _, h | .list _, _, _, h | .int, _, _, h | .str, _, _, h | .tuple _, _, _, h | .adt .., _, _, h
  | .param _, _, _, h | .bag _, _, _, h | .table .., _, _, h | .point _, _, _, h | .id, _, _, h | .span, _, _, h | .bool, _, _, h => h

theorem like_ite? {r : Ty} {m m' : Term .bool} {a b c : Code L r} (h : Code.ite? r m a b = some c)
    (a' b' : Code L r) : ∃ c', Code.ite? r m' a' b' = some c' ∧ Like r c c' := by
  simp only [Code.ite?] at h ⊢
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x', hx'⟩ := Code.sorted?_of_some hx a'
  obtain ⟨y', hy'⟩ := Code.sorted?_of_some hy b'
  obtain ⟨c', hc', hl⟩ := like_ofSorted? h (.ite m' x' y')
  exact ⟨c', by simp [hx', hy', hc'], hl⟩

theorem fwd_ite {r : Ty} {e : EncodeGap} {m m' : Term .bool} {a a' b b' : Code L r} :
    Fwd (Like r) (need e (Code.ite? r m a b)) (need e (Code.ite? r m' a' b')) :=
  fwd_need (fun _ hc => like_ite? hc a' b') fun _ hc => (like_ite? hc a b).imp fun _ h => h.1

def OptLike {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

mutual
theorem encode_like (hg : GlobsLike gs) : {Γ : List Ty} → {t : Ty} → (e : Expr T G Γ t) → {σ σ' : Codes L Γ} →
    Likes Γ σ σ' → Fwd (EncLike t) (encode L gs e σ) (encode L gs e σ')
  | _, _, .int _, _, _, _ => fwd_ok trivial
  | _, _, .str _, _, _, _ => fwd_ok trivial
  | _, _, .bool _, _, _, _ => fwd_ok trivial
  | _, _, .var v, _, _, h => fwd_ok (like_var v h)
  | _, _, .global v, _, _, _ => hg v
  | _, _, .ctor v es _, _, _, h => by
    simp only [encode]
    refine fwd_placed ?_
    exact fwd_bind (encodes_like hg es h) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_bind fwd_codesSorted fun _ _ _ =>
      fwd_bind (fwd_adtCtor _ _ _ _ _) fun _ _ _ => fwd_ok trivial
  | _, _, .field _ k _ e _, _, _, h => by
    simp only [encode]
    refine fwd_placed ?_
    refine fwd_bind (encode_like hg e h) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    split
    · exact fwd_bind fwd_ofSorted fun _ _ hl => fwd_ok hl
    · rfl
  | _, _, .index e k _, _, _, h => by
    simp only [encode]
    refine fwd_placed ?_
    exact fwd_bind (encode_like hg e h) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_bind_same fun _ =>
      fwd_bind fwd_ofSorted fun _ _ hl => fwd_ok hl
  | _, _, .update _ e p _, _, _, h => by
    simp only [encode]
    refine fwd_placed ?_
    refine fwd_bind (encode_like hg e h) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    split
    · exact fwd_bind (encodePatch_like hg p h _ _ _ _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
    · rfl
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
      fwd_bind (fwd_mapM (fun _ _ _ => fwd_sortedE) hs) fun _ _ ht =>
        fwd_bind (fwd_listOf _ (forall2_length ht)) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  | _, _, .tuple es _, _, _, h => by
    simp only [encode]
    refine fwd_placed ?_
    exact fwd_bind (encodes_like hg es h) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_bind fwd_codesSorted fun _ _ _ =>
      fwd_bind_same fun _ => fwd_ok trivial
  | _, _, .bin op l r _, _, _, h => by
    simp only [encode]
    refine fwd_placed ?_
    exact fwd_bind (encode_like hg l h) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_bind (encode_like hg r h) fun ⟨_, _⟩ ⟨_, _⟩ _ =>
      fwd_bind (fwd_encodeBin op) fun _ _ hr => fwd_ok hr
  | _, _, .not e, _, _, h => by
    simp only [encode]
    exact fwd_bind (encode_like hg e h) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  | _, _, .neg e, _, _, h => by
    simp only [encode]
    exact fwd_bind (encode_like hg e h) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  | _, _, .prim p args hp pl, _, _, _ => by
    simp only [encode]
    refine fwd_placed ?_
    exact fwd_bind (primCode_like p pl.lit args hp) fun _ _ hc => fwd_ok (like_placed hc)
  | _, _, .close site env _ _ _ _, _, _, h => by
    simp only [encode]
    refine fwd_placed ?_
    exact fwd_bind (encodes_like hg env h) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_bind fwd_codesSorted fun _ _ _ =>
      fwd_ok rfl
  | _, _, .closeRequest .., _, _, _ => rfl
theorem encodes_like (hg : GlobsLike gs) : {Γ : List Ty} → {ts : List Ty} → (es : Exprs T G Γ ts) → {σ σ' : Codes L Γ} →
    Likes Γ σ σ' → Fwd (fun a b => Likes ts a.1 b.1) (encodes L gs es σ) (encodes L gs es σ')
  | _, _, .nil, _, _, _ => fwd_ok trivial
  | _, _, .cons e es, _, _, h => by
    simp only [encodes]
    exact fwd_bind (encode_like hg e h) fun ⟨_, _⟩ ⟨_, _⟩ h1 =>
      fwd_bind (encodes_like hg es h) fun ⟨_, _⟩ ⟨_, _⟩ h2 => fwd_ok ⟨h1, h2⟩
theorem encodeItems_like (hg : GlobsLike gs) : {Γ : List Ty} → {t : Ty} → (es : Items T G Γ t) → {σ σ' : Codes L Γ} →
    Likes Γ σ σ' → Fwd (fun a b => Forall2 (Like t) a.1 b.1) (encodeItems L gs es σ) (encodeItems L gs es σ')
  | _, _, .nil, _, _, _ => fwd_ok trivial
  | _, _, .cons e es, _, _, h => by
    simp only [encodeItems]
    exact fwd_bind (encode_like hg e h) fun ⟨_, _⟩ ⟨_, _⟩ h1 =>
      fwd_bind (encodeItems_like hg es h) fun ⟨_, _⟩ ⟨_, _⟩ h2 => fwd_ok ⟨h1, h2⟩
theorem encodePatch_like (hg : GlobsLike gs) : {Γ : List Ty} → {ts : List Ty} → (p : Patch T G Γ ts) →
    {σ σ' : Codes L Γ} → Likes Γ σ σ' → (d : Nat) → (x x' : Term (.dt d)) → (j : Nat) →
    Fwd (fun _ _ => True) (encodePatch L gs p σ d x j) (encodePatch L gs p σ' d x' j)
  | _, _, .nil, _, _, _, _, _, _, _ => fwd_ok trivial
  | _, _, .keep rest, _, _, h, d, x, x', j => by
    simp only [encodePatch]
    exact fwd_bind (encodePatch_like hg rest h d x x' _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
  | _, _, .set e rest, _, _, h, d, x, x', j => by
    simp only [encodePatch]
    exact fwd_bind (encode_like hg e h) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_bind fwd_sortedE fun _ _ _ =>
      fwd_bind (encodePatch_like hg rest h d x x' _) fun ⟨_, _⟩ ⟨_, _⟩ _ => fwd_ok trivial
theorem encodeClauses_like (hg : GlobsLike gs) : {Γ : List Ty} → {t r : Ty} → {sh : List Shape} → {ne : Bool} →
    (cs : Clauses T G Γ t r sh ne) → {σ σ' : Codes L Γ} → Likes Γ σ σ' → {s s' : Code L t} → Like t s s' →
    Fwd (OptLike fun p q => Like r p.1 q.1) (encodeClauses L gs cs σ s) (encodeClauses L gs cs σ' s')
  | _, _, _, _, _, .nil, _, _, _, _, _, _ => fwd_ok trivial
  | _, _, _, _, _, .cons p body rest, _, _, h, _, _, hs => by
    simp only [encodeClauses]
    refine fwd_bind (encodePat_like p hs) fun ⟨_, _⟩ ⟨_, _⟩ hδ => ?_
    refine fwd_bind (encode_like hg body (likes_append hδ h)) fun ⟨_, _⟩ ⟨_, _⟩ hb => ?_
    refine fwd_bind (encodeClauses_like hg rest h hs) fun o o' ho => ?_
    cases o <;> cases o' <;> simp only [OptLike] at ho
    · exact fwd_ok hb
    · exact fwd_bind fwd_ite fun _ _ hc => fwd_ok hc
  | _, _, _, _, _, .guarded p g body rest, _, _, h, _, _, hs => by
    simp only [encodeClauses]
    refine fwd_bind (encodePat_like p hs) fun ⟨_, _⟩ ⟨_, _⟩ hδ => ?_
    refine fwd_bind (encode_like hg g (likes_append hδ h)) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    refine fwd_bind (encode_like hg body (likes_append hδ h)) fun ⟨_, _⟩ ⟨_, _⟩ hb => ?_
    refine fwd_bind (encodeClauses_like hg rest h hs) fun o o' ho => ?_
    cases o <;> cases o' <;> simp only [OptLike] at ho
    · exact fwd_ok hb
    · exact fwd_bind fwd_ite fun _ _ hc => fwd_ok hc
theorem encodeCase_like (hg : GlobsLike gs) : {Γ : List Ty} → {t r : Ty} → {sh : List Shape} → {ne : Bool} →
    (cs : Clauses T G Γ t r sh ne) → (hne : ne = true) → {σ σ' : Codes L Γ} → Likes Γ σ σ' → {s s' : Code L t} →
    Like t s s' → Fwd (EncLike r) (encodeCase L gs cs hne σ s) (encodeCase L gs cs hne σ' s')
  | _, _, _, _, _, .nil, hne, _, _, _, _, _, _ => nomatch hne
  | _, _, _, _, _, .cons p body rest, _, _, _, h, _, _, hs => by
    simp only [encodeCase]
    refine fwd_bind (encodePat_like p hs) fun ⟨_, _⟩ ⟨_, _⟩ hδ => ?_
    refine fwd_bind (encode_like hg body (likes_append hδ h)) fun ⟨_, _⟩ ⟨_, _⟩ hb => ?_
    refine fwd_bind (encodeClauses_like hg rest h hs) fun o o' ho => ?_
    cases o <;> cases o' <;> simp only [OptLike] at ho
    · exact fwd_ok hb
    · exact fwd_bind fwd_ite fun _ _ hc => fwd_ok hc
  | _, _, _, _, _, .guarded p g body rest, _, _, _, h, _, _, hs => by
    simp only [encodeCase]
    refine fwd_bind (encodePat_like p hs) fun ⟨_, _⟩ ⟨_, _⟩ hδ => ?_
    refine fwd_bind (encode_like hg g (likes_append hδ h)) fun ⟨_, _⟩ ⟨_, _⟩ _ => ?_
    refine fwd_bind (encode_like hg body (likes_append hδ h)) fun ⟨_, _⟩ ⟨_, _⟩ hb => ?_
    refine fwd_bind (encodeClauses_like hg rest h hs) fun o o' ho => ?_
    cases o <;> cases o' <;> simp only [OptLike] at ho
    · exact fwd_ok hb
    · exact fwd_bind fwd_ite fun _ _ hc => fwd_ok hc
end

end

section
variable {L : Layout}

theorem globsLike_encode : {G : List Ty} → (defs : Defs T G) → GlobsLike (defs.encode L)
  | _ :: _, .snoc defs _ body, _, .here => by
    show Fwd _ (encode L (defs.encode L) body ()) (encode L (defs.encode L) body ())
    exact encode_like (globsLike_encode defs) body (show Likes [] () () from trivial)
  | _ :: _, .snoc defs _ _, _, .there v => globsLike_encode defs v

theorem Site.code_like {Γ : List Ty} {t : Ty} (s : Site T Γ t) {σ σ' : Codes L Γ} (h : Likes Γ σ σ') :
    Fwd (EncLike t) (s.code L σ) (s.code L σ') :=
  encode_like (globsLike_encode s.defs) s.body h

theorem likes_envCodes : (Γ : List Ty) → (hd : Ty.isStructureFrees T Γ = true) → (hf : Ty.holdsFns T Γ = false) → (ρ : Ty.dens T Γ) →
    Fwd (fun a b => a = b ∧ Likes Γ a b) (envCodes L Γ hd hf ρ) (envCodes L Γ hd hf ρ)
  | [], _, _, () => fwd_ok ⟨rfl, trivial⟩
  | _ :: Γ, _, _, (_, xs) => by
    simp only [envCodes]
    exact fwd_bind_same fun _ => fwd_bind (likes_envCodes Γ _ _ xs) fun _ _ ⟨e, hl⟩ =>
      fwd_ok ⟨by rw [e], like_of_termCoded (Ty.termCoded_of_isStructureFree (isStructureFrees_cons ‹_›).1 (holdsFns_cons ‹_›).1) _ _,
        e ▸ hl⟩

theorem likes_of_termCoded : {ts : List Ty} → ts.all Ty.termCoded = true → (xs ys : Codes L ts) → Likes ts xs ys
  | [], _, _, _ => trivial
  | _ :: _, h, (x, xs), (y, ys) =>
    ⟨like_of_termCoded (all_termCoded_cons h).1 x y, likes_of_termCoded (all_termCoded_cons h).2 xs ys⟩

theorem like_define {t : Ty} {s s' : Code L t} (h : Like t s s') : Like t (Code.define t s) (Code.define t s') := by
  cases t with
  | fn ps r =>
    by_cases hc : r.termCoded = true ∧ ps.all Ty.termCoded = true
    · simp only [Code.define, hc, and_self, ↓reduceDIte]
      intro xs ys _
      have hb := h _ _ (likes_of_termCoded hc.2 (paramCodes ps hc.2 0) (paramCodes ps hc.2 0))
      rcases hx : s (paramCodes ps hc.2 0) with e | ⟨o, co⟩
      · rw [hx] at hb; rw [show s' (paramCodes ps hc.2 0) = .error e from hb]; rfl
      · obtain ⟨⟨o', co'⟩, hy, -⟩ := fwd_ok_of hb hx
        rw [hy]
        exact fwd_ok (like_of_termCoded hc.1 _ _)
    · simp only [Code.define, hc, ↓reduceDIte]; exact h
  | _ => exact h

theorem Closure.code_like {t : Ty} (f : Closure T t) : Fwd (EncLike t) (f.code L) (f.code L) := by
  unfold Closure.code
  exact fwd_bind (likes_envCodes _ _ _ _) fun _ _ ⟨e, hl⟩ => fwd_bind (e ▸ Site.code_like f.source (e ▸ hl))
    fun _ _ hl => fwd_ok (like_define hl)

end

end Tazuna.Smt
