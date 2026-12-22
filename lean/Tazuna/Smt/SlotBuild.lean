import Tazuna.Smt.EncodeRelThm
import Tazuna.Smt.Known

/-! Slots read and collections built from handles typed by their table. -/

namespace Tazuna.Smt
open Tazuna.Ir (Forall2)

/-- Both parts of a pair are in `t`. -/
def BothIn {α β : Type} (V : TermTable → α → Prop) (W : TermTable → β → Prop) (t : TermTable) (p : α × β) : Prop :=
  V t p.1 ∧ W t p.2

instance {α β : Type} {V : TermTable → α → Prop} {W : TermTable → β → Prop} [Stays V] [Stays W] : Stays (BothIn V W) :=
  ⟨fun h hle => ⟨Stays.le h.1 hle, Stays.le h.2 hle⟩⟩

/-- Each of a list's pairs is in `t` where both lists' members are. -/
theorem zip_valid {α β : Type} {V : TermTable → α → Prop} {W : TermTable → β → Prop} {t : TermTable} {xs : List α}
    {ys : List β} (hx : AllIn V t xs) (hy : AllIn W t ys) : AllIn (BothIn V W) t (xs.zip ys) :=
  fun _ h => ⟨hx _ (List.of_mem_zip h).1, hy _ (List.of_mem_zip h).2⟩

/-- Code that builds: `ok` says in which tables it runs, those its own nodes are in. -/
structure Fn (A F : TermTable → Type) where
  ok : TermTable → Prop
  keep : ∀ {t u : TermTable}, ok t → t.Le u → ok u
  run : {t : TermTable} → ok t → A t → Grown t F

abbrev FnIn (A F : TermTable → Type) := In (fun t (f : Fn A F) => f.ok t)

instance {A F : TermTable → Type} : Stays (fun t (f : Fn A F) => f.ok t) := ⟨fun {_ _ f} h hle => f.keep h hle⟩

@[inline] def In.app {A F : TermTable → Type} {t : TermTable} (f : FnIn A F t) (a : A t) : Grown t F := f.val.run f.valid a

/-- A test of two terms of one sort. -/
abbrev EqIn (s : SmtSort) := FnIn (fun t => TmIn t s × TmIn t s) (TmIn · .bool)

instance (ss : List SmtSort) : Stays (α := no_index (List (Slot ss))) (SlotsValid (ss := ss)) := ⟨fun h hle => h.le hle⟩

@[inline] def TmIn.cast {t : TermTable} {s s' : SmtSort} (h : s = s') (x : TmIn t s) : TmIn t s' := ⟨x.id, x.valid.cast h⟩

/-- Terms of one sort in `t`. -/
abbrev TmsIn (s : SmtSort) := In (AllIn (@Tm.Valid s))

section
variable {X : TermTable} {M : SolverModel} {ss : List SmtSort}

theorem gate_true {f : Tm .bool} (hf : X.den M f.id = .bool true) : {S S' : List (Slot ss)} → Gated X f S S' →
    {sv : List (Bool × List Val)} → SlotsDen X M S sv → SlotsDen X M S' sv
  | [], [], _, [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨hx, hg⟩, hS⟩, (_, _) :: _, ⟨hgb, hxs, hS'⟩ =>
    ⟨by rw [hg M, hf, hgb]; rfl, by rw [hx]; exact hxs, gate_true hf hS hS'⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

theorem gate_false {f : Tm .bool} (hf : X.den M f.id = .bool false) : {S S' : List (Slot ss)} → Gated X f S S' →
    SlotsDen X M S' (S.map fun sl => (false, sl.2.dens X M))
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨hx, hg⟩, hS⟩ => ⟨by rw [hg M, hf]; rfl, by rw [hx], gate_false hf hS⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem occupied_false {α : Type} (g : α → List Val) (S : List α) : occupied (S.map fun a => (false, g a)) = [] := by
  induction S <;> simp [occupied]

end

namespace G
variable {ss : List SmtSort} {t : TermTable} {s r : SmtSort} {β : Type}

/-- `op` over what `one` builds of each member, the last with `base`. -/
def foldT {V : TermTable → β → Prop} [Stays V] (one : {u : TermTable} → In V u → Grown u (TmIn · r))
    (op : {u : TermTable} → TmIn u r → TmIn u r → Grown u (TmIn · r)) (base : {u : TermTable} → Grown u (TmIn · r)) :
    {t : TermTable} → (xs : List β) → AllIn V t xs → Grown t (TmIn · r)
  | _, [], _ => base
  | _, x :: xs, h =>
    (one ⟨x, h x (.head _)⟩).bind fun h1 a =>
    (foldT one op base xs (Stays.le (V := AllIn V) (fun y hy => h y (.tail _ hy)) h1)).bind fun h2 b => op (a.lift h2) b

theorem foldT_keeps {V : TermTable → β → Prop} [Stays V] {one : {u : TermTable} → In V u → Grown u (TmIn · r)}
    {op : {u : TermTable} → TmIn u r → TmIn u r → Grown u (TmIn · r)} {base : {u : TermTable} → Grown u (TmIn · r)}
    {oneV : TermTable → SolverModel → β → Val} {opV : Val → Val → Val} {baseV : Val}
    (hone : ∀ {u} (x : In V u), (one x).Keeps fun X a => ∀ M, X.den M a.id = oneV X M x.val)
    (hop : ∀ {u} (a b : TmIn u r), (op a b).Keeps fun X c => ∀ M, X.den M c.id = opV (X.den M a.id) (X.den M b.id))
    (hbase : ∀ {u}, (base (u := u)).Keeps fun X b => ∀ M, X.den M b.id = baseV) :
    {t : TermTable} → (xs : List β) → (h : AllIn V t xs) →
    (foldT one op base xs h).Keeps fun X a => ∀ M, X.den M a.id = xs.foldr (fun x acc => opV (oneV X M x) acc) baseV
  | _, [], _ => hbase
  | _, x :: xs, h => .bind (hone _) fun h1 a ha => .bind (foldT_keeps hone hop hbase xs _) fun h2 b hb X hX M => by
      have h3 := (Grown.le _).trans hX
      rw [hop _ _ X hX M, List.foldr_cons, ← ha X (h2.trans h3) M, ← hb X h3 M]; rfl

/-- `foldT` over the slots with each one's `q`. -/
def foldSlots (one : {u : TermTable} → TmIn u .bool → TmIn u s → Grown u (TmIn · r))
    (op : {u : TermTable} → TmIn u r → TmIn u r → Grown u (TmIn · r)) (base : {u : TermTable} → Grown u (TmIn · r))
    (S : SlotsIn t ss) (qs : TmsIn s t) : Grown t (TmIn · r) :=
  foldT (V := BothIn (SlotOf fun sl : Slot ss => sl) (@Tm.Valid s))
    (fun x => one ⟨x.val.1.1.id, x.valid.1.1⟩ ⟨x.val.2.id, x.valid.2⟩) op base (S.val.zip qs.val)
    (zip_valid S.valid qs.valid)

/-- What `foldSlots` builds from slots standing for `ys`, when a free slot leaves the rest's value and an occupied one
adds its item's by `c`. -/
theorem foldSlots_keeps {α γ : Type} {E : α → List Val → Prop} {V : α → Val → Prop}
    {one : {u : TermTable} → TmIn u .bool → TmIn u s → Grown u (TmIn · r)}
    {op : {u : TermTable} → TmIn u r → TmIn u r → Grown u (TmIn · r)} {base : {u : TermTable} → Grown u (TmIn · r)}
    {oneV : Val → Val → Val} {opV : Val → Val → Val} {φ : γ → Val} (c : α → γ → γ) (k : γ)
    (hone : ∀ {u} (f : TmIn u .bool) (q : TmIn u s), (one f q).Keeps fun X a => ∀ M, X.den M a.id = oneV (X.den M f.id) (X.den M q.id))
    (hop : ∀ {u} (a b : TmIn u r), (op a b).Keeps fun X c => ∀ M, X.den M c.id = opV (X.den M a.id) (X.den M b.id))
    (hbase : ∀ {u}, (base (u := u)).Keeps fun X b => ∀ M, X.den M b.id = φ k)
    (free : ∀ q n, opV (oneV (.bool false) q) (φ n) = φ n) (occ : ∀ y q n, V y q → opV (oneV (.bool true) q) (φ n) = φ (c y n))
    (S : SlotsIn t ss) (qs : TmsIn s t) :
    (foldSlots one op base S qs).Keeps fun X a => ∀ M sv ys, AlignedV X M E V S.val qs.val sv ys →
      X.den M a.id = φ (ys.foldr c k) :=
  (foldT_keeps (V := BothIn (SlotOf fun sl : Slot ss => sl) (@Tm.Valid s))
    (one := fun x => one ⟨x.val.1.1.id, x.valid.1.1⟩ ⟨x.val.2.id, x.valid.2⟩)
    (oneV := fun X M p => oneV (X.den M p.1.1.id) (X.den M p.2.id)) (fun _ => hone _ _) hop hbase _
    (zip_valid S.valid qs.valid)).mono
    fun X _ h M sv ys hA => by
      rw [h M]
      generalize S.val = S at hA; generalize qs.val = qs at hA
      let rec go : (S : List (Slot ss)) → (qs : List (Tm s)) → (sv : List (Bool × List Val)) → (ys : List α) →
          AlignedV X M E V S qs sv ys → (S.zip qs).foldr
            (fun p acc => opV (oneV (X.den M p.1.1.id) (X.den M p.2.id)) acc) (φ k) = φ (ys.foldr c k)
        | [], [], [], [], _ => rfl
        | (_, _) :: S, _ :: qs, (false, _) :: sv, ys, ⟨hf, _, hA⟩ => by
          rw [List.zip_cons_cons, List.foldr_cons, go S qs sv ys hA, hf, free]
        | (_, _) :: S, _ :: qs, (true, _) :: sv, y :: ys, ⟨hf, _, _, hq, hA⟩ => by
          rw [List.zip_cons_cons, List.foldr_cons, go S qs sv ys hA, hf, occ y _ _ hq]; rfl
      exact go S qs sv ys hA

def anySlotT (S : SlotsIn t ss) (qs : TmsIn .bool t) : Grown t (TmIn · .bool) :=
  foldSlots and or (lit false) S qs

section
variable {S : SlotsIn t ss}

theorem anySlotT_keeps (qs : TmsIn .bool t) : (anySlotT S qs).Keeps fun X r => ∀ {α : Type} {E : α → List Val → Prop} {P : α → Bool} M sv ys,
    Aligned X M E P S.val qs.val sv ys → X.den M r.id = .bool (ys.any P) := fun X hX _ E P M sv ys hA =>
  (foldSlots_keeps (E := E) (V := fun y v => v = .bool (P y)) (oneV := fun f q => .bool (f.toBool && q.toBool))
    (opV := fun a b => .bool (a.toBool || b.toBool)) (φ := .bool) (fun y b => P y || b) false and_keeps or_keeps
    (lit_keeps false) (fun _ _ => rfl) (fun y q n h => by subst h; rfl) S qs X hX M sv ys hA).trans
    (congrArg _ (by clear hA; induction ys with
        | nil => rfl
        | cons y ys ih => rw [List.foldr_cons, ih, List.any_cons]))

end

theorem ctor_keeps (d k : Nat) (as : ArgsIn t) : (ctor d k as).Keeps fun X x => ∀ M, X.den M x.id = .ctor d k (X.dens M as.args) :=
  fun X hX M => by
    have hle := (ctor d k as).le.trans hX
    rw [TmIn.den_at _ hX, Grown.val_den, ctor_den, TermTable.dens_le hle M as.valid]

/-- A slot as a term of the slot datatype `dt`. -/
def slotTerm (dt : Nat) (sl : Slot ss) (h : sl.1.Valid t ∧ sl.2.Valid t) : Grown t (TmIn · (.dt dt)) :=
  ctor dt 0 ⟨⟨.bool, sl.1⟩ :: sl.2.sigmas, by
    simp only [TermTable.AllValid, List.mem_cons, forall_eq_or_imp]; exact ⟨h.1, SlotItems.allValid_sigmas h.2⟩⟩

/-- What `slotTerm` stands for. -/
theorem slotTerm_keeps {dt : Nat} {sl : Slot ss} (h : sl.1.Valid t ∧ sl.2.Valid t) : (slotTerm dt sl h).Keeps fun X r =>
    ∀ M, X.den M r.id = .ctor dt 0 (X.den M sl.1.id :: sl.2.dens X M) := fun X hX M => by
  have hle := (slotTerm dt sl h).le.trans hX
  rw [TmIn.den_at _ hX, Grown.val_den]; unfold slotTerm
  rw [ctor_den]
  simp only [TermTable.dens, List.map_cons, SlotItems.map_sigmas, SlotItems.dens_le hle M h.2, TermTable.den_le hle M h.1.1]

/-- The collection of datatype `d` whose slots are `S`. -/
def slotsTerm (d dt : Nat) (S : SlotsIn t ss) : Grown t (TmIn · (.dt d)) :=
  (mapT TmIn.plain S.val fun h sl hsl => slotTerm dt sl (Stays.le (V := SlotOf fun sl : Slot ss => sl) (S.valid sl hsl) h)).bind
    fun _ r => ctor d 0 ⟨r.val.map fun x => ⟨.dt dt, x⟩, fun _ hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact r.valid y hy⟩

theorem slotsTerm_keeps {d dt : Nat} (S : SlotsIn t ss) : (slotsTerm d dt S).Keeps fun X r => ∀ M sv,
    SlotsDen X M S.val sv → X.den M r.id = slotsVal d dt sv := by
  refine .bind (mapT_keeps (R := fun sl X x => ∀ M, X.den M x.id = .ctor dt 0 (X.den M sl.1.id :: sl.2.dens X M)) _ _
    fun sl hsl _ h => slotTerm_keeps _) fun h1 r hr X hX M sv hsv => ?_
  have h2 := (Grown.le _).trans hX
  rw [TmIn.den_at _ hX, Grown.val_den, ctor_den, slotsVal, ← TermTable.dens_le h2 M (fun _ hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact r.valid y hy)]
  have hr := hr X h2
  refine congrArg _ ?_
  dsimp only
  generalize r.val = xs at hr; generalize S.val = S at hr hsv
  induction S generalizing xs sv with
  | nil => match xs, sv, hr, hsv with | [], [], _, _ => rfl
  | cons sl S ih => match xs, sv, hr, hsv with
    | x :: xs, (b, vs) :: sv, ⟨hx, hr⟩, ⟨hf, hv, hsv⟩ =>
      simp only [TermTable.dens, List.map_cons] at ih ⊢
      rw [hx M, hf, hv]; exact congrArg _ (ih sv xs (by assumption) (by assumption))

/-- Each occupied slot's `c` holds. -/
def guardsT (S : SlotsIn t ss) (cs : TmsIn .bool t) : Grown t (TmIn · .bool) :=
  allMap (α := Tm .bool × Tm .bool) (List.zipWith (fun (f, _) c => (f, c)) S.val cs.val) fun h p hp =>
    have hv : p.1.Valid t ∧ p.2.Valid t := by
      obtain ⟨sl, hsl, c, hc, rfl⟩ := mem_zipWith_of hp; exact ⟨(S.valid sl hsl).1, cs.valid c hc⟩
    (not ⟨p.1.id, hv.1.le h⟩).bind fun h1 nf => or nf ⟨p.2.id, hv.2.le (h.trans h1)⟩

theorem guardsT_keeps (S : SlotsIn t ss) (cs : TmsIn .bool t) : (guardsT S cs).Keeps fun X r => ∀ M,
    (X.Holds M r.tm ↔ GuardsHold X M S.val cs.val) := by
  unfold guardsT allMap
  refine .bind (mapT_keeps (R := fun p X c => ∀ M, (X.Holds M c ↔ (X.Holds M p.1 → X.Holds M p.2))) _ _
    fun p hp _ h => .bind (not_holds _) fun h1 nf hnf => (or_holds _ _).mono fun X hX hr M => ?_) fun _ r hr =>
    (allT_holds _ _).mono fun X hX hc M => ?_
  · rw [hr M, hnf X ((Grown.le _).trans hX) M]; exact ⟨fun h a => h.resolve_left (· a), fun h => (Classical.em _).elim (fun a => .inr (h a)) .inl⟩
  · rw [hc M]; exact guards_forall2 (Ir.forall2_imp (fun _ _ h => h M) (hr X ((Grown.le _).trans hX)))

end G

section
variable {α : Type} {ss : List SmtSort} {slot : α → Slot ss} {t u : TermTable}

/-- The values' slots. -/
def slotsBy (S : SlotsBy slot t) : SlotsIn t ss := ⟨S.val.map slot, S.valid⟩

/-- One of the values, in a later table. -/
def slotMem (S : SlotsBy slot t) (h : t.Le u) {x : α} (hx : x ∈ S.val) : In (SlotOf slot) u :=
  ⟨x, Stays.le (V := SlotOf slot) (S.valid _ (List.mem_map_of_mem hx)) h⟩

/-- The values' slots, item by item, as one list. -/
def slotsFlat (S : In (AllIn fun u (xs : List α) => SlotsValid u (xs.map slot)) t) : SlotsBy slot t :=
  ⟨S.val.flatten, List.forall_mem_map.2 fun _ hx =>
    have ⟨xs, hxs, hx⟩ := List.mem_flatten.1 hx; S.valid xs hxs _ (List.mem_map_of_mem hx)⟩

/-- The values of both, in the later one's table. -/
def slotsAppend (S : SlotsBy slot t) (h : t.Le u) (S' : SlotsBy slot u) : SlotsBy slot u :=
  ⟨S.val ++ S'.val, by rw [List.map_append]; exact slotsValid_append.2 ⟨S.valid.le h, S'.valid⟩⟩

end

namespace G
variable {ss : List SmtSort} {t : TermTable} {s : SmtSort}

/-- The slots' first items. -/
def firstT {t : TermTable} (sl : Slot (s :: ss)) (h : SlotOf (fun sl : Slot (s :: ss) => sl) t sl) : TmIn t s := ⟨sl.2.1.id, h.2.1⟩

/-- Of each slot, whether its first item equals `key`. -/
def keyQs (eq : EqIn s t) (S : SlotsIn t (s :: ss)) (key : TmIn t s) : Grown t (TmsIn .bool) :=
  mapT TmIn.plain S.val fun h sl hsl => (eq.lift h).app (firstT sl (Stays.le (V := SlotOf _) (S.valid sl hsl) h), key.lift h)

section
variable {α : Type}

/-- What `R` reads of the first occupied slot whose `q` holds, else `dflt`. -/
def pickT {s : SmtSort} (R : {u : TermTable} → (sl : Slot ss) → SlotOf (fun sl : Slot ss => sl) u sl → TmIn u s) :
    {t : TermTable} → TmIn t s → (S : List (Slot ss)) → SlotsValid t S → (qs : List (Tm .bool)) →
    AllIn (@Tm.Valid .bool) t qs → Grown t (TmIn · s)
  | _, dflt, sl :: S, hS, q :: qs, hq =>
    (and ⟨sl.1.id, (hS sl (.head _)).1⟩ ⟨q.id, hq q (.head _)⟩).bind fun h1 c =>
    (pickT R (dflt.lift h1) S (fun x hx => ⟨(hS x (.tail _ hx)).1.le h1, (hS x (.tail _ hx)).2.le h1⟩) qs
      (fun x hx => (hq x (.tail _ hx)).le h1)).bind fun h2 r =>
    ite (c.lift h2) ((R sl (hS sl (.head _))).lift (h1.trans h2)) r
  | _, dflt, [], _, _, _ | _, dflt, _ :: _, _, [], _ => .pure dflt

theorem pickT_keeps {M : SolverModel} {s : SmtSort} {E : α → List Val → Prop} {P : α → Bool} {V : α → Val → Prop}
    {R : {u : TermTable} → (sl : Slot ss) → SlotOf (fun sl : Slot ss => sl) u sl → TmIn u s}
    (hR : ∀ {u X : TermTable} (_ : u.Le X) (sl : Slot ss) (h : SlotOf (fun sl : Slot ss => sl) u sl) y,
      E y (sl.2.dens X M) → V y (X.den M (R sl h).id)) :
    {t : TermTable} → (dflt : TmIn t s) → (S : List (Slot ss)) → (hS : SlotsValid t S) → (qs : List (Tm .bool)) →
    (hq : AllIn (@Tm.Valid .bool) t qs) → (pickT R dflt S hS qs hq).Keeps fun X r => ∀ sv ys, Aligned X M E P S qs sv ys →
      ∀ y, ys.find? P = some y → V y (X.den M r.id)
  | _, dflt, sl :: S, hS, q :: qs, hq => by
    rw [pickT]
    refine .bind (and_keeps _ _) fun h1 c hc => .bind (pickT_keeps (E := E) (P := P) (V := V) hR _ S _ qs _)
      fun h2 r hr X hX sv ys hA y hy => ?_
    have h3 := (Grown.le _).trans hX
    rw [ite_keeps _ _ _ X hX M, TmIn.lift_id, hc X (h2.trans h3) M]
    match sv, ys, hA with
    | (false, vs) :: sv, ys, ⟨hf, _, hA⟩ =>
      simp only [hf, Val.toBool, Bool.false_and]
      exact hr X h3 sv ys hA y hy
    | (true, vs) :: sv, y' :: ys, ⟨hf, hx, he, hqy, hA⟩ =>
      simp only [hf, hqy, Val.toBool, Bool.true_and]
      rw [List.find?_cons] at hy
      cases hp : P y' with
      | true =>
        simp only [hp, Option.some.injEq] at hy ⊢; subst hy
        exact hR (h1.trans (h2.trans h3)) sl _ _ (hx ▸ he)
      | false => simp only [hp] at hy ⊢; exact hr X h3 sv ys hA y hy
  | _, dflt, [], _, qs, _ => fun X _ sv ys hA y hy => by
    match qs, sv, ys, hA with
    | [], [], [], _ => simp at hy
  | _, dflt, _ :: _, _, [], _ => fun X _ sv ys hA y hy => by
    match sv, hA with
    | [], h => exact h.elim
    | (false, _) :: _, h => exact h.elim
    | (true, _) :: _, h => exact (by cases ys <;> exact h.elim)

/-- A slot's second item. -/
def secondT {u : TermTable} {s s' : SmtSort} (sl : Slot (s :: s' :: ss))
    (h : SlotOf (fun sl : Slot (s :: s' :: ss) => sl) u sl) : TmIn u s' := ⟨sl.2.2.1.id, h.2.2.1⟩

end

/-- Whether some occupied slot's `q` holds, the tests built before their disjunction. -/
def anyBothT (S : SlotsIn t ss) (qs : TmsIn .bool t) : Grown t (TmIn · .bool) :=
  (mapT (α := Slot ss × Tm .bool) TmIn.plain (S.val.zip qs.val) fun h p hp =>
    and ⟨p.1.1.id, (S.valid _ (List.of_mem_zip hp).1).1.le h⟩ ⟨p.2.id, (qs.valid _ (List.of_mem_zip hp).2).le h⟩).bind
    fun _ r => anyT r.val r.valid

theorem anyBothT_keeps (S : SlotsIn t ss) (qs : TmsIn .bool t) : (anyBothT S qs).Keeps fun X r =>
    ∀ {α : Type} {E : α → List Val → Prop} {P : α → Bool} M sv ys,
      Aligned X M E P S.val qs.val sv ys → X.den M r.id = .bool (ys.any P) := by
  refine .bind (mapT_keeps (R := fun (p : Slot ss × Tm .bool) X a => ∀ M, X.den M a.id =
    .bool ((X.den M p.1.1.id).toBool && (X.den M p.2.id).toBool)) _ _ fun p hp _ h => and_keeps _ _) fun _ as has =>
    (anyT_keeps _ _).mono fun X hX ha α E P M sv ys hA => (ha M).trans (congrArg _ ?_)
  have h := has X ((Grown.le _).trans hX)
  generalize S.val = S at hA h; generalize qs.val = qs at hA h; generalize as.val = as at h
  let rec go : (S : List (Slot ss)) → (qs as : List (Tm .bool)) → (sv : List (Bool × List Val)) → (ys : List α) →
      Forall2 (fun (p : Slot ss × Tm .bool) a => ∀ M, X.den M a.id =
        .bool ((X.den M p.1.1.id).toBool && (X.den M p.2.id).toBool)) (S.zip qs) as → Aligned X M E P S qs sv ys →
      (as.any fun a => (X.den M a.id).toBool) = ys.any P
    | [], [], [], [], [], _, _ => rfl
    | (_, _) :: S, _ :: qs, a :: as, (false, _) :: sv, ys, ⟨ha, h⟩, ⟨hf, _, hA⟩ => by
      rw [List.any_cons, go S qs as sv ys h hA, ha M, hf]; rfl
    | (_, _) :: S, _ :: qs, a :: as, (true, _) :: sv, y :: ys, ⟨ha, h⟩, ⟨hf, _, _, hq, hA⟩ => by
      rw [List.any_cons, List.any_cons, go S qs as sv ys h hA, ha M, hf, hq]; rfl
  exact go S qs as sv ys h hA

/-- Slot `i` of the collection `lst` (datatype `d`, slots of datatype `dt`), read through the constructors it builds. -/
def knownSlot (d dt i : Nat) (ss : List SmtSort) (lst : TmIn t (.dt d)) : Grown t (SlotIn · ss) :=
  (selK d 0 i lst).bind fun _ x => slotK dt ss x

theorem knownSlot_keeps {d dt i : Nat} (lst : TmIn t (.dt d)) : (knownSlot d dt i ss lst).Keeps fun X r =>
    ∀ M b vs, M.sel d 0 i (X.den M lst.id) = .ctor dt 0 (.bool b :: vs) → vs.length = ss.length →
      B.SlotReads X M (b, vs) r.slot :=
  .bind (selK_keeps _) fun _ y hy X hX M b vs hv hl => by
    have hle := (slotK dt ss y).le.trans hX
    have e := slotK_sat dt ss y M
    rw [show y.den M = _ from (y.den_at hle M).symm.trans ((hy X hle M).trans hv)] at e
    have hf := (TermTable.den_le hX M (TmIn.id_lt _)).trans e.1
    refine ⟨hf.trans (by simp), fun hb => ?_⟩
    dsimp only at hb
    refine (SlotItems.dens_le hX M (ItemsIn.valid _)).trans ((e.2 (e.1.trans (by simp [hb]))).trans ?_)
    rw [sels_ctor M 1 ss.length (by simp [hl]; omega)]
    simp

/-- The `n` slots of the collection `lst` (datatype `d`, slots of datatype `dt`), as `knownSlot` reads them. -/
def knownSlotsAll (d dt n : Nat) (ss : List SmtSort) (lst : TmIn t (.dt d)) : Grown t (SlotsIn · ss) :=
  mapT (V := SlotOf fun sl : Slot ss => sl) (F := (SlotIn · ss)) (fun r => ⟨r.slot, r.flag.valid, r.items.valid⟩)
    (List.range n) fun h i _ => knownSlot d dt i ss (lst.lift h)

theorem knownSlotsAll_keeps {d dt n : Nat} (lst : TmIn t (.dt d)) :
    (knownSlotsAll d dt n ss lst).Keeps fun X S => S.val.length = n ∧ ∀ M sv, X.den M lst.id = slotsVal d dt sv →
      sv.length = n → (∀ p ∈ sv, p.2.length = ss.length) → Forall2 (B.SlotReads X M) sv S.val :=
  (mapT_keeps (V := SlotOf fun sl : Slot ss => sl) (F := (SlotIn · ss))
    (R := fun i X sl => ∀ M b vs, M.sel d 0 i (X.den M lst.id) = .ctor dt 0 (.bool b :: vs) →
      vs.length = ss.length → B.SlotReads X M (b, vs) sl) _ _ fun _ _ _ _ => knownSlot_keeps _).mono
    fun X _ h => ⟨by simpa using (Ir.forall2_length h).symm, fun M sv hv hn hw =>
      slotReads_of hv hw (by rw [hn]; exact Ir.forall2_imp (fun _ _ h => h M) h)⟩

/-- The slots whose flag is not the literal `false`. -/
def liveSlots (S : SlotsIn t ss) : SlotsIn t ss :=
  ⟨S.val.filter fun sl => !B.isFalse t sl.1, fun sl h => S.valid sl (List.mem_filter.1 h).1⟩

/-- `knownSlotsAll`, the ones whose flag is the literal `false` left out. -/
def knownSlots (d dt n : Nat) (ss : List SmtSort) (lst : TmIn t (.dt d)) : Grown t (SlotsIn · ss) :=
  (knownSlotsAll d dt n ss lst).bind fun _ S => .pure (liveSlots S)

theorem knownSlots_keeps {d dt n : Nat} (lst : TmIn t (.dt d)) :
    (knownSlots d dt n ss lst).Keeps fun X S => ∀ M sv, X.den M lst.id = slotsVal d dt sv → sv.length = n →
      (∀ p ∈ sv, p.2.length = ss.length) → ∃ sv', SlotsDen X M S.val sv' ∧ occupied sv' = occupied sv :=
  .bind (knownSlotsAll_keeps _) fun _ _ hS X hX M sv hv hn hw => slotReads_live hX ((hS X hX).2 M sv hv hn hw)

/-- The `n` slots of the collection (datatype `dl`, slots of datatype `dt`) that constructor 0 of `r` (datatype `d`)
holds first, each flag also requiring that constructor, read as `knownSlots` reads. -/
def knownOkSlots (d dl dt n : Nat) (ss : List SmtSort) (r : TmIn t (.dt d)) : Grown t (SlotsIn · ss) :=
  (caseK (s := .dt dl) d 0 0 r).bind fun _ c =>
  (mapT (V := SlotOf fun sl : Slot ss => sl) (F := (SlotIn · ss)) (fun r => ⟨r.slot, r.flag.valid, r.items.valid⟩)
    (List.range n) fun h i _ => (knownSlot dl dt i ss (c.2.lift h)).bind fun h1 sl =>
      (andK (c.1.lift (h.trans h1)) sl.flag).bind fun h2 g => .pure ⟨g, sl.items.lift h2⟩).bind fun _ S =>
  .pure (liveSlots S)

theorem knownOkSlots_keeps {d dl dt n : Nat} (r : TmIn t (.dt d)) :
    (knownOkSlots d dl dt n ss r).Keeps fun X S => ∀ M,
      ((X.den M r.id).is d 0 = false → ∃ sv', SlotsDen X M S.val sv' ∧ occupied sv' = []) ∧
      ∀ sv, M.sel d 0 0 (X.den M r.id) = slotsVal dl dt sv → sv.length = n → (∀ p ∈ sv, p.2.length = ss.length) →
        (X.den M r.id).is d 0 = true → ∃ sv', SlotsDen X M S.val sv' ∧ occupied sv' = occupied sv := by
  refine .bind (caseK_keeps _) fun _ c hc => ?_
  refine .bind (mapT_keeps (V := SlotOf fun sl : Slot ss => sl) (F := (SlotIn · ss)) (R := fun i X sl => ∀ M,
      (X.den M c.1.id = .bool false → X.den M sl.1.id = .bool false) ∧
      (X.den M c.1.id = .bool true → ∀ b vs, M.sel dl 0 i (X.den M c.2.id) = .ctor dt 0 (.bool b :: vs) →
        vs.length = ss.length → B.SlotReads X M (b, vs) sl)) _ _ fun i _ u h =>
    .bind (knownSlot_keeps _) fun h1 sl hsl => .bind (andK_keeps _ _) fun h2 g hg X hX M => ?_) fun h3 S hS X hX M => ?_
  · have ea := hg X hX M
    refine ⟨fun hf => ea.trans (by rw [TmIn.lift_id, hf]; rfl), fun ht b vs hv hl => ?_⟩
    have es := hsl X (h2.trans hX) M b vs (by rw [TmIn.lift_id]; exact hv) hl
    exact ⟨ea.trans (by rw [TmIn.lift_id, ht, show X.den M sl.flag.id = _ from es.1]; rfl), es.2⟩
  · have hP := hS X hX
    have hc := hc X (h3.trans hX) M
    refine ⟨fun hf => ?_, fun sv hv hl hw ht => ?_⟩
    · have hR : Forall2 (B.SlotReads X M) (List.replicate n (false, ([] : List Val))) S.val := by
        rw [List.range_eq_range'] at hP
        exact forall2_range' 0 _ (by simpa using hP) fun i hi sl h =>
          ⟨by simpa using (h M).1 (hc.1.trans (congrArg _ hf)), fun h => by simp at h⟩
      obtain ⟨sv', h1, h2⟩ := slotReads_live hX hR
      exact ⟨sv', h1, h2.trans (occupied_empty [] n)⟩
    · have hg : X.den M c.1.id = .bool true := hc.1.trans (congrArg _ ht)
      exact slotReads_live hX (slotReads_of ((hc.2 hg).trans hv) hw
        (by rw [hl]; exact Ir.forall2_imp (fun _ _ h => (h M).2 hg) hP))

/-- `S`, each flag also requiring `f`. -/
def gateSlots (f : TmIn t .bool) (S : SlotsIn t ss) : Grown t (SlotsIn · ss) :=
  mapT (V := SlotOf fun sl : Slot ss => sl) (F := (SlotIn · ss)) (fun r => ⟨r.slot, r.flag.valid, r.items.valid⟩) S.val
    fun h sl hsl =>
      have hv := S.valid sl hsl
      (and (f.lift h) ⟨sl.1.id, hv.1.le h⟩).bind fun h1 g => .pure ⟨g, ⟨sl.2, hv.2.le (h.trans h1)⟩⟩

theorem gateSlots_keeps (f : TmIn t .bool) (S : SlotsIn t ss) :
    (gateSlots f S).Keeps fun X r => Gated X f.tm S.val r.val :=
  mapT_keeps _ _ fun _ _ _ _ => .bind (and_keeps _ _) fun _ _ hg X hX => ⟨rfl, hg X hX⟩

/-- `1` where `f` holds, else `0`. -/
def oneIf (f : TmIn t .bool) : Grown t (TmIn · .int) :=
  (int 1).bind fun h1 o => (int 0).bind fun h2 z => ite (f.lift (h1.trans h2)) (o.lift h2) z

theorem oneIf_keeps (f : TmIn t .bool) :
    (oneIf f).Keeps fun X r => ∀ M, X.den M r.id = .int (if (X.den M f.id).toBool then 1 else 0) :=
  .bind (int_keeps 1) fun h1 o ho => .bind (int_keeps 0) fun h2 z hz X hX M => by
    have h3 := (Grown.le _).trans hX
    rw [ite_keeps _ _ _ X hX M, TmIn.lift_id, TmIn.lift_id, ho X (h2.trans h3) M, hz X h3 M]; split <;> rfl

/-- How many slots are occupied. -/
def sizeT (S : SlotsIn t ss) : Grown t (TmIn · .int) :=
  foldT (V := SlotOf fun sl : Slot ss => sl) (fun x => oneIf ⟨x.val.1.id, x.valid.1⟩) add (int 0) S.val S.valid

theorem sizeT_keeps (S : SlotsIn t ss) : (sizeT S).Keeps fun X r => ∀ M sv, SlotsDen X M S.val sv →
    X.den M r.id = .int (occupied sv).length :=
  (foldT_keeps (V := SlotOf fun sl : Slot ss => sl) (one := fun x => oneIf ⟨x.val.1.id, x.valid.1⟩)
    (oneV := fun X M sl => .int (if (X.den M sl.1.id).toBool then 1 else 0))
    (opV := fun a b => .int (a.toInt + b.toInt)) (fun _ => oneIf_keeps _) add_keeps
    (int_keeps 0) _ S.valid).mono fun X _ h M sv hS => by
      refine (h M).trans ?_
      generalize S.val = S at hS
      induction S generalizing sv with
      | nil => match sv, hS with | [], _ => rfl
      | cons sl S ih => match sv, hS with
        | (b, _) :: sv, ⟨hf, _, hS⟩ =>
          rw [List.foldr_cons, ih sv hS, hf]
          cases b <;> simp [occupied, Val.toBool, Val.toInt]; omega

/-- The sum of `as`, the last with `0`. -/
def sumT (as : TmsIn .int t) : Grown t (TmIn · .int) :=
  foldT (V := @Tm.Valid .int) (fun x => .pure ⟨x.val.id, x.valid⟩) add (int 0) as.val as.valid

theorem sumT_keeps (as : TmsIn .int t) : (sumT as).Keeps fun X r => ∀ M,
    X.den M r.id = .int (as.val.map fun a => (X.den M a.id).toInt).sum :=
  (foldT_keeps (V := @Tm.Valid .int) (oneV := fun X M a => X.den M a.id) (opV := fun a b => .int (a.toInt + b.toInt))
    (fun _ _ _ _ => rfl) add_keeps (int_keeps 0) _ as.valid).mono fun X _ h M => (h M).trans <| by
      induction as.val with
      | nil => rfl
      | cons a as ih => rw [List.foldr_cons, ih]; rfl

/-- The number after `n` where `f` takes `n`, else `n`. -/
def nextT (n : TmIn t .int) (f : TmIn t .bool) : Grown t (TmIn · .int) := (oneIf f).bind fun h i => add (n.lift h) i

theorem nextT_keeps (n : TmIn t .int) (f : TmIn t .bool) : (nextT n f).Keeps fun X r => ∀ M (k : Nat) (b : Bool),
    X.den M f.id = .bool b → X.den M n.id = .int k → X.den M r.id = .int ((k + (if b then 1 else 0) : Nat) : Int) :=
  .bind (oneIf_keeps _) fun _ i hi X hX M k b hf hn => by
    rw [add_keeps _ _ X hX M, hi X ((Grown.le _).trans hX) M, TmIn.lift_id, hn, hf]
    cases b <;> simp [Val.toBool, Val.toInt]

end G

/-- What `o` holds, if anything, is in `t`. -/
abbrev OptIn {α : Type} (V : TermTable → α → Prop) (t : TermTable) (o : Option α) : Prop := ∀ a ∈ o, V t a

instance {α : Type} {V : TermTable → α → Prop} [Stays V] : Stays (OptIn V) := ⟨fun h hle a ha => Stays.le (h a ha) hle⟩

end Tazuna.Smt
