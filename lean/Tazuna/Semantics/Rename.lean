import Tazuna.Semantics.Eval
import Tazuna.Semantics.Order
import Tazuna.Semantics.Lists

namespace Tazuna.Ir

variable {T : Signatures}

structure PartialBijection where
  rel : Nat → Nat → Prop
  func : ∀ {a b b'}, rel a b → rel a b' → b = b'
  inj : ∀ {a a' b}, rel a b → rel a' b → a = a'

def PartialBijection.inv (p : PartialBijection) : PartialBijection :=
  ⟨fun a b => p.rel b a, fun h h' => p.inj h h', fun h h' => p.func h h'⟩

def PartialBijection.refl : PartialBijection where
  rel a b := a = b
  func := by rintro _ _ _ rfl rfl; rfl
  inj := by rintro _ _ _ rfl rfl; rfl

/-- The renaming a relation on values reads (`Ty.relWith`): a partial bijection on the step counters fresh ids are
made from, and a move of every instant by `shift` milliseconds. No spec can write an instant, so no step can tell a
shifted state from its original (Lamport, "Real-Time Model Checking is Really Simple", 2005). -/
structure ValRen extends PartialBijection where
  shift : Int

def ValRen.inv (p : ValRen) : ValRen := { p.toPartialBijection.inv with shift := -p.shift }

def ValRen.point (R : ValRen) : TimeUnit → Int → Int → Prop
  | .ms, a, b => b = a + R.shift
  | .day, a, b => a = b

theorem ValRen.point_inv {R : ValRen} {u : TimeUnit} {a b : Int} : R.point u a b ↔ R.inv.point u b a := by
  cases u with
  | day => exact eq_comm
  | ms =>
    simp only [ValRen.point, ValRen.inv]
    omega

theorem ValRen.point_ms_eq {R : ValRen} {a b : Int} (h : R.point .ms a b) : b = a + R.shift := h

theorem ValRen.point_ms_of {R : ValRen} {a b : Int} (h : b = a + R.shift) : R.point .ms a b := h

@[coe] def PartialBijection.toValRen (P : PartialBijection) : ValRen := { P with shift := 0 }

instance : Coe PartialBijection ValRen := ⟨PartialBijection.toValRen⟩

theorem PartialBijection.point_of_eq {P : PartialBijection} {u : TimeUnit} {a b : Int} (h : a = b) :
    P.toValRen.point u a b := by
  cases u with
  | day => exact h
  | ms => show b = a + 0; omega

theorem PartialBijection.point_eq {P : PartialBijection} {u : TimeUnit} {a b : Int} (h : P.toValRen.point u a b) :
    a = b := by
  cases u with
  | day => exact h
  | ms => have h : b = a + 0 := h; omega

theorem ValRen.point_beq {R : ValRen} {u : TimeUnit} {a b a' b' : Int} (h : R.point u a b) (h' : R.point u a' b') :
    (a == a') = (b == b') := by
  cases u with
  | day => rw [show a = b from h, show a' = b' from h']
  | ms =>
    simp only [ValRen.point] at h h'
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    omega

abbrev ValRen.refl : ValRen := PartialBijection.refl.toValRen

/-- A renaming of the names steps make: `ctr` renames the step counters fresh ids are made from, `wire` the wire ids of
requests. -/
structure Renaming where
  ctr : ValRen
  wire : PartialBijection

def Renaming.inv (R : Renaming) : Renaming := ⟨R.ctr.inv, R.wire.inv⟩

def IdV.Rel (R : ValRen) (a b : IdV) : Prop :=
  (∃ s, a = .named s ∧ b = .named s) ∨ ∃ c c' i, R.rel c c' ∧ a = .fresh c i ∧ b = .fresh c' i

theorem IdV.rel_inv {R : ValRen} {a b : IdV} : IdV.Rel R a b ↔ IdV.Rel R.inv b a := by
  constructor <;> rintro (⟨s, rfl, rfl⟩ | ⟨c, c', i, h, rfl, rfl⟩)
  · exact .inl ⟨s, rfl, rfl⟩
  · exact .inr ⟨c', c, i, h, rfl, rfl⟩
  · exact .inl ⟨s, rfl, rfl⟩
  · exact .inr ⟨c', c, i, h, rfl, rfl⟩

theorem IdV.rel_eq {R : ValRen} {a b a' b' : IdV} (h : IdV.Rel R a b) (h' : IdV.Rel R a' b') : a = a' ↔ b = b' := by
  rcases h with ⟨s, rfl, rfl⟩ | ⟨c, c', i, hc, rfl, rfl⟩ <;>
    rcases h' with ⟨s', rfl, rfl⟩ | ⟨d, d', j, hd, rfl, rfl⟩
  · simp
  · simp
  · simp
  · constructor
    · intro e; obtain ⟨rfl, rfl⟩ := IdV.fresh.inj e; rw [R.func hc hd]
    · intro e; obtain ⟨rfl, rfl⟩ := IdV.fresh.inj e; rw [R.inj hc hd]

section Relation
variable (D : Dsl → List Ty → Carrier) (RD : (k : Dsl) → (a : List Ty) → (D k a).1 → (D k a).1 → Prop) (R : ValRen)

/-- Values of type `t` that are the same up to the renaming `R`, with bags and tables as multisets and structure
values related by `RD`. -/
def Ty.relWith : (t : Ty) → (Ty.semWith D T t).1 → (Ty.semWith D T t).1 → Prop
  | .int, a, b | .span, a, b | .bool, a, b => a = b
  | .str, a, b => a = b
  | .list t, a, b => Forall2 (fun x y => Ty.relWith t x y) a b
  | .tuple ts, a, b => Dens.Rel2 ts (fun t _ x y => Ty.relWith t x y) a b
  | .fn ps r, f, g => ∀ xs ys, Dens.Rel2 ps (fun t _ x y => Ty.relWith t x y) xs ys → Ty.relWith r (f xs) (g ys)
  | .adt _ _, a, b =>
    Alts.Rel2 (fun _ x y => Dens.Rel2 _ (fun t _ x y => Ty.relWith t x y) x y) (Adt.toAlts a) (Adt.toAlts b)
  | .param _, _, _ => True
  | .bag t, a, b => Multi (fun x y => Ty.relWith t x y) a b
  | .table k v, a, b => Multi (fun e e' => Ty.relWith k e.1 e'.1 ∧ Ty.relWith v e.2 e'.2) a.1 b.1
  | .point u, a, b => R.point u a b
  | .id, a, b => IdV.Rel R a b
  | .dsl k args, a, b => RD k args a b
termination_by t => t.size T

/-- Tuples related value by value. -/
abbrev Ty.relsWith (ts : List Ty) : (Ty.semsWith D T ts).1 → (Ty.semsWith D T ts).1 → Prop :=
  Dens.Rel2 ts fun t _ x y => Ty.relWith D RD R t x y

end Relation

/-! One step of `Ty.relWith` per former: it is well-founded, so it unfolds only by its equations. Each lemma reads as
well for `Ty.rel0` and `Ty.relV`, which are `Ty.relWith` at one reader. -/
section RelStep
variable {D : Dsl → List Ty → Carrier} {RD : (k : Dsl) → (a : List Ty) → (D k a).1 → (D k a).1 → Prop} {R : ValRen}

theorem Ty.relWith_int {a b : (Ty.semWith D T .int).1} : Ty.relWith D RD R .int a b ↔ a = b := by
  simp only [Ty.relWith]
theorem Ty.relWith_str {a b : (Ty.semWith D T .str).1} : Ty.relWith D RD R .str a b ↔ a = b := by
  simp only [Ty.relWith]
theorem Ty.relWith_span {a b : (Ty.semWith D T .span).1} : Ty.relWith D RD R .span a b ↔ a = b := by
  simp only [Ty.relWith]
theorem Ty.relWith_bool {a b : (Ty.semWith D T .bool).1} : Ty.relWith D RD R .bool a b ↔ a = b := by
  simp only [Ty.relWith]
theorem Ty.relWith_point {u : TimeUnit} {a b : (Ty.semWith D T (.point u)).1} :
    Ty.relWith D RD R (.point u) a b ↔ R.point u a b := by simp only [Ty.relWith]
theorem Ty.relWith_id {a b : (Ty.semWith D T .id).1} : Ty.relWith D RD R .id a b ↔ IdV.Rel R a b := by
  simp only [Ty.relWith]
theorem Ty.relWith_dsl {k : Dsl} {as : List Ty} {a b : (Ty.semWith D T (.dsl k as)).1} :
    Ty.relWith D RD R (.dsl k as) a b ↔ RD k as a b := by simp only [Ty.relWith]
theorem Ty.relWith_list {t : Ty} {a b : (Ty.semWith D T (.list t)).1} :
    Ty.relWith D RD R (.list t) a b ↔ Forall2 (Ty.relWith D RD R t) a b := by simp only [Ty.relWith]
theorem Ty.relWith_bag {t : Ty} {a b : (Ty.semWith D T (.bag t)).1} :
    Ty.relWith D RD R (.bag t) a b ↔ Multi (Ty.relWith D RD R t) a b := by simp only [Ty.relWith]
theorem Ty.relWith_table {k v : Ty} {a b : (Ty.semWith D T (.table k v)).1} :
    Ty.relWith D RD R (.table k v) a b ↔
      Multi (fun e e' => Ty.relWith D RD R k e.1 e'.1 ∧ Ty.relWith D RD R v e.2 e'.2) a.1 b.1 := by
  simp only [Ty.relWith]
theorem Ty.relWith_tuple {ts : List Ty} {a b : (Ty.semWith D T (.tuple ts)).1} :
    Ty.relWith D RD R (.tuple ts) a b ↔ Ty.relsWith D RD R ts a b := by simp only [Ty.relsWith, Ty.relWith]
theorem Ty.relWith_fn {ps : List Ty} {r : Ty} {f g : (Ty.semWith D T (.fn ps r)).1} :
    Ty.relWith D RD R (.fn ps r) f g ↔ ∀ xs ys, Ty.relsWith D RD R ps xs ys → Ty.relWith D RD R r (f xs) (g ys) := by
  simp only [Ty.relsWith, Ty.relWith]
theorem Ty.relWith_adt {n : TypeName} {args : List Ty} {a b : (Ty.semWith D T (.adt n args)).1} :
    Ty.relWith D RD R (.adt n args) a b ↔
      Alts.Rel2 (fun _ x y => Ty.relsWith D RD R _ x y) (Adt.toAlts a) (Adt.toAlts b) := by
  simp only [Ty.relsWith, Ty.relWith]

end RelStep

def Dsl.rel0 (R : ValRen) : (k : Dsl) → (a : List Ty) → (Dsl.base k a).1 → (Dsl.base k a).1 → Prop
  | .fresh, _, x, y => R.rel x y
  | _, _, _, _ => True

abbrev Ty.rel0 (R : ValRen) (t : Ty) : t.den0 T → t.den0 T → Prop := Ty.relWith Dsl.base (Dsl.rel0 R) R t

section Inverse
variable {D : Dsl → List Ty → Carrier} {RD RD' : (k : Dsl) → (a : List Ty) → (D k a).1 → (D k a).1 → Prop} {R : ValRen}

theorem forall2_swap_iff {α β : Type} {r : α → β → Prop} {r' : β → α → Prop} (h : ∀ a b, r a b ↔ r' b a) :
    {xs : List α} → {ys : List β} → (Forall2 r xs ys ↔ Forall2 r' ys xs)
  | [], [] => Iff.rfl
  | _ :: _, _ :: _ => and_congr (h _ _) (forall2_swap_iff h)
  | [], _ :: _ | _ :: _, [] => Iff.rfl

theorem Multi.swap_iff {α β : Type} {r : α → β → Prop} {r' : β → α → Prop} (h : ∀ a b, r a b ↔ r' b a)
    {xs : List α} {ys : List β} : Multi r xs ys ↔ Multi r' ys xs :=
  ⟨fun m => m.flip.imp fun b a h' => (h a b).1 h', fun m => m.flip.imp fun a b h' => (h a b).2 h'⟩

theorem Ty.relWith_inv (hRD : ∀ k a x y, RD k a x y ↔ RD' k a y x) : (t : Ty) → (x y : (Ty.semWith D T t).1) →
    (Ty.relWith D RD R t x y ↔ Ty.relWith D RD' R.inv t y x)
  | .int, _, _ | .str, _, _ | .span, _, _ | .bool, _, _ => by simp only [Ty.relWith]; exact eq_comm
  | .point _, _, _ => by simp only [Ty.relWith]; exact ValRen.point_inv
  | .list t, _, _ => by simp only [Ty.relWith]; exact forall2_swap_iff (fun a b => Ty.relWith_inv hRD t a b)
  | .tuple ts, x, y => by
    simp only [Ty.relWith]; exact Dens.rel2_swap (fun t _ a b => Ty.relWith_inv hRD t a b) x y
  | .fn ps r, f, g => by
    simp only [Ty.relWith]
    constructor
    · intro h ys xs hr
      exact (Ty.relWith_inv hRD r _ _).1 (h xs ys ((Dens.rel2_swap (fun t _ a b => Ty.relWith_inv hRD t a b) xs ys).2 hr))
    · intro h xs ys hr
      exact (Ty.relWith_inv hRD r _ _).2 (h ys xs ((Dens.rel2_swap (fun t _ a b => Ty.relWith_inv hRD t a b) xs ys).1 hr))
  | .adt _ _, x, y => by
    simp only [Ty.relWith]
    exact Alts.rel2_swap (fun _ a b => Dens.rel2_swap (fun t _ a b => Ty.relWith_inv hRD t a b) a b) _ _
  | .param _, _, _ => by simp only [Ty.relWith]
  | .bag t, _, _ => by simp only [Ty.relWith]; exact Multi.swap_iff (fun a b => Ty.relWith_inv hRD t a b)
  | .table k v, _, _ => by
    simp only [Ty.relWith]
    exact Multi.swap_iff fun _ _ => and_congr (Ty.relWith_inv hRD k _ _) (Ty.relWith_inv hRD v _ _)
  | .id, _, _ => by simp only [Ty.relWith]; exact IdV.rel_inv
  | .dsl k a, x, y => by simp only [Ty.relWith]; exact hRD k a x y
termination_by t => t.size T

end Inverse

theorem Dsl.rel0_inv {R : ValRen} : ∀ k a x y, Dsl.rel0 R k a x y ↔ Dsl.rel0 R.inv k a y x
  | k, _, _, _ => by cases k <;> exact Iff.rfl

theorem Ty.rel0_inv {R : ValRen} {t : Ty} {x y : t.den0 T} : Ty.rel0 R t x y ↔ Ty.rel0 R.inv t y x :=
  Ty.relWith_inv Dsl.rel0_inv t x y

section Canon
attribute [local instance] lexOrd

/-- A structure-free value as a term, with each fresh id's step counter renamed by `σ` and each instant moved by `δ`
milliseconds. A declared type's value is the tuple of its variant's index and its fields. -/
def Ty.canonBy (σ : Nat → Nat) (δ : Int) : (t : Ty) → t.den0 T → ErlangTerm
  | .int, n | .span, n => .int n
  | .bool, true => .tuple [.int 0]
  | .bool, false => .tuple [.int 1]
  | .str, s => .bin s.1
  | .list t, xs => .list (xs.map fun x => Ty.canonBy σ δ t x)
  | .bag t, xs => .list (ErlangTerm.sort (xs.map fun x => Ty.canonBy σ δ t x))
  | .tuple ts, x => .tuple (Dens.mapMem ts x fun t _ y => Ty.canonBy σ δ t y)
  | .adt _ _, x =>
    let y := Alts.view (Adt.toAlts x)
    .tuple (.int (y.1.val : Nat) :: Dens.mapMem _ y.2 fun t _ z => Ty.canonBy σ δ t z)
  | .table k v, x =>
    let ps := ErlangTerm.sort (x.1.map fun e => (Ty.canonBy σ δ k e.1, Ty.canonBy σ δ v e.2))
    .map (ps.map (·.1)) (ps.map (·.2))
  | .point .ms, d => .int ((show Int from d) + δ)
  | .point .day, d => .int d
  | .id, .fresh s i => .tuple [.int (σ s), .bin i.1]
  | .id, .named s => .bin s.1
  | .dsl .fresh _, n => .int (σ (show Nat from n))
  | .param _, _ | .fn .., _ | .dsl .., _ => .atom ""
termination_by t => t.size T

/-- A structure-free value as a term that two values share exactly when `==` holds between them, on comparable types. -/
abbrev Ty.canon (t : Ty) (x : t.den0 T) : ErlangTerm := Ty.canonBy _root_.id 0 t x

theorem Ty.canon_iff : (t : Ty) → t.comparable T = true → (x y : t.den0 T) →
    ((Ty.semWith Dsl.base T t).2 x y = true ↔ Ty.canon t x = Ty.canon t y)
  | .int, _, x, y | .span, _, x, y => by
    simp only [Ty.canon, Ty.canonBy]
    exact (beq_iff_eq (α := Int) (a := x) (b := y)).trans ⟨congrArg ErlangTerm.int, ErlangTerm.int.inj⟩
  | .bool, _, x, y => (beq_iff_eq (α := Bool) (a := x) (b := y)).trans (by cases x <;> cases y <;> simp [Ty.canonBy])
  | .str, _, x, y => by
    simp only [Ty.canon, Ty.canonBy]
    exact (beq_iff_eq (α := Str) (a := x) (b := y)).trans ⟨fun h => h ▸ rfl, fun h => Subtype.ext (ErlangTerm.bin.inj h)⟩
  | .point .ms, _, x, y => by
    simp only [Ty.canon, Ty.canonBy]
    exact (beq_iff_eq (α := Int) (a := x) (b := y)).trans
      ⟨fun h => h ▸ rfl, fun h => (Int.add_left_inj 0).1 (ErlangTerm.int.inj h)⟩
  | .point .day, _, x, y => by
    simp only [Ty.canon, Ty.canonBy]
    exact (beq_iff_eq (α := Int) (a := x) (b := y)).trans ⟨congrArg ErlangTerm.int, ErlangTerm.int.inj⟩
  | .param _, _, x, y => by simp only [Ty.canon, Ty.canonBy, iff_true]; rfl
  | .id, _, x, y => (@decide_eq_true_iff (@Eq IdV x y) (instDecidableEqIdV x y)).trans (by
    cases x <;> cases y <;> simp [Ty.canonBy, Subtype.ext_iff]; omega)
  | .list t, h, xs, ys => by
    simp only [Ty.comparable_list] at h
    show listBeq _ xs ys = true ↔ _
    simp only [Ty.canon, Ty.canonBy, ErlangTerm.list.injEq]
    exact listBeq_iff (g := fun x => Ty.canon t x) (Ty.canon_iff t h) xs ys
  | .bag t, h, xs, ys => by
    simp only [Ty.comparable_bag] at h
    show bagBeq _ xs ys = true ↔ _
    simp only [Ty.canon, Ty.canonBy, ErlangTerm.list.injEq, ErlangTerm.sort_eq_iff]
    exact bagBeq_iff (g := fun x => Ty.canon t x) (Ty.canon_iff t h) xs ys
  | .tuple ts, h, x, y => by
    simp only [Ty.canon, Ty.canonBy, ErlangTerm.tuple.injEq]
    exact Dens.beq_iff_mapMem ts _ (fun t m x y => Ty.canon_iff t (Ty.comparables_iff.1 h t m) x y) x y
  | .adt i args, h, x, y => by
    have ho := Ty.comparable_adt_iff.1 h
    rw [Adt.beq_toAlts]
    simp only [Ty.canon, Ty.canonBy]
    exact Alts.beq_iff_view
      (g := fun v ys => ErlangTerm.tuple (.int (v.val : Nat) :: Dens.mapMem _ ys fun t _ z => Ty.canonBy _root_.id 0 t z))
      (fun v w _ _ e => by
        simp only [ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.int.injEq, Int.ofNat_inj] at e
        exact Fin.ext e.1)
      (fun v x y => (Dens.beq_iff_mapMem _ _
        (fun t m x y => Ty.canon_iff t (ho _ (List.get_mem _ _) t m) x y) x y).trans
          ⟨fun e => by rw [e], fun e => by simpa only [ErlangTerm.tuple.injEq, List.cons.injEq, true_and] using e⟩) _ _
  | .table k v, h, x, y => by
    simp only [Ty.comparable_table, Bool.and_eq_true] at h
    show tableBeq _ _ x.1 y.1 = true ↔ _
    simp only [Ty.canon, Ty.canonBy, ErlangTerm.map.injEq, map_fst_snd_iff, ErlangTerm.sort_eq_iff]
    exact tableBeq_iff (Ty.canon_iff k h.1) (Ty.canon_iff v h.2) x.2 y.2
  | .dsl k _, h, x, y => by
    cases k <;> simp at h
    simp only [Ty.canon, Ty.canonBy]
    exact (beq_iff_eq (α := Nat) (a := x) (b := y)).trans
      ⟨fun e => congrArg (fun n : Nat => ErlangTerm.int n) e, fun e => Int.ofNat_inj.1 (ErlangTerm.int.inj e)⟩
  | .fn .., h, _, _ => by simp at h
termination_by t => t.size T

end Canon

abbrev Ty.deq0 (t : Ty) : t.den0 T → t.den0 T → Bool := (Ty.semWith Dsl.base T t).2

theorem Ty.deq0_symm {t : Ty} (h : t.comparable T = true) {x y : t.den0 T} (e : t.deq0 x y = true) : t.deq0 y x = true :=
  (Ty.canon_iff t h y x).2 ((Ty.canon_iff t h x y).1 e).symm

theorem Ty.deq0_trans {t : Ty} (h : t.comparable T = true) {x y z : t.den0 T} (e : t.deq0 x y = true)
    (e' : t.deq0 y z = true) : t.deq0 x z = true :=
  (Ty.canon_iff t h x z).2 (((Ty.canon_iff t h x y).1 e).trans ((Ty.canon_iff t h y z).1 e'))

section Deq
variable {α β κ κ' ν ν' : Type}

theorem listBeq_forall2 {r : α → β → Prop} {f : α → α → Bool} {g : β → β → Bool}
    (hfg : ∀ a b a' b', r a b → r a' b' → f a a' = g b b') :
    {xs : List α} → {ys : List β} → {xs' : List α} → {ys' : List β} → Forall2 r xs ys → Forall2 r xs' ys' →
    listBeq f xs xs' = listBeq g ys ys'
  | [], [], [], [], _, _ | [], [], _ :: _, _ :: _, _, _ | _ :: _, _ :: _, [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨h1, h⟩, ⟨h1', h'⟩ => by
    simp only [listBeq, hfg _ _ _ _ h1 h1', listBeq_forall2 hfg h h']
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => h.elim
  | _, _, [], _ :: _, _, h | _, _, _ :: _, [], _, h => h.elim

theorem countBy_forall2 {r : α → β → Prop} {f : α → α → Bool} {g : β → β → Bool}
    (hfg : ∀ a b a' b', r a b → r a' b' → f a a' = g b b') {x : α} {y : β} (hxy : r x y) {xs : List α} {ys : List β}
    (h : Forall2 r xs ys) : countBy f x xs = countBy g y ys :=
  forall2_length (forall2_filter (fun _ _ hab => hfg _ _ _ _ hxy hab) h)

theorem bagBeq_forall2 {r : α → β → Prop} {f : α → α → Bool} {g : β → β → Bool}
    (hfg : ∀ a b a' b', r a b → r a' b' → f a a' = g b b') {xs : List α} {ys : List β} {xs' : List α}
    {ys' : List β} (h : Forall2 r xs ys) (h' : Forall2 r xs' ys') : bagBeq f xs xs' = bagBeq g ys ys' := by
  simp only [bagBeq, forall2_length h, forall2_length h']
  congr 1
  exact forall2_all_eq (fun x y hxy => by
    rw [countBy_forall2 hfg hxy h, countBy_forall2 hfg hxy h']) h

theorem bagBeq_multi {r : α → β → Prop} {f : α → α → Bool} {g : β → β → Bool}
    (hfg : ∀ a b a' b', r a b → r a' b' → f a a' = g b b') {xs : List α} {ys : List β} {xs' : List α}
    {ys' : List β} : Multi r xs ys → Multi r xs' ys' → bagBeq f xs xs' = bagBeq g ys ys'
  | ⟨_, h, hz⟩, ⟨_, h', hz'⟩ => (bagBeq_forall2 hfg h h').trans (bagBeq_perm g hz hz')

theorem lookupBy_forall2 {rk : κ → κ' → Prop} {rv : ν → ν' → Prop} {fk : κ → κ → Bool} {gk : κ' → κ' → Bool}
    (hk : ∀ a b a' b', rk a b → rk a' b' → fk a a' = gk b b') {k : κ} {k' : κ'} (hkk : rk k k') :
    {l : List (κ × ν)} → {l' : List (κ' × ν')} → Forall2 (fun e e' => rk e.1 e'.1 ∧ rv e.2 e'.2) l l' →
    Option.Rel rv (lookupBy fk k l) (lookupBy gk k' l')
  | [], [], _ => .none
  | (a, v) :: _, (b, w) :: _, ⟨⟨ha, hv⟩, h⟩ => by
    simp only [lookupBy, hk _ _ _ _ hkk ha]
    split
    · exact .some hv
    · exact lookupBy_forall2 hk hkk h
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem lookupBy_eq_find {fk : κ → κ → Bool} {k : κ} :
    (l : List (κ × ν)) → lookupBy fk k l = (l.find? fun e => fk k e.1).map (·.2)
  | [] => rfl
  | (a, v) :: l => by
    simp only [lookupBy, List.find?_cons]
    split <;> simp_all [lookupBy_eq_find l]

theorem pairwise_eq_of {α : Type} {P : α → α → Prop} :
    {l : List α} → l.Pairwise P → ∀ {a b}, a ∈ l → b ∈ l → ¬P a b → ¬P b a → a = b
  | [], _, _, _, ha, _, _, _ => nomatch ha
  | _ :: _, h, _, _, ha, hb, hab, hba => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with ea | ta <;> rcases List.mem_cons.1 hb with eb | tb
    · rw [ea, eb]
    · subst ea; exact absurd (h.1 _ tb) hab
    · subst eb; exact absurd (h.1 _ ta) hba
    · exact pairwise_eq_of h.2 ta tb hab hba

theorem lookupBy_perm {fk : κ → κ → Bool} (hsym : ∀ a b, fk a b = true → fk b a = true)
    (htr : ∀ a b c, fk a b = true → fk b c = true → fk a c = true) {l l' : List (κ × ν)} (hu : KeysUnique fk l)
    (hp : l.Perm l') (k : κ) : lookupBy fk k l = lookupBy fk k l' := by
  rw [lookupBy_eq_find, lookupBy_eq_find, find?_perm_unique hp]
  intro a ha b hb hka hkb
  have hab : fk a.1 b.1 = true := htr _ _ _ (hsym _ _ hka) hkb
  exact pairwise_eq_of hu ha hb (fun h => by rw [h.1] at hab; cases hab)
    (fun h => by rw [h.2] at hab; cases hab)

theorem keysUnique_perm {fk : κ → κ → Bool} {l l' : List (κ × ν)} (hp : l.Perm l') (hu : KeysUnique fk l) :
    KeysUnique fk l' :=
  hu.perm hp fun h => ⟨h.2, h.1⟩

theorem tableBeq_forall2 {rk : κ → κ' → Prop} {rv : ν → ν' → Prop} {fk : κ → κ → Bool} {gk : κ' → κ' → Bool}
    {fv : ν → ν → Bool} {gv : ν' → ν' → Bool} (hk : ∀ a b a' b', rk a b → rk a' b' → fk a a' = gk b b')
    (hv : ∀ a b a' b', rv a b → rv a' b' → fv a a' = gv b b') {xs ys : List (κ × ν)} {xs' ys' : List (κ' × ν')}
    (h : Forall2 (fun e e' => rk e.1 e'.1 ∧ rv e.2 e'.2) xs xs')
    (h' : Forall2 (fun e e' => rk e.1 e'.1 ∧ rv e.2 e'.2) ys ys') : tableBeq fk fv xs ys = tableBeq gk gv xs' ys' := by
  simp only [tableBeq, forall2_length h, forall2_length h']
  congr 1
  refine forall2_all_eq (fun ⟨a, v⟩ ⟨b, w⟩ ⟨hab, hvw⟩ => ?_) h
  have := lookupBy_forall2 (rv := rv) hk hab h'
  revert this
  cases lookupBy fk a ys <;> cases lookupBy gk b ys' <;> intro hr <;> cases hr
  · rfl
  · exact hv _ _ _ _ hvw (by assumption)

theorem tableBeq_perm {fk : κ → κ → Bool} (fv : ν → ν → Bool) (hsym : ∀ a b, fk a b = true → fk b a = true)
    (htr : ∀ a b c, fk a b = true → fk b c = true → fk a c = true) {xs xs' ys ys' : List (κ × ν)} (hx : xs.Perm xs')
    (hy : ys.Perm ys') (hu : KeysUnique fk ys) : tableBeq fk fv xs ys = tableBeq fk fv xs' ys' := by
  simp only [tableBeq, hx.length_eq, hy.length_eq, lookupBy_perm hsym htr hu hy, hx.all_eq]

end Deq

theorem Ty.rel0_deq {R : ValRen} : (t : Ty) → t.comparable T = true → {x y x' y' : t.den0 T} → Ty.rel0 R t x y →
    Ty.rel0 R t x' y' → t.deq0 x x' = t.deq0 y y'
  | .int, _, _, _, _, _, h, h' | .str, _, _, _, _, _, h, h' | .span, _, _, _, _, _, h, h' => by
    simp only [Ty.rel0, Ty.relWith] at h h'
    show (_ == _) = (_ == _)
    rw [h, h']
  | .bool, _, _, _, _, _, h, h' => by simp only [Ty.rel0, Ty.relWith] at h h'; show (_ == _) = (_ == _); rw [h, h']
  | .point _, _, _, _, _, _, h, h' => by simp only [Ty.rel0, Ty.relWith] at h h'; exact ValRen.point_beq h h'
  | .param _, _, _, _, _, _, _, _ => rfl
  | .id, _, _, _, _, _, h, h' => by
    simp only [Ty.rel0, Ty.relWith] at h h'; exact decide_eq_decide.2 (IdV.rel_eq h h')
  | .list t, hc, x, y, x', y', h, h' => by
    simp only [Ty.rel0, Ty.relWith] at h h'
    simp only [Ty.comparable_list] at hc
    exact show listBeq (Ty.deq0 t) x x' = listBeq (Ty.deq0 t) y y' from
      listBeq_forall2 (r := Ty.rel0 R t) (fun _ _ _ _ => Ty.rel0_deq t hc) h h'
  | .bag t, hc, x, y, x', y', h, h' => by
    simp only [Ty.rel0, Ty.relWith] at h h'
    simp only [Ty.comparable_bag] at hc
    exact show bagBeq (Ty.deq0 t) x x' = bagBeq (Ty.deq0 t) y y' from
      bagBeq_multi (r := Ty.rel0 R t) (fun _ _ _ _ => Ty.rel0_deq t hc) h h'
  | .tuple ts, hc, _, _, _, _, h, h' => by
    simp only [Ty.rel0, Ty.relWith] at h h'
    exact Dens.beq_rel2 (fun t m _ _ _ _ => Ty.rel0_deq t (Ty.comparables_iff.1 hc t m)) h h'
  | .adt i args, hc, x, y, x', y', h, h' => by
    have ho := Ty.comparable_adt_iff.1 hc
    simp only [Ty.rel0, Ty.relWith] at h h'
    show (Ty.semWith Dsl.base T (.adt i args)).2 x x' = (Ty.semWith Dsl.base T (.adt i args)).2 y y'
    rw [Adt.beq_toAlts, Adt.beq_toAlts]
    exact Alts.beq_rel2 (fun _ _ _ _ _ hr hr' =>
      Dens.beq_rel2 (fun t m _ _ _ _ => Ty.rel0_deq t (ho _ (List.get_mem _ _) t m)) hr hr') h h'
  | .table k v, hc, x, y, x', y', h, h' => by
    simp only [Ty.rel0, Ty.relWith] at h h'
    obtain ⟨zs, h, hz⟩ := h
    obtain ⟨zs', h', hz'⟩ := h'
    simp only [Ty.comparable_table, Bool.and_eq_true] at hc
    show tableBeq (Ty.deq0 k) (Ty.deq0 v) x.1 x'.1 = tableBeq (Ty.deq0 k) (Ty.deq0 v) y.1 y'.1
    rw [tableBeq_forall2 (fk := Ty.deq0 k) (gk := Ty.deq0 k) (fv := Ty.deq0 v) (gv := Ty.deq0 v)
      (fun _ _ _ _ => Ty.rel0_deq k hc.1) (fun _ _ _ _ => Ty.rel0_deq v hc.2) h h']
    exact tableBeq_perm (fk := Ty.deq0 k) _ (fun _ _ => Ty.deq0_symm hc.1) (fun _ _ _ => Ty.deq0_trans hc.1) hz hz'
      (keysUnique_perm hz'.symm y'.2)
  | .dsl k _, hc, x, y, x', y', h, h' => by
    cases k <;> simp at hc
    simp only [Ty.rel0, Ty.relWith, Dsl.rel0] at h h'
    revert x y x' y'
    show ∀ x y x' y' : Nat, R.rel x y → R.rel x' y' → (x == x') = (y == y')
    intro x y x' y' h h'
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact ⟨fun e => R.func h (e ▸ h'), fun e => R.inj h (e ▸ h')⟩
  | .fn .., hc, _, _, _, _, _, _ => by simp at hc
termination_by t => t.size T

/-- Kept functions written at one site whose captured values relate, as Erlang compares two funs: by their code and
their environment. -/
def Fun.Rel (R : ValRen) {t : Ty} (f g : Fun T t) : Prop :=
  ∃ env', g = { f with env := env' } ∧ Ty.rel0 R (.tuple f.Γ) f.env env'

inductive WireVal.Rel (R : ValRen) : WireVal T → WireVal T → Prop
  | mk {t : Ty} {x y : t.den0 T} : Ty.rel0 R t x y → WireVal.Rel R ⟨t, x⟩ ⟨t, y⟩

inductive Requester.Rel (R : ValRen) : Requester T → Requester T → Prop
  | machine (name : String) {k k' : WireVal T} : WireVal.Rel R k k' → Requester.Rel R (.machine name k) (.machine name k')
  | reaction (name : String) : Requester.Rel R (.reaction name) (.reaction name)

inductive Ensures.Rel (R : ValRen) {i o : Ty} : {j : Option Ty} → Ensures (Fun T) i o j → Ensures (Fun T) i o j → Prop
  | command {rejection : Ty} : Ensures.Rel R (.command (rejection := rejection)) .command
  | query {f g : Fun T (Ty.fn [i, o] .bool)} : Fun.Rel R f g → Ensures.Rel R (.query f) (.query g)

inductive ExternalRequestV.Rel (R : ValRen) {e : Ty} : ExternalRequestV T e → ExternalRequestV T e → Prop
  | mk (name : HandleName) (payload result : Ty) (rejection : Option Ty) {value value' : payload.den0 T}
      {holds holds' : Ensures (Fun T) payload result rejection}
      {onResponse onResponse' : Fun T (Ty.fn [responseTy result rejection] (.list e))}
      {h : payload.isStructureFree T = true} :
      Ty.rel0 R payload value value' → Ensures.Rel R holds holds' → Fun.Rel R onResponse onResponse' →
      ExternalRequestV.Rel R ⟨name, payload, result, rejection, value, holds, onResponse, h⟩
        ⟨name, payload, result, rejection, value', holds', onResponse', h⟩

inductive OwnRequestV.Rel (R : ValRen) {e : Ty} : OwnRequestV T e → OwnRequestV T e → Prop
  | command (name : HandleName) (payload rejection : Ty) {value value' : payload.den0 T}
      {onResponse onResponse' : Fun T (Ty.fn [Ty.result Ty.nil rejection] (.list e))} {h : payload.comparable T = true} :
      Ty.rel0 R payload value value' → Fun.Rel R onResponse onResponse' →
      OwnRequestV.Rel R (.command name payload rejection value onResponse h)
        (.command name payload rejection value' onResponse' h)
  | query (name : HandleName) (payload result : Ty) {value value' : payload.den0 T}
      {onResponse onResponse' : Fun T (Ty.fn [result] (.list e))} {h : payload.comparable T = true} :
      Ty.rel0 R payload value value' → Fun.Rel R onResponse onResponse' →
      OwnRequestV.Rel R (.query name payload result value onResponse h) (.query name payload result value' onResponse' h)

inductive RequestV.Rel (R : ValRen) {e : Ty} : RequestV T e → RequestV T e → Prop
  | external {x y : ExternalRequestV T e} : ExternalRequestV.Rel R x y → RequestV.Rel R (.external x) (.external y)
  | own {x y : OwnRequestV T e} : OwnRequestV.Rel R x y → RequestV.Rel R (.own x) (.own y)

theorem OwnRequestV.rel_iff {R : ValRen} {e : Ty} {x y : OwnRequestV T e} :
    OwnRequestV.Rel R x y ↔ RequestV.Rel R (.own x) (.own y) :=
  ⟨.own, fun h => by cases h; assumption⟩

section Self
variable (R : ValRen) {d e c : Ty}

def RuleV.Self {t : Ty} (rs : List (RuleV T t)) : Prop := ∀ x ∈ rs, Fun.Rel R x.holds x.holds

/-- Callers relate to themselves: an outside list by its values, the service itself trivially. -/
def Side.CallersSelf : (s : Side) → s.Callers T → Prop
  | .outside c, xs => Ty.rel0 R (.list c) xs.1 xs.1
  | .own, _ => True

structure CommandEntry.Self {s : Side} (x : CommandEntry T d e s) : Prop where
  callers : s.CallersSelf R x.callers
  validates : RuleV.Self R x.validates
  decide : Fun.Rel R x.decide x.decide
  ensures : RuleV.Self R x.ensures

structure QueryEntry.Self {s : Side} (x : QueryEntry T d s) : Prop where
  callers : s.CallersSelf R x.callers
  validates : RuleV.Self R x.validates
  resolve : Fun.Rel R x.resolve x.resolve

structure MachineV.Self (m : MachineV T d e) : Prop where
  instances : Fun.Rel R m.instances m.instances
  on : Fun.Rel R m.on m.on
  timer : ∀ t ∈ m.timers, Fun.Rel R t.due t.due
  initial : Ty.rel0 R m.state m.initial m.initial
  entry : Ty.rel0 R (.tuple m.entry.Γ) m.entry.env m.entry.env
  invariants : RuleV.Self R m.invariants

def ReactionV.Self (x : ReactionV T d e) : Prop := Ty.rel0 R (.tuple x.react.Γ) x.react.env x.react.env

structure DeadlineV.Self {N : Type} (x : DeadlineV T N d e) : Prop where
  after : Fun.Rel R x.after x.after
  then_ : Fun.Rel R x.then_ x.then_
  at_ : Fun.Rel R x.at_ x.at_

/-- A command's or query's parts each relate to themselves. An external's declarations ask nothing, an external query's
`holds` included: no step runs a declaration's `holds`. The `holds` a step reads is a pending request's, which the
request took from the query's handle value, and `Dsl.relV` relates that value's `holds` (its `.externalQuery` case),
which `ExternalRequestV.Rel` then keeps related in the pending entry. A declaration itself is read only for its name, owner and
types (`Declares`, `ExternalRequestV.ownerIn_rel`). -/
def DeclaredV.Self {d e c : Ty} : DeclaredV T d e c → Prop
  | .command x => x.Self R
  | .query x => x.Self R
  | .ownCommand x => x.Self R
  | .ownQuery x => x.Self R
  | .externalCommand .. | .externalQuery .. | .topic .. => True

structure ServiceOf.Self {Sub : Ty → Type} {N : Type} (sub : ∀ {e : Ty}, Sub e → SubscriptionDecl T e) (v : ServiceOf T Sub N) : Prop where
  initial : Ty.rel0 R v.data v.initial v.initial
  apply : Fun.Rel R v.apply v.apply
  subscriptions : ∀ s ∈ v.subscriptions, Fun.Rel R (sub s).wrap (sub s).wrap
  commands : ∀ x ∈ v.commands, x.Self R
  queries : ∀ x ∈ v.queries, x.Self R
  ownCommands : ∀ x ∈ v.ownCommands, x.Self R
  ownQueries : ∀ x ∈ v.ownQueries, x.Self R
  machines : ∀ m ∈ v.machines, m.Self R
  reactions : ∀ x ∈ v.reactions, x.Self R
  deadlines : ∀ x ∈ v.deadlines, x.Self R
  invariants : RuleV.Self R v.invariants

abbrev ServiceDecl.Self (v : ServiceDecl T) : Prop := ServiceOf.Self R (fun s => s) v

abbrev ServiceIn.Self {O N : Type} (v : ServiceIn T O N) : Prop := ServiceOf.Self R (·.toSubscriptionDecl) v.toServiceOf

end Self

def TimersV.Rel (R : ValRen) {k s d : Ty} (x y : Option (TimersV T k s d)) : Prop := x = y → ∀ t ∈ x, Fun.Rel R t.due t.due

/-- What structure values relate by. A command, query, machine or reaction is read by a step through its name, so
related ones have the same name; a structure value that is the same on both sides keeps parts related to themselves,
which is all a closed program's spec gives, since evaluating it relates it to itself. The other values a spec is built
from hold no name a step makes, so they relate trivially. -/
def Dsl.relV (R : ValRen) : (k : Dsl) → (a : List Ty) → ((Dsl.val T) k a).1 → ((Dsl.val T) k a).1 → Prop
  | .fresh, _, x, y => R.rel x y
  | .request, [_], x, y => RequestV.Rel R x y
  | .closure, [_], f, g => Fun.Rel R f g
  | .requestClosure, [.fn _ _], f, g => f = g → Ty.rel0 R (.tuple f.Γ) f.env f.env
  | .subscription, [_], x, y => x = y → Fun.Rel R x.wrap x.wrap
  | .spec, _, s, s' => s = s' → ∀ v ∈ (s : UnresolvedSpec T).services, v.Self R
  | .service, [_], v, w => v = w → v.1.Self R
  | .anyService, _, v, w => v = w → ServiceDecl.Self R v
  | .declared, [_, _, _], d, d' => d = d' → DeclaredV.Self R d
  | .command, [_, _, _, _, _], x, y => x.1.handle = y.1.handle ∧ (x = y → x.1.Self R)
  | .query, [_, _, _, _], x, y => x.1.handle = y.1.handle ∧ (x = y → x.1.Self R)
  | .ownCommand, [_, _, _, _], x, y => x.1.handle = y.1.handle ∧ (x = y → x.1.Self R)
  | .ownQuery, [_, _, _], x, y => x.1.handle = y.1.handle ∧ (x = y → x.1.Self R)
  | .machine, [_, _], x, y => x.name = y.name ∧ (x = y → x.Self R)
  | .timers, [_, _, _], x, y => TimersV.Rel R x y
  | .reaction, [_, _], x, y => x.name = y.name ∧ (x = y → ReactionV.Self R x)
  | .deadline, [_, _], x, y => x = y → x.Self R
  | .externalCommand, [_, _, _], x, y => x = y
  | .externalQuery, [_, _], x, y => x.1 = y.1 ∧ Fun.Rel R x.2 y.2
  | .topic, [_], x, y => x = y
  | .callers, [c], x, y => Ty.rel0 R (.list c) x.1 y.1
  | .rule, [_], x, y => x.name = y.name ∧ Fun.Rel R x.holds y.holds
  | _, _, _, _ => True

abbrev Ty.relV (R : ValRen) (t : Ty) : t.den T → t.den T → Prop := Ty.relWith (Dsl.val T) (Dsl.relV R) R t

abbrev Ty.relsV (R : ValRen) (ts : List Ty) : Ty.dens T ts → Ty.dens T ts → Prop := Ty.relsWith (Dsl.val T) (Dsl.relV R) R ts


section Up
variable {α β : Type} {r : α → α → Prop}

theorem forall2_map_iff {f : β → α} : {xs ys : List β} → (Forall2 r (xs.map f) (ys.map f) ↔ Forall2 (fun a b => r (f a) (f b)) xs ys)
  | [], [] => Iff.rfl
  | _ :: _, _ :: _ => and_congr Iff.rfl forall2_map_iff
  | [], _ :: _ | _ :: _, [] => Iff.rfl

theorem Multi.map_iff {f : β → α} {g : α → β} (hgf : ∀ a, f (g a) = a) (hfg : ∀ b, g (f b) = b) {xs ys : List β} :
    Multi r (xs.map f) (ys.map f) ↔ Multi (fun a b => r (f a) (f b)) xs ys := by
  constructor
  · rintro ⟨zs, h, hz⟩
    have ez : zs = (zs.map g).map f := by simp [Function.comp_def, hgf]
    refine ⟨zs.map g, ?_, ?_⟩
    · rw [ez, forall2_map_iff] at h; exact h
    · have := hz.map g
      simpa [Function.comp_def, hfg] using this
  · rintro ⟨zs, h, hz⟩
    exact ⟨zs.map f, forall2_map_iff.2 h, hz.map f⟩

end Up

theorem forall2_congr {α β : Type} {r r' : α → β → Prop} (h : ∀ a b, r a b ↔ r' a b) :
    {xs : List α} → {ys : List β} → (Forall2 r xs ys ↔ Forall2 r' xs ys)
  | [], [] => Iff.rfl
  | _ :: _, _ :: _ => and_congr (h _ _) (forall2_congr h)
  | [], _ :: _ | _ :: _, [] => Iff.rfl

theorem Multi.congr {α β : Type} {r r' : α → β → Prop} (h : ∀ a b, r a b ↔ r' a b) {xs : List α} {ys : List β} :
    Multi r xs ys ↔ Multi r' xs ys :=
  ⟨Multi.imp fun a b => (h a b).1, Multi.imp fun a b => (h a b).2⟩

/-- Relating tuples read by `Dsl.val` is relating them read by `Dsl.base`, when it is so value by value. -/
theorem Ty.rels2_up : {ts : List Ty} → {rV : (t : Ty) → t ∈ ts → t.den T → t.den T → Prop} →
    {r0 : (t : Ty) → t ∈ ts → t.den0 T → t.den0 T → Prop} →
    (∀ t m (ht : t.isStructureFree T = true) x y, rV t m (Ty.up t ht x) (Ty.up t ht y) ↔ r0 t m x y) →
    (h : (Ty.tuple ts).isStructureFree T = true) → (x y : (Ty.tuple ts).den0 T) →
    (Dens.Rel2 ts rV (Ty.up (.tuple ts) h x) (Ty.up (.tuple ts) h y) ↔ Dens.Rel2 ts r0 x y)
  | [], _, _, _, _, (), () => Iff.rfl
  | t :: ts, _, _, hr, h, x, y => by
    have h' := h
    simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Bool.and_eq_true] at h'
    have hts : (Ty.tuple ts).isStructureFree T = true := h'.2
    rw [Ty.up_tuple t ts h h'.1 hts x, Ty.up_tuple t ts h h'.1 hts y]
    exact and_congr (hr t _ h'.1 x.1 y.1) (Ty.rels2_up (fun t' m => hr t' (List.mem_cons_of_mem _ m)) hts x.2 y.2)

/-- Relating variants read by `Dsl.val` is relating them read by `Dsl.base`, when it is so variant by variant. -/
theorem Ty.relAlts2_up : {vs : List (Alt Ty)} →
    {rV : (v : Fin vs.length) → Ty.dens T (vs.get v).tys → Ty.dens T (vs.get v).tys → Prop} →
    {r0 : (v : Fin vs.length) → (Ty.semsWith Dsl.base T (vs.get v).tys).1 → (Ty.semsWith Dsl.base T (vs.get v).tys).1 → Prop} →
    (∀ v (hv : (Ty.tuple (vs.get v).tys).isStructureFree T = true) x y,
      rV v (Ty.up (.tuple _) hv x) (Ty.up (.tuple _) hv y) ↔ r0 v x y) →
    (h : Ty.isStructureFreess T vs = true) → (x y : (Ty.semAltsWith Dsl.base T vs).1) →
    (Alts.Rel2 rV (Ty.upAlts vs h x) (Ty.upAlts vs h y) ↔ Alts.Rel2 r0 x y)
  | [], _, _, _, _, x, _ => nomatch x
  | a :: vs, _, _, hr, h, x, y => by
    have h' := h
    simp only [Ty.isStructureFreess_cons, Bool.and_eq_true] at h'
    have ha : (Ty.tuple a.tys).isStructureFree T = true := h'.1
    match x, y with
    | .inl x, .inl y =>
      erw [Ty.upAlts_inl a vs h ha x, Ty.upAlts_inl a vs h ha y]; exact hr ⟨0, by simp⟩ ha x y
    | .inr x, .inr y =>
      erw [Ty.upAlts_inr a vs h h'.2 x, Ty.upAlts_inr a vs h h'.2 y]; exact Ty.relAlts2_up (fun v => hr v.succ) h'.2 x y
    | .inl x, .inr y => erw [Ty.upAlts_inl a vs h ha x, Ty.upAlts_inr a vs h h'.2 y]; exact Iff.rfl
    | .inr x, .inl y => erw [Ty.upAlts_inr a vs h h'.2 x, Ty.upAlts_inl a vs h ha y]; exact Iff.rfl

theorem Ty.relV_up {R : ValRen} : (t : Ty) → (h : t.isStructureFree T = true) → (x y : t.den0 T) →
    (Ty.relV (T := T) R t (Ty.up t h x) (Ty.up t h y) ↔ Ty.rel0 R t x y)
  | .int, _, _, _ | .str, _, _, _ | .point _, _, _, _ | .id, _, _, _ | .param _, _, _, _ | .span, _, _, _
  | .bool, _, _, _ => by simp only [Ty.relV, Ty.rel0, Ty.relWith] <;> exact Iff.rfl
  | .list t, h, xs, ys => by
    have ht : t.isStructureFree T = true := h
    simp only [Ty.relV, Ty.rel0, Ty.relWith]
    rw [Ty.up_list t h ht, Ty.up_list t h ht]
    exact forall2_map_iff.trans (forall2_congr (Ty.relV_up t ht))
  | .bag t, h, xs, ys => by
    have ht : t.isStructureFree T = true := h
    simp only [Ty.relV, Ty.rel0, Ty.relWith]
    rw [Ty.up_bag t h ht, Ty.up_bag t h ht]
    exact (Multi.map_iff (Ty.up_down t ht) (Ty.down_up t ht)).trans (Multi.congr (Ty.relV_up t ht))
  | .table k v, h, x, y => by
    have h' := h
    simp only [Ty.isStructureFree_table, Bool.and_eq_true] at h'
    have hk : k.isStructureFree T = true := h'.1
    have hv : v.isStructureFree T = true := h'.2
    simp only [Ty.relV, Ty.rel0, Ty.relWith]
    rw [Ty.up_table k v h hk hv, Ty.up_table k v h hk hv]
    refine (Multi.map_iff (g := fun p => (Ty.down k hk p.1, Ty.down v hv p.2))
      (fun p => by simp [Ty.up_down]) (fun p => by simp [Ty.down_up])).trans (Multi.congr fun _ _ => ?_)
    exact and_congr (Ty.relV_up k hk _ _) (Ty.relV_up v hv _ _)
  | .tuple ts, h, x, y => by
    simp only [Ty.relV, Ty.rel0, Ty.relWith]
    exact Ty.rels2_up (fun t _ ht x y => Ty.relV_up t ht x y) h x y
  | .adt i args, h, x, y => by
    simp only [Ty.relV, Ty.rel0, Ty.relWith]
    rw [Ty.up_adt i args h x, Ty.up_adt i args h y, Adt.toAlts_ofAlts, Adt.toAlts_ofAlts]
    exact Ty.relAlts2_up (fun _ hv x y => Ty.rels2_up (fun t _ ht x y => Ty.relV_up t ht x y) hv x y) _ _ _
  | .fn ps r, h, f, g => by
    have h' := h
    simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at h'
    have hps : (Ty.tuple ps).isStructureFree T = true := h'.1
    have hr : r.isStructureFree T = true := h'.2
    simp only [Ty.relV, Ty.rel0, Ty.relWith]
    constructor
    · intro H xs ys hxy
      have := H (Ty.up _ hps xs) (Ty.up _ hps ys)
        ((Ty.rels2_up (fun t _ ht x y => Ty.relV_up t ht x y) hps xs ys).2 hxy)
      erw [Ty.up_fn ps r h hps hr, Ty.up_fn ps r h hps hr] at this
      exact (Ty.relV_up r hr _ _).1 this
    · intro H xs ys hxy
      rw [← Ty.up_down _ hps xs, ← Ty.up_down _ hps ys] at hxy ⊢
      erw [Ty.up_fn ps r h hps hr, Ty.up_fn ps r h hps hr]
      exact (Ty.relV_up r hr _ _).2 (H _ _ ((Ty.rels2_up (fun t _ ht x y => Ty.relV_up t ht x y) hps _ _).1 hxy))
  | .dsl k _, h, _, _ => by
    have hk : k = .fresh := by simpa using h
    subst hk
    simp only [Ty.relV, Ty.rel0, Ty.relWith]
    exact Iff.rfl
termination_by t => t.size T

end Tazuna.Ir

