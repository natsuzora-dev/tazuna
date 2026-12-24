import Tazuna.Semantics.Eval
import Tazuna.Semantics.Order
import Tazuna.Semantics.Lists

namespace Tazuna.Ir

variable {T T' : TypeTable}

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
variable {D D' : Dsl → List Ty → Carrier} (RD : (k : Dsl) → (a : List Ty) → (D k a).1 → (D' k a).1 → Prop) (R : ValRen)

/-- Values of type `t` that are the same up to the renaming `R`, with bags and tables as multisets and structure
values related by `RD`. The two may be read in two programs, which then give each declared type met the same variants. -/
def Ty.relWith : (t : Ty) → (Ty.semWith D T t).1 → (Ty.semWith D' T' t).1 → Prop
  | .int, a, b | .span, a, b | .bool, a, b => a = b
  | .str, a, b => a = b
  | .list t, a, b => Forall2 (fun x y => Ty.relWith t x y) a b
  | .tuple ts, a, b => Dens.Rel2 ts (fun t _ x y => Ty.relWith t x y) a b
  | .fn ps r, f, g => ∀ xs ys, Dens.Rel2 ps (fun t _ x y => Ty.relWith t x y) xs ys → Ty.relWith r (f xs) (g ys)
  | .adt n args, a, b => ∃ h : TypeDecl.altsAt T' n args = TypeDecl.altsAt T n args,
    Alts.Rel2 (fun _ x y => Dens.Rel2 _ (fun t _ x y => Ty.relWith t x y) x y) (Adt.toAlts a)
      (cast (congrArg (fun vs => (Ty.semAltsWith D' T' vs).1) h) (Adt.toAlts b))
  | .param _, _, _ => True
  | .bag t, a, b => Multi (fun x y => Ty.relWith t x y) a b
  | .table k v, a, b => Multi (fun e e' => Ty.relWith k e.1 e'.1 ∧ Ty.relWith v e.2 e'.2) a.1 b.1
  | .point u, a, b => R.point u a b
  | .id, a, b => IdV.Rel R a b
  | .dsl k args, a, b => RD k args a b
termination_by t => t.size T

/-- Tuples related value by value. -/
abbrev Ty.relsWith (ts : List Ty) : (Ty.semsWith D T ts).1 → (Ty.semsWith D' T' ts).1 → Prop :=
  Dens.Rel2 ts fun t _ x y => Ty.relWith RD R t x y

end Relation

/-! One step of `Ty.relWith` per former: it is well-founded, so it unfolds only by its equations. Each lemma reads as
well for `Ty.rel0` and `Ty.relV`, which are `Ty.relWith` at one reader. -/
section RelStep
variable {D D' : Dsl → List Ty → Carrier} {RD : (k : Dsl) → (a : List Ty) → (D k a).1 → (D' k a).1 → Prop} {R : ValRen}

theorem Ty.relWith_int {a : (Ty.semWith D T .int).1} {b : (Ty.semWith D' T' .int).1} : Ty.relWith RD R .int a b ↔ a = b := by
  simp only [Ty.relWith]
theorem Ty.relWith_str {a : (Ty.semWith D T .str).1} {b : (Ty.semWith D' T' .str).1} : Ty.relWith RD R .str a b ↔ a = b := by
  simp only [Ty.relWith]
theorem Ty.relWith_span {a : (Ty.semWith D T .span).1} {b : (Ty.semWith D' T' .span).1} : Ty.relWith RD R .span a b ↔ a = b := by
  simp only [Ty.relWith]
theorem Ty.relWith_bool {a : (Ty.semWith D T .bool).1} {b : (Ty.semWith D' T' .bool).1} : Ty.relWith RD R .bool a b ↔ a = b := by
  simp only [Ty.relWith]
theorem Ty.relWith_point {u : TimeUnit} {a : (Ty.semWith D T (.point u)).1} {b : (Ty.semWith D' T' (.point u)).1} :
    Ty.relWith RD R (.point u) a b ↔ R.point u a b := by simp only [Ty.relWith]
theorem Ty.relWith_id {a : (Ty.semWith D T .id).1} {b : (Ty.semWith D' T' .id).1} : Ty.relWith RD R .id a b ↔ IdV.Rel R a b := by
  simp only [Ty.relWith]
theorem Ty.relWith_dsl {k : Dsl} {as : List Ty} {a : (Ty.semWith D T (.dsl k as)).1} {b : (Ty.semWith D' T' (.dsl k as)).1} :
    Ty.relWith RD R (.dsl k as) a b ↔ RD k as a b := by simp only [Ty.relWith]
theorem Ty.relWith_list {t : Ty} {a : (Ty.semWith D T (.list t)).1} {b : (Ty.semWith D' T' (.list t)).1} :
    Ty.relWith RD R (.list t) a b ↔ Forall2 (Ty.relWith RD R t) a b := by simp only [Ty.relWith]
theorem Ty.relWith_bag {t : Ty} {a : (Ty.semWith D T (.bag t)).1} {b : (Ty.semWith D' T' (.bag t)).1} :
    Ty.relWith RD R (.bag t) a b ↔ Multi (Ty.relWith RD R t) a b := by simp only [Ty.relWith]
theorem Ty.relWith_table {k v : Ty} {a : (Ty.semWith D T (.table k v)).1} {b : (Ty.semWith D' T' (.table k v)).1} :
    Ty.relWith RD R (.table k v) a b ↔
      Multi (fun e e' => Ty.relWith RD R k e.1 e'.1 ∧ Ty.relWith RD R v e.2 e'.2) a.1 b.1 := by
  simp only [Ty.relWith]
theorem Ty.relWith_tuple {ts : List Ty} {a : (Ty.semWith D T (.tuple ts)).1} {b : (Ty.semWith D' T' (.tuple ts)).1} :
    Ty.relWith RD R (.tuple ts) a b ↔ Ty.relsWith RD R ts a b := by simp only [Ty.relsWith, Ty.relWith]
theorem Ty.relWith_fn {ps : List Ty} {r : Ty} {f : (Ty.semWith D T (.fn ps r)).1} {g : (Ty.semWith D' T' (.fn ps r)).1} :
    Ty.relWith RD R (.fn ps r) f g ↔ ∀ xs ys, Ty.relsWith RD R ps xs ys → Ty.relWith RD R r (f xs) (g ys) := by
  simp only [Ty.relsWith, Ty.relWith]
theorem Ty.relWith_adt_of {n : TypeName} {args : List Ty} {vs : List (Alt Ty)} (h : TypeDecl.altsAt T n args = vs)
    (h' : TypeDecl.altsAt T' n args = vs) {a : (Ty.semWith D T (.adt n args)).1} {b : (Ty.semWith D' T' (.adt n args)).1} :
    Ty.relWith RD R (.adt n args) a b ↔
      Alts.Rel2 (fun _ x y => Ty.relsWith RD R _ x y) (cast (congrArg (fun vs => (Ty.semAltsWith D T vs).1) h) (Adt.toAlts a))
        (cast (congrArg (fun vs => (Ty.semAltsWith D' T' vs).1) h') (Adt.toAlts b)) := by
  subst h
  simp only [Ty.relsWith, Ty.relWith]
  exact ⟨fun ⟨_, hr⟩ => hr, fun hr => ⟨h', hr⟩⟩

/-- A type of the prelude has the same variants in every program. -/
theorem Ty.relWith_prelude {p : PreludeTy} {args : List Ty} {a : (Ty.semWith D T (.adt (.prelude p) args)).1}
    {b : (Ty.semWith D' T' (.adt (.prelude p) args)).1} :
    Ty.relWith RD R (.adt (.prelude p) args) a b ↔
      Alts.Rel2 (vs := p.decl.alts args) (fun _ x y => Ty.relsWith RD R _ x y) (Adt.toAlts a) (Adt.toAlts b) :=
  Ty.relWith_adt_of (T := T) (T' := T') (n := .prelude p) (vs := p.decl.alts args) rfl rfl

theorem Ty.relWith_adt {RD : (k : Dsl) → (a : List Ty) → (D k a).1 → (D' k a).1 → Prop} {n : TypeName} {args : List Ty}
    {a : (Ty.semWith D T (.adt n args)).1} {b : (Ty.semWith D' T (.adt n args)).1} :
    Ty.relWith RD R (.adt n args) a b ↔ Alts.Rel2 (fun _ x y => Ty.relsWith RD R _ x y) (Adt.toAlts a) (Adt.toAlts b) :=
  Ty.relWith_adt_of rfl rfl

end RelStep

def Dsl.rel0 (R : ValRen) : (k : Dsl) → (a : List Ty) → (Dsl.base k a).1 → (Dsl.base k a).1 → Prop
  | .fresh, _, x, y => R.rel x y
  | _, _, _, _ => True

abbrev Ty.rel0 (R : ValRen) (t : Ty) : t.den0 T → t.den0 T' → Prop := Ty.relWith (Dsl.rel0 R) R t

section Inverse
variable {D D' : Dsl → List Ty → Carrier} {RD : (k : Dsl) → (a : List Ty) → (D k a).1 → (D' k a).1 → Prop}
  {RD' : (k : Dsl) → (a : List Ty) → (D' k a).1 → (D k a).1 → Prop} {R : ValRen}

theorem forall2_swap_iff {α β : Type} {r : α → β → Prop} {r' : β → α → Prop} (h : ∀ a b, r a b ↔ r' b a) :
    {xs : List α} → {ys : List β} → (Forall2 r xs ys ↔ Forall2 r' ys xs)
  | [], [] => Iff.rfl
  | _ :: _, _ :: _ => and_congr (h _ _) (forall2_swap_iff h)
  | [], _ :: _ | _ :: _, [] => Iff.rfl

theorem Multi.swap_iff {α β : Type} {r : α → β → Prop} {r' : β → α → Prop} (h : ∀ a b, r a b ↔ r' b a)
    {xs : List α} {ys : List β} : Multi r xs ys ↔ Multi r' ys xs :=
  ⟨fun m => m.flip.imp fun b a h' => (h a b).1 h', fun m => m.flip.imp fun a b h' => (h a b).2 h'⟩

theorem Ty.relWith_inv (hRD : ∀ k a x y, RD k a x y ↔ RD' k a y x) : (t : Ty) → (x : (Ty.semWith D T t).1) →
    (y : (Ty.semWith D' T' t).1) →
    (Ty.relWith RD R t x y ↔ Ty.relWith RD' R.inv t y x)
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
  | .adt n args, x, y => by
    have step (h : TypeDecl.altsAt T' n args = TypeDecl.altsAt T n args) :=
      (Ty.relWith_adt_of (a := x) (b := y) (RD := RD) (R := R) rfl h).trans <|
        (Alts.rel2_swap (fun _ a b => Dens.rel2_swap (fun t _ a b => Ty.relWith_inv hRD t a b) a b) _ _).trans
          (Ty.relWith_adt_of (a := y) (b := x) (RD := RD') (R := R.inv) h rfl).symm
    constructor <;> intro hr
    · have hr' := hr
      rw [Ty.relWith] at hr'
      exact (step hr'.1).1 hr
    · have hr' := hr
      rw [Ty.relWith] at hr'
      exact (step hr'.1.symm).2 hr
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

theorem Ty.rel0_inv {R : ValRen} {t : Ty} {x : t.den0 T} {y : t.den0 T'} : Ty.rel0 R t x y ↔ Ty.rel0 R.inv t y x :=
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

theorem Ty.rel0_deq {R : ValRen} : (t : Ty) → t.comparable T = true → t.comparable T' = true → {x x' : t.den0 T} →
    {y y' : t.den0 T'} → Ty.rel0 R t x y → Ty.rel0 R t x' y' → t.deq0 x x' = t.deq0 y y'
  | .int, _, _, _, _, _, _, h, h' | .str, _, _, _, _, _, _, h, h' | .span, _, _, _, _, _, _, h, h' => by
    simp only [Ty.rel0, Ty.relWith] at h h'
    show (_ == _) = (_ == _)
    rw [h, h']
  | .bool, _, _, _, _, _, _, h, h' => by simp only [Ty.rel0, Ty.relWith] at h h'; show (_ == _) = (_ == _); rw [h, h']
  | .point _, _, _, _, _, _, _, h, h' => by simp only [Ty.rel0, Ty.relWith] at h h'; exact ValRen.point_beq h h'
  | .param _, _, _, _, _, _, _, _, _ => rfl
  | .id, _, _, _, _, _, _, h, h' => by
    simp only [Ty.rel0, Ty.relWith] at h h'; exact decide_eq_decide.2 (IdV.rel_eq h h')
  | .list t, hc, hc', x, x', y, y', h, h' => by
    simp only [Ty.rel0, Ty.relWith] at h h'
    simp only [Ty.comparable_list] at hc hc'
    exact show listBeq (Ty.deq0 t) x x' = listBeq (Ty.deq0 t) y y' from
      listBeq_forall2 (r := Ty.rel0 R t) (fun _ _ _ _ => Ty.rel0_deq t hc hc') h h'
  | .bag t, hc, hc', x, x', y, y', h, h' => by
    simp only [Ty.rel0, Ty.relWith] at h h'
    simp only [Ty.comparable_bag] at hc hc'
    exact show bagBeq (Ty.deq0 t) x x' = bagBeq (Ty.deq0 t) y y' from
      bagBeq_multi (r := Ty.rel0 R t) (fun _ _ _ _ => Ty.rel0_deq t hc hc') h h'
  | .tuple ts, hc, hc', _, _, _, _, h, h' => by
    simp only [Ty.rel0, Ty.relWith] at h h'
    exact Dens.beq_rel2 (fun t m _ _ _ _ => Ty.rel0_deq t (Ty.comparables_iff.1 hc t m) (Ty.comparables_iff.1 hc' t m)) h h'
  | .adt i args, hc, hc', x, x', y, y', h, h' => by
    have ho := Ty.comparable_adt_iff.1 hc
    have ho' := Ty.comparable_adt_iff.1 hc'
    simp only [Ty.rel0, Ty.relWith] at h h'
    show (Ty.semWith Dsl.base T (.adt i args)).2 x x' = (Ty.semWith Dsl.base T' (.adt i args)).2 y y'
    rw [Adt.beq_toAlts, Adt.beq_toAlts]
    obtain ⟨e, h⟩ := h
    obtain ⟨_, h'⟩ := h'
    rw [Alts.beq_cast e]
    exact Alts.beq_rel2 (fun _ _ _ _ _ hr hr' => Dens.beq_rel2 (fun t m _ _ _ _ =>
      Ty.rel0_deq t (ho _ (List.get_mem _ _) t m) (ho' _ (by rw [e]; exact List.get_mem _ _) t m)) hr hr') h h'
  | .table k v, hc, hc', x, x', y, y', h, h' => by
    simp only [Ty.rel0, Ty.relWith] at h h'
    obtain ⟨zs, h, hz⟩ := h
    obtain ⟨zs', h', hz'⟩ := h'
    simp only [Ty.comparable_table, Bool.and_eq_true] at hc hc'
    show tableBeq (Ty.deq0 k) (Ty.deq0 v) x.1 x'.1 = tableBeq (Ty.deq0 k) (Ty.deq0 v) y.1 y'.1
    rw [tableBeq_forall2 (fk := Ty.deq0 k) (gk := Ty.deq0 k) (fv := Ty.deq0 v) (gv := Ty.deq0 v)
      (fun _ _ _ _ => Ty.rel0_deq k hc.1 hc'.1) (fun _ _ _ _ => Ty.rel0_deq v hc.2 hc'.2) h h']
    exact tableBeq_perm (fk := Ty.deq0 k) _ (fun _ _ => Ty.deq0_symm hc'.1) (fun _ _ _ => Ty.deq0_trans hc'.1) hz hz'
      (keysUnique_perm hz'.symm y'.2)
  | .dsl k _, hc, _, x, x', y, y', h, h' => by
    cases k <;> simp at hc
    simp only [Ty.rel0, Ty.relWith, Dsl.rel0] at h h'
    revert x x' y y'
    show ∀ x x' y y' : Nat, R.rel x y → R.rel x' y' → (x == x') = (y == y')
    intro x x' y y' h h'
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact ⟨fun e => R.func h (e ▸ h'), fun e => R.inj h (e ▸ h')⟩
  | .fn .., hc, _, _, _, _, _, _, _ => by simp at hc
termination_by t => t.size T

section
variable {T T' : Signatures}

/-- Functions written at one site whose captured values relate, as Erlang compares two funs: by their code and their
environment. A site is the same in two programs where its name is. -/
inductive Closure.Rel (R : ValRen) {t : Ty} : Closure T t → Closure T' t → Prop
  | mk {Γ : List Ty} {s : T.Site Γ t} {s' : T'.Site Γ t} {env : (Ty.tuple Γ).den0 T} {env' : (Ty.tuple Γ).den0 T'} :
      s.name = s'.name → Ty.rel0 R (.tuple Γ) env env' → Closure.Rel R ⟨Γ, s, env⟩ ⟨Γ, s', env'⟩

abbrev Fun.Rel (R : ValRen) {t : Ty} (f : Fun T t) (g : Fun T' t) : Prop := Closure.Rel R f.toClosure g.toClosure

theorem Fun.rel_iff {R : ValRen} {t : Ty} {f g : Fun T t} :
    Fun.Rel R f g ↔ ∃ env', g = { f with env := env' } ∧ Ty.rel0 R (.tuple f.Γ) f.env env' := by
  obtain ⟨⟨Γ, ⟨n, hn⟩, env⟩, ht⟩ := f
  obtain ⟨⟨Γ', ⟨n', hn'⟩, env'⟩, ht'⟩ := g
  constructor
  · intro h
    cases h with
    | mk hs he => cases hs; exact ⟨_, rfl, he⟩
  · rintro ⟨env'', h, he⟩
    cases h
    exact .mk rfl he

/-- Values with their types: of one type, and related. -/
inductive WireVal.Rel (R : ValRen) : WireVal T → WireVal T' → Prop
  | mk {t : Ty} {x : t.den0 T} {y : t.den0 T'} : Ty.rel0 R t x y → WireVal.Rel R ⟨t, x⟩ ⟨t, y⟩

theorem WireVal.rel_iff {R : ValRen} {t : Ty} {x : t.den0 T} {y : t.den0 T'} : WireVal.Rel R ⟨t, x⟩ ⟨t, y⟩ ↔ Ty.rel0 R t x y :=
  ⟨fun h => by cases h; assumption, .mk⟩

inductive Requester.Rel (R : ValRen) : Requester T → Requester T' → Prop
  | machine (name : String) {k : WireVal T} {k' : WireVal T'} : WireVal.Rel R k k' →
      Requester.Rel R (.machine name k) (.machine name k')
  | reaction (name : String) : Requester.Rel R (.reaction name) (.reaction name)

inductive Ensures.Rel (R : ValRen) {i o : Ty} : {j : Option Ty} → Ensures (Fun T) i o j → Ensures (Fun T') i o j → Prop
  | command {rejection : Ty} : Ensures.Rel R (.command (rejection := rejection)) .command
  | query {f : Fun T (Ty.fn [i, o] .bool)} {g : Fun T' (Ty.fn [i, o] .bool)} : Fun.Rel R f g → Ensures.Rel R (.query f) (.query g)

inductive ExternalRequestV.Rel (R : ValRen) {e : Ty} : ExternalRequestV T e → ExternalRequestV T' e → Prop
  | mk (name : HandleName) (payload result : Ty) (rejection : Option Ty) {value : payload.den0 T} {value' : payload.den0 T'}
      {holds : Ensures (Fun T) payload result rejection} {holds' : Ensures (Fun T') payload result rejection}
      {onResponse : Fun T (Ty.fn [responseTy result rejection] (.list e))}
      {onResponse' : Fun T' (Ty.fn [responseTy result rejection] (.list e))}
      {h : payload.isStructureFree T = true} {h' : payload.isStructureFree T' = true} :
      Ty.rel0 R payload value value' → Ensures.Rel R holds holds' → Fun.Rel R onResponse onResponse' →
      ExternalRequestV.Rel R ⟨name, payload, result, rejection, value, holds, onResponse, h⟩
        ⟨name, payload, result, rejection, value', holds', onResponse', h'⟩

inductive OwnRequestV.Rel (R : ValRen) {e : Ty} : OwnRequestV T e → OwnRequestV T' e → Prop
  | command (name : HandleName) (payload rejection : Ty) {value : payload.den0 T} {value' : payload.den0 T'}
      {onResponse : Fun T (Ty.fn [Ty.result Ty.nil rejection] (.list e))}
      {onResponse' : Fun T' (Ty.fn [Ty.result Ty.nil rejection] (.list e))}
      {h : payload.comparable T = true} {h' : payload.comparable T' = true} :
      Ty.rel0 R payload value value' → Fun.Rel R onResponse onResponse' →
      OwnRequestV.Rel R (.command name payload rejection value onResponse h)
        (.command name payload rejection value' onResponse' h')
  | query (name : HandleName) (payload result : Ty) {value : payload.den0 T} {value' : payload.den0 T'}
      {onResponse : Fun T (Ty.fn [result] (.list e))} {onResponse' : Fun T' (Ty.fn [result] (.list e))}
      {h : payload.comparable T = true} {h' : payload.comparable T' = true} :
      Ty.rel0 R payload value value' → Fun.Rel R onResponse onResponse' →
      OwnRequestV.Rel R (.query name payload result value onResponse h) (.query name payload result value' onResponse' h')

inductive RequestV.Rel (R : ValRen) {e : Ty} : RequestV T e → RequestV T' e → Prop
  | external {x : ExternalRequestV T e} {y : ExternalRequestV T' e} : ExternalRequestV.Rel R x y →
      RequestV.Rel R (.external x) (.external y)
  | own {x : OwnRequestV T e} {y : OwnRequestV T' e} : OwnRequestV.Rel R x y → RequestV.Rel R (.own x) (.own y)

theorem OwnRequestV.rel_iff {R : ValRen} {e : Ty} {x : OwnRequestV T e} {y : OwnRequestV T' e} :
    OwnRequestV.Rel R x y ↔ RequestV.Rel R (.own x) (.own y) :=
  ⟨.own, fun h => by cases h; assumption⟩

/-! Two services' parts that relate have the same names and types and related functions. The constructs their findings
name may differ. -/
section Parts
variable (R : ValRen) {d e c : Ty}

structure RuleV.Rel {t : Ty} (x : RuleV T t) (y : RuleV T' t) : Prop where
  name : x.name = y.name
  holds : Fun.Rel R x.holds y.holds

/-- Outside callers relate by their values, the service itself trivially. -/
def Side.CallersRel {T T' : TypeTable} : (s : Side) → s.Callers T → s.Callers T' → Prop
  | .outside c, xs, ys => Ty.rel0 R (.list c) xs.1 ys.1
  | .own, _, _ => True

inductive CommandEntry.Rel {s : Side} : CommandEntry T d e s → CommandEntry T' d e s → Prop
  | mk {handle : HandleName} {payload rejection : Ty} {callers : s.Callers T} {callers' : s.Callers T'}
      {validates : List (RuleV T payload)} {validates' : List (RuleV T' payload)}
      {decide : Fun T (Ty.fn [s.commandContext d payload] (Ty.result (.list e) rejection))}
      {decide' : Fun T' (Ty.fn [s.commandContext d payload] (Ty.result (.list e) rejection))}
      {ens : List (RuleV T (s.after d payload))} {ens' : List (RuleV T' (s.after d payload))} {ref ref' : NodeRef} :
      s.CallersRel R callers callers' → Forall2 (RuleV.Rel R) validates validates' → Fun.Rel R decide decide' →
      Forall2 (RuleV.Rel R) ens ens' →
      CommandEntry.Rel ⟨handle, payload, rejection, callers, validates, decide, ens, ref⟩
        ⟨handle, payload, rejection, callers', validates', decide', ens', ref'⟩

inductive QueryEntry.Rel {s : Side} : QueryEntry T d s → QueryEntry T' d s → Prop
  | mk {handle : HandleName} {payload result : Ty} {callers : s.Callers T} {callers' : s.Callers T'}
      {validates : List (RuleV T payload)} {validates' : List (RuleV T' payload)}
      {resolve : Fun T (Ty.fn [s.queryContext d payload] result)}
      {resolve' : Fun T' (Ty.fn [s.queryContext d payload] result)} {ref ref' : NodeRef} :
      s.CallersRel R callers callers' → Forall2 (RuleV.Rel R) validates validates' → Fun.Rel R resolve resolve' →
      QueryEntry.Rel ⟨handle, payload, result, callers, validates, resolve, ref⟩
        ⟨handle, payload, result, callers', validates', resolve', ref'⟩

inductive LatenessV.Rel : LatenessV → LatenessV → Prop
  | lateByAtMost {bound : Int} {ref ref' : NodeRef} : LatenessV.Rel (.lateByAtMost bound ref) (.lateByAtMost bound ref')
  | unbounded : LatenessV.Rel .unbounded .unbounded

inductive TimersV.Rel {k s : Ty} : TimersV T k s d → TimersV T' k s d → Prop
  | mk {due : Fun T (Ty.fn [Ty.timerContext d k s] (Ty.option (Ty.timer s)))}
      {due' : Fun T' (Ty.fn [Ty.timerContext d k s] (Ty.option (Ty.timer s)))} {lateness lateness' : LatenessV} :
      Fun.Rel R due due' → LatenessV.Rel lateness lateness' → TimersV.Rel ⟨due, lateness⟩ ⟨due', lateness'⟩

structure MachineBody.Rel {μ : MachineTys} (m : MachineBody T d e μ) (m' : MachineBody T' d e μ) : Prop where
  name : m.name = m'.name
  instances : Fun.Rel R m.instances m'.instances
  initial : Ty.rel0 R μ.state m.initial m'.initial
  on : Fun.Rel R m.on m'.on
  timers : Option.Rel (TimersV.Rel R) m.timers m'.timers
  entry : Closure.Rel R m.entry.toClosure m'.entry.toClosure
  invariants : Forall2 (RuleV.Rel R) m.invariants m'.invariants

inductive MachineV.Rel : MachineV T d e → MachineV T' d e → Prop
  | mk {μ : MachineTys} {m : MachineBody T d e μ} {m' : MachineBody T' d e μ} : m.Rel R m' → MachineV.Rel ⟨μ, m⟩ ⟨μ, m'⟩

theorem MachineV.rel_iff {μ : MachineTys} {m : MachineBody T d e μ} {m' : MachineBody T' d e μ} :
    MachineV.Rel R ⟨μ, m⟩ ⟨μ, m'⟩ ↔ m.Rel R m' :=
  ⟨fun h => by cases h; assumption, .mk⟩

structure ReactionV.Rel (x : ReactionV T d e) (y : ReactionV T' d e) : Prop where
  name : x.name = y.name
  react : Closure.Rel R x.react.toClosure y.react.toClosure

structure DeadlineV.Rel {N : Type} (x : DeadlineV T N d e) (y : DeadlineV T' N d e) : Prop where
  name : x.name = y.name
  after : Fun.Rel R x.after y.after
  then_ : Fun.Rel R x.then_ y.then_
  within : x.within = y.within
  at_ : Fun.Rel R x.at_ y.at_

/-- An external query's `holds` is not asked about: no step runs a declaration's. The `holds` a step reads is a pending
request's, which the request took from the query's handle value (`Dsl.relV`). -/
inductive DeclaredV.Rel : DeclaredV T d e c → DeclaredV T' d e c → Prop
  | command {x : CommandV T d e c} {y : CommandV T' d e c} : x.Rel R y → DeclaredV.Rel (.command x) (.command y)
  | query {x : QueryV T d c} {y : QueryV T' d c} : x.Rel R y → DeclaredV.Rel (.query x) (.query y)
  | ownCommand {x : OwnCommandV T d e} {y : OwnCommandV T' d e} : x.Rel R y → DeclaredV.Rel (.ownCommand x) (.ownCommand y)
  | ownQuery {x : OwnQueryV T d} {y : OwnQueryV T' d} : x.Rel R y → DeclaredV.Rel (.ownQuery x) (.ownQuery y)
  | externalCommand {handle : HandleName} {payload result rejection : Ty} {ref ref' : NodeRef} :
      DeclaredV.Rel (.externalCommand handle payload result rejection ref) (.externalCommand handle payload result rejection ref')
  | externalQuery {handle : HandleName} {payload result : Ty} {holds : Fun T (Ty.fn [payload, result] .bool)}
      {holds' : Fun T' (Ty.fn [payload, result] .bool)} {ref ref' : NodeRef} :
      DeclaredV.Rel (.externalQuery handle payload result holds ref) (.externalQuery handle payload result holds' ref')
  | topic {handle : HandleName} {event : Ty} {ref ref' : NodeRef} : DeclaredV.Rel (.topic handle event ref) (.topic handle event ref')

inductive SubscriptionDecl.Rel : SubscriptionDecl T e → SubscriptionDecl T' e → Prop
  | mk {handle : HandleName} {event : Ty} {wrap : Fun T (Ty.fn [event] e)} {wrap' : Fun T' (Ty.fn [event] e)} {ref ref' : NodeRef} :
      Fun.Rel R wrap wrap' → SubscriptionDecl.Rel ⟨handle, event, wrap, ref⟩ ⟨handle, event, wrap', ref'⟩

structure ServiceBody.Rel {Sub Sub' : Ty → Type} {N : Type} (S : (e : Ty) → Sub e → Sub' e → Prop) {τ : ServiceTys}
    (v : ServiceBody T Sub N τ) (w : ServiceBody T' Sub' N τ) : Prop where
  name : v.name = w.name
  initial : Ty.rel0 R τ.data v.initial w.initial
  apply : Fun.Rel R v.apply w.apply
  declarations : Forall2 (DeclaredV.Rel R) v.declarations w.declarations
  subscriptions : Forall2 (S τ.event) v.subscriptions w.subscriptions
  machines : Forall2 (MachineV.Rel R) v.machines w.machines
  reactions : Forall2 (ReactionV.Rel R) v.reactions w.reactions
  invariants : Forall2 (RuleV.Rel R) v.invariants w.invariants
  deadlines : Forall2 (DeadlineV.Rel R) v.deadlines w.deadlines
  cascadeLimit : v.cascadeLimit = w.cascadeLimit

inductive ServiceOf.Rel {Sub Sub' : Ty → Type} {N : Type} (S : (e : Ty) → Sub e → Sub' e → Prop) :
    ServiceOf T Sub N → ServiceOf T' Sub' N → Prop
  | mk {τ : ServiceTys} {v : ServiceBody T Sub N τ} {w : ServiceBody T' Sub' N τ} : v.Rel R S w → ServiceOf.Rel S ⟨τ, v⟩ ⟨τ, w⟩

theorem ServiceOf.rel_iff {Sub Sub' : Ty → Type} {N : Type} {S : (e : Ty) → Sub e → Sub' e → Prop} {τ : ServiceTys}
    {v : ServiceBody T Sub N τ} {w : ServiceBody T' Sub' N τ} : ServiceOf.Rel R S ⟨τ, v⟩ ⟨τ, w⟩ ↔ v.Rel R S w :=
  ⟨fun h => by cases h; assumption, .mk⟩

abbrev ServiceDecl.Rel (v : ServiceDecl T) (w : ServiceDecl T') : Prop := ServiceOf.Rel R (fun _ => SubscriptionDecl.Rel R) v w

theorem DeclaredV.rel_commands {ds : List (DeclaredV T d e c)} {ds' : List (DeclaredV T' d e c)} (h : Forall2 (DeclaredV.Rel R) ds ds') :
    Forall2 (CommandEntry.Rel R) (ds.filterMap DeclaredV.command?) (ds'.filterMap DeclaredV.command?) :=
  forall2_filterMap (fun _ _ h => by cases h <;> constructor; assumption) h

theorem DeclaredV.rel_queries {ds : List (DeclaredV T d e c)} {ds' : List (DeclaredV T' d e c)} (h : Forall2 (DeclaredV.Rel R) ds ds') :
    Forall2 (QueryEntry.Rel R) (ds.filterMap DeclaredV.query?) (ds'.filterMap DeclaredV.query?) :=
  forall2_filterMap (fun _ _ h => by cases h <;> constructor; assumption) h

theorem DeclaredV.rel_ownCommands {ds : List (DeclaredV T d e c)} {ds' : List (DeclaredV T' d e c)}
    (h : Forall2 (DeclaredV.Rel R) ds ds') :
    Forall2 (CommandEntry.Rel R) (ds.filterMap DeclaredV.ownCommand?) (ds'.filterMap DeclaredV.ownCommand?) :=
  forall2_filterMap (fun _ _ h => by cases h <;> constructor; assumption) h

theorem DeclaredV.rel_ownQueries {ds : List (DeclaredV T d e c)} {ds' : List (DeclaredV T' d e c)}
    (h : Forall2 (DeclaredV.Rel R) ds ds') :
    Forall2 (QueryEntry.Rel R) (ds.filterMap DeclaredV.ownQuery?) (ds'.filterMap DeclaredV.ownQuery?) :=
  forall2_filterMap (fun _ _ h => by cases h <;> constructor; assumption) h

/-- Each handler of the service is related to itself. -/
abbrev ServiceIn.Self {O N : Type} (v : ServiceIn T O N) : Prop :=
  v.toServiceBody.Rel R (fun _ x y => SubscriptionDecl.Rel R x.toSubscriptionDecl y.toSubscriptionDecl) v.toServiceBody

theorem CommandEntry.rel_self {s : Side} {x : CommandEntry T d e s} : x.Rel R x ↔ s.CallersRel R x.callers x.callers ∧
    Forall2 (RuleV.Rel R) x.validates x.validates ∧ Fun.Rel R x.decide x.decide ∧ Forall2 (RuleV.Rel R) x.ensures x.ensures :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩, fun ⟨h1, h2, h3, h4⟩ => .mk h1 h2 h3 h4⟩

theorem QueryEntry.rel_self {s : Side} {x : QueryEntry T d s} : x.Rel R x ↔ s.CallersRel R x.callers x.callers ∧
    Forall2 (RuleV.Rel R) x.validates x.validates ∧ Fun.Rel R x.resolve x.resolve :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›, ‹_›⟩, fun ⟨h1, h2, h3⟩ => .mk h1 h2 h3⟩

theorem SubscriptionDecl.rel_self {x : SubscriptionDecl T e} : x.Rel R x ↔ Fun.Rel R x.wrap x.wrap :=
  ⟨fun h => by cases h; assumption, .mk⟩

end Parts

/-- What structure values relate by: part by part, for what a spec is built from. Of an external only what a request takes from its
handle counts. The other values hold no function a step runs, so they relate trivially. -/
def Dsl.relV (R : ValRen) : (k : Dsl) → (a : List Ty) → ((Dsl.val T) k a).1 → ((Dsl.val T') k a).1 → Prop
  | .fresh, _, x, y => R.rel x y
  | .request, [_], x, y => RequestV.Rel R x y
  | .closure, [_], f, g => Fun.Rel R f g
  | .requestClosure, [.fn _ _], f, g => Closure.Rel R f.toClosure g.toClosure
  | .subscription, [_], x, y => SubscriptionDecl.Rel R x y
  | .spec, _, s, s' => Forall2 (ServiceDecl.Rel R) ((s : UnresolvedSpec T).services.map (·.decl))
      ((s' : UnresolvedSpec T').services.map (·.decl))
  | .service, [_], v, w => ServiceDecl.Rel R v.1 w.1
  | .anyService, _, v, w => ServiceDecl.Rel R v w
  | .declared, [_, _, _], d, d' => DeclaredV.Rel R d d'
  | .command, [_, _, _, _, _], x, y => x.1.Rel R y.1
  | .query, [_, _, _, _], x, y => x.1.Rel R y.1
  | .ownCommand, [_, _, _, _], x, y => x.1.Rel R y.1
  | .ownQuery, [_, _, _], x, y => x.1.Rel R y.1
  | .machine, [_, _], x, y => x.Rel R y
  | .timers, [_, _, _], x, y => Option.Rel (TimersV.Rel R) x y
  | .lateness, _, x, y => LatenessV.Rel x y
  | .reaction, [_, _], x, y => x.Rel R y
  | .deadline, [_, _], x, y => x.Rel R y
  | .externalCommand, [_, _, _], x, y => x = y
  | .externalQuery, [_, _], x, y => x.1 = y.1 ∧ Fun.Rel R x.2 y.2
  | .topic, [_], x, y => x = y
  | .callers, [c], x, y => Ty.rel0 R (.list c) x.1 y.1
  | .rule, [_], x, y => x.Rel R y
  | _, _, _, _ => True

abbrev Ty.relV (R : ValRen) (t : Ty) : t.den T → t.den T' → Prop := Ty.relWith (Dsl.relV R) R t

abbrev Ty.relsV (R : ValRen) (ts : List Ty) : Ty.dens T ts → Ty.dens T' ts → Prop := Ty.relsWith (Dsl.relV R) R ts


section Up
variable {α β α' β' : Type} {r : α → α' → Prop}

theorem forall2_map_iff {f : β → α} {f' : β' → α'} : {xs : List β} → {ys : List β'} →
    (Forall2 r (xs.map f) (ys.map f') ↔ Forall2 (fun a b => r (f a) (f' b)) xs ys)
  | [], [] => Iff.rfl
  | _ :: _, _ :: _ => and_congr Iff.rfl forall2_map_iff
  | [], _ :: _ | _ :: _, [] => Iff.rfl

theorem Multi.map_iff {f : β → α} {f' : β' → α'} {g' : α' → β'} (hfg : ∀ a, f' (g' a) = a) (hgf : ∀ b, g' (f' b) = b)
    {xs : List β} {ys : List β'} : Multi r (xs.map f) (ys.map f') ↔ Multi (fun a b => r (f a) (f' b)) xs ys := by
  constructor
  · rintro ⟨zs, h, hz⟩
    have ez : zs = (zs.map g').map f' := by simp [Function.comp_def, hfg]
    refine ⟨zs.map g', ?_, ?_⟩
    · rw [ez, forall2_map_iff] at h; exact h
    · have := hz.map g'
      simpa [Function.comp_def, hgf] using this
  · rintro ⟨zs, h, hz⟩
    exact ⟨zs.map f', forall2_map_iff.2 h, hz.map f'⟩

/-- Relating a list's images is relating the list by the relation at each image. -/
theorem Multi.map_left_iff {r : α → β' → Prop} {f : β → α} {xs : List β} {ys : List β'} : Multi r (xs.map f) ys ↔ Multi (fun a b => r (f a) b) xs ys :=
  exists_congr fun _ => and_congr forall2_map_left_iff Iff.rfl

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
theorem Ty.rels2_up : {ts : List Ty} → {rV : (t : Ty) → t ∈ ts → t.den T → t.den T' → Prop} →
    {r0 : (t : Ty) → t ∈ ts → t.den0 T → t.den0 T' → Prop} →
    (∀ t m (ht : t.isStructureFree T = true) (ht' : t.isStructureFree T' = true) x y,
      rV t m (Ty.up t ht x) (Ty.up t ht' y) ↔ r0 t m x y) →
    (h : (Ty.tuple ts).isStructureFree T = true) → (h' : (Ty.tuple ts).isStructureFree T' = true) →
    (x : (Ty.tuple ts).den0 T) → (y : (Ty.tuple ts).den0 T') →
    (Dens.Rel2 ts rV (Ty.up (.tuple ts) h x) (Ty.up (.tuple ts) h' y) ↔ Dens.Rel2 ts r0 x y)
  | [], _, _, _, _, _, (), () => Iff.rfl
  | t :: ts, _, _, hr, h, h', x, y => by
    have e := h
    have e' := h'
    simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Bool.and_eq_true] at e e'
    have hts : (Ty.tuple ts).isStructureFree T = true := e.2
    have hts' : (Ty.tuple ts).isStructureFree T' = true := e'.2
    rw [Ty.up_tuple t ts h e.1 hts x, Ty.up_tuple t ts h' e'.1 hts' y]
    exact and_congr (hr t _ e.1 e'.1 x.1 y.1) (Ty.rels2_up (fun t' m => hr t' (List.mem_cons_of_mem _ m)) hts hts' x.2 y.2)

/-- Relating variants read by `Dsl.val` is relating them read by `Dsl.base`, when it is so variant by variant. -/
theorem Ty.relAlts2_up : {vs : List (Alt Ty)} →
    {rV : (v : Fin vs.length) → Ty.dens T (vs.get v).tys → Ty.dens T' (vs.get v).tys → Prop} →
    {r0 : (v : Fin vs.length) → (Ty.semsWith Dsl.base T (vs.get v).tys).1 → (Ty.semsWith Dsl.base T' (vs.get v).tys).1 → Prop} →
    (∀ v (hv : (Ty.tuple (vs.get v).tys).isStructureFree T = true) (hv' : (Ty.tuple (vs.get v).tys).isStructureFree T' = true)
      x y, rV v (Ty.up (.tuple _) hv x) (Ty.up (.tuple _) hv' y) ↔ r0 v x y) →
    (h : Ty.isStructureFreess T vs = true) → (h' : Ty.isStructureFreess T' vs = true) →
    (x : (Ty.semAltsWith Dsl.base T vs).1) → (y : (Ty.semAltsWith Dsl.base T' vs).1) →
    (Alts.Rel2 rV (Ty.upAlts vs h x) (Ty.upAlts vs h' y) ↔ Alts.Rel2 r0 x y)
  | [], _, _, _, _, _, x, _ => nomatch x
  | a :: vs, _, _, hr, h, h', x, y => by
    have e := h
    have e' := h'
    simp only [Ty.isStructureFreess_cons, Bool.and_eq_true] at e e'
    have ha : (Ty.tuple a.tys).isStructureFree T = true := e.1
    have ha' : (Ty.tuple a.tys).isStructureFree T' = true := e'.1
    match x, y with
    | .inl x, .inl y =>
      erw [Ty.upAlts_inl a vs h ha x, Ty.upAlts_inl a vs h' ha' y]; exact hr ⟨0, by simp⟩ ha ha' x y
    | .inr x, .inr y =>
      erw [Ty.upAlts_inr a vs h e.2 x, Ty.upAlts_inr a vs h' e'.2 y]
      exact Ty.relAlts2_up (fun v => hr v.succ) e.2 e'.2 x y
    | .inl x, .inr y => erw [Ty.upAlts_inl a vs h ha x, Ty.upAlts_inr a vs h' e'.2 y]; exact Iff.rfl
    | .inr x, .inl y => erw [Ty.upAlts_inr a vs h e.2 x, Ty.upAlts_inl a vs h' ha' y]; exact Iff.rfl

theorem Ty.upAlts_cast {vs ws : List (Alt Ty)} (e : vs = ws) (h : Ty.isStructureFreess T vs = true)
    (h' : Ty.isStructureFreess T ws = true) (x : (Ty.semAltsWith Dsl.base T vs).1) :
    cast (congrArg (fun vs => (Ty.semAltsWith (Dsl.val T) T vs).1) e) (Ty.upAlts vs h x) =
      Ty.upAlts ws h' (cast (congrArg (fun vs => (Ty.semAltsWith Dsl.base T vs).1) e) x) := by
  subst e; rfl

theorem Ty.relV_up {R : ValRen} : (t : Ty) → (h : t.isStructureFree T = true) → (h' : t.isStructureFree T' = true) →
    (x : t.den0 T) → (y : t.den0 T') → (Ty.relV R t (Ty.up t h x) (Ty.up t h' y) ↔ Ty.rel0 R t x y)
  | .int, _, _, _, _ | .str, _, _, _, _ | .point _, _, _, _, _ | .id, _, _, _, _ | .param _, _, _, _, _ | .span, _, _, _, _
  | .bool, _, _, _, _ => by simp only [Ty.relV, Ty.rel0, Ty.relWith] <;> exact Iff.rfl
  | .list t, h, h', xs, ys => by
    have ht : t.isStructureFree T = true := h
    have ht' : t.isStructureFree T' = true := h'
    simp only [Ty.relV, Ty.rel0, Ty.relWith]
    rw [Ty.up_list t h ht, Ty.up_list t h' ht']
    exact forall2_map_iff.trans (forall2_congr (Ty.relV_up t ht ht'))
  | .bag t, h, h', xs, ys => by
    have ht : t.isStructureFree T = true := h
    have ht' : t.isStructureFree T' = true := h'
    simp only [Ty.relV, Ty.rel0, Ty.relWith]
    rw [Ty.up_bag t h ht, Ty.up_bag t h' ht']
    exact (Multi.map_iff (Ty.up_down t ht') (Ty.down_up t ht')).trans (Multi.congr (Ty.relV_up t ht ht'))
  | .table k v, h, h', x, y => by
    have e := h
    have e' := h'
    simp only [Ty.isStructureFree_table, Bool.and_eq_true] at e e'
    simp only [Ty.relV, Ty.rel0, Ty.relWith]
    rw [Ty.up_table k v h e.1 e.2, Ty.up_table k v h' e'.1 e'.2]
    refine (Multi.map_iff (g' := fun p => (Ty.down k e'.1 p.1, Ty.down v e'.2 p.2))
      (fun p => by simp [Ty.up_down]) (fun p => by simp [Ty.down_up])).trans (Multi.congr fun _ _ => ?_)
    exact and_congr (Ty.relV_up k e.1 e'.1 _ _) (Ty.relV_up v e.2 e'.2 _ _)
  | .tuple ts, h, h', x, y => by
    simp only [Ty.relV, Ty.rel0, Ty.relWith]
    exact Ty.rels2_up (fun t _ ht ht' x y => Ty.relV_up t ht ht' x y) h h' x y
  | .adt i args, h, h', x, y => by
    simp only [Ty.relV, Ty.rel0, Ty.relWith]
    rw [Ty.up_adt i args h x, Ty.up_adt i args h' y, Adt.toAlts_ofAlts, Adt.toAlts_ofAlts]
    refine exists_congr fun e => ?_
    rw [Ty.upAlts_cast e _ (by rw [← e]; simpa using h')]
    exact Ty.relAlts2_up (fun _ hv hv' x y => Ty.rels2_up (fun t _ ht ht' x y => Ty.relV_up t ht ht' x y) hv hv' x y) _ _ _ _
  | .fn ps r, h, h', f, g => by
    have e := h
    have e' := h'
    simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at e e'
    have hps : (Ty.tuple ps).isStructureFree T = true := e.1
    have hps' : (Ty.tuple ps).isStructureFree T' = true := e'.1
    simp only [Ty.relV, Ty.rel0, Ty.relWith]
    constructor
    · intro H xs ys hxy
      have := H (Ty.up _ hps xs) (Ty.up _ hps' ys)
        ((Ty.rels2_up (fun t _ ht ht' x y => Ty.relV_up t ht ht' x y) hps hps' xs ys).2 hxy)
      erw [Ty.up_fn ps r h hps e.2, Ty.up_fn ps r h' hps' e'.2] at this
      exact (Ty.relV_up r e.2 e'.2 _ _).1 this
    · intro H xs ys hxy
      rw [← Ty.up_down _ hps xs, ← Ty.up_down _ hps' ys] at hxy ⊢
      erw [Ty.up_fn ps r h hps e.2, Ty.up_fn ps r h' hps' e'.2]
      exact (Ty.relV_up r e.2 e'.2 _ _).2
        (H _ _ ((Ty.rels2_up (fun t _ ht ht' x y => Ty.relV_up t ht ht' x y) hps hps' _ _).1 hxy))
  | .dsl k _, h, _, _, _ => by
    have hk : k = .fresh := by simpa using h
    subst hk
    simp only [Ty.relV, Ty.rel0, Ty.relWith]
    exact Iff.rfl
termination_by t => t.size T

end

end Tazuna.Ir
