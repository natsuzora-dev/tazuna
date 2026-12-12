import Tazuna.Ir.Core

namespace Tazuna.Ir

def KeysUnique {κ ν : Type} (f : κ → κ → Bool) (xs : List (κ × ν)) : Prop :=
  xs.Pairwise fun a b => f a.1 b.1 = false ∧ f b.1 a.1 = false

instance {κ ν : Type} (f : κ → κ → Bool) (xs : List (κ × ν)) : Decidable (KeysUnique f xs) := by
  unfold KeysUnique; infer_instance

def countBy {α : Type} (f : α → α → Bool) (x : α) (xs : List α) : Nat := (xs.filter (f x)).length

def bagBeq {α : Type} (f : α → α → Bool) (xs ys : List α) : Bool :=
  xs.length == ys.length && xs.all fun x => countBy f x xs == countBy f x ys

def lookupBy {κ ν : Type} (f : κ → κ → Bool) (k : κ) : List (κ × ν) → Option ν
  | [] => none
  | (k', v) :: rest => if f k k' then some v else lookupBy f k rest

def tableBeq {κ ν : Type} (fk : κ → κ → Bool) (fv : ν → ν → Bool) (xs ys : List (κ × ν)) : Bool :=
  xs.length == ys.length && xs.all fun (k, v) => match lookupBy fk k ys with
    | some w => fv v w
    | none => false

def listBeq {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x y && listBeq f xs ys
  | _, _ => false

/-- An id: one a step made fresh, by the step's counter and the label the spec gave, or one from outside the service,
which a trace knows by its name. The two never meet, so no fresh id equals an outside one. -/
inductive IdV where
  | fresh (step : Nat) (label : Str)
  | named (name : Str)
deriving DecidableEq, Repr, Inhabited

/-- A carrier type with Gleam's `==` on it. -/
abbrev Carrier := (α : Type) × (α → α → Bool)

def Carrier.pair (a b : Carrier) : Carrier := ⟨a.1 × b.1, fun x y => a.2 x.1 y.1 && b.2 x.2 y.2⟩

def Carrier.sum (a b : Carrier) : Carrier := ⟨a.1 ⊕ b.1, fun
  | .inl x, .inl y => a.2 x y
  | .inr x, .inr y => b.2 x y
  | _, _ => false⟩

def Carrier.table (k v : Carrier) : Carrier :=
  ⟨{ xs : List (k.1 × v.1) // KeysUnique k.2 xs }, fun x y => tableBeq k.2 v.2 x.1 y.1⟩

mutual
/-- What a type means and what `==` means on it, in one recursion: a table's keys are unique by the equality of its
key type, so the carrier of a table needs that equality. -/
def Ty.semWith (D : Dsl → List Ty → Carrier) : Ty → Carrier
  | .int => ⟨Int, fun x y => @BEq.beq Int _ x y⟩
  | .str => ⟨Str, fun x y => @BEq.beq Str _ x y⟩
  | .bool => ⟨Bool, fun x y => x == y⟩
  | .list t => ⟨List (Ty.semWith D t).1, listBeq (Ty.semWith D t).2⟩
  | .tuple ts => Ty.semsWith D ts
  | .fn ps r => ⟨(Ty.semsWith D ps).1 → (Ty.semWith D r).1, fun _ _ => false⟩
  | .adt _ _ vs => Ty.semAltsWith D vs
  | .param _ => ⟨Unit, fun _ _ => true⟩
  | .bag t => ⟨List (Ty.semWith D t).1, bagBeq (Ty.semWith D t).2⟩
  | .table k v => Carrier.table (Ty.semWith D k) (Ty.semWith D v)
  | .point _ => ⟨Int, fun x y => @BEq.beq Int _ x y⟩
  | .span => ⟨Int, fun x y => @BEq.beq Int _ x y⟩
  | .id => ⟨IdV, fun x y => decide (x = y)⟩
  | .dsl k args => D k args
def Ty.semsWith (D : Dsl → List Ty → Carrier) : List Ty → Carrier
  | [] => ⟨Unit, fun _ _ => true⟩
  | t :: ts => Carrier.pair (Ty.semWith D t) (Ty.semsWith D ts)
/-- One variant's fields: the first variant's on the left. -/
def Ty.semAltsWith (D : Dsl → List Ty → Carrier) : List (Alt Ty) → Carrier
  | [] => ⟨Empty, fun _ _ => false⟩
  | ⟨_, fs⟩ :: vs => Carrier.sum (Ty.semFieldsWith D fs) (Ty.semAltsWith D vs)
/-- A variant's fields, as `semFieldsWith` means their types. -/
def Ty.semFieldsWith (D : Dsl → List Ty → Carrier) : List (Field Ty) → Carrier
  | [] => ⟨Unit, fun _ _ => true⟩
  | ⟨_, t⟩ :: fs => Carrier.pair (Ty.semWith D t) (Ty.semFieldsWith D fs)
termination_by structural fs => fs
end


/-- What structure types mean among structure-free values: nothing, except a fresh-id source, which is a counter. -/
def Dsl.base : Dsl → List Ty → Carrier
  | .fresh, _ => ⟨Nat, fun x y => @BEq.beq Nat _ x y⟩
  | _, _ => ⟨Unit, fun _ _ => false⟩

abbrev Ty.den0 (t : Ty) : Type := (Ty.semWith Dsl.base t).1

section
variable {D : Dsl → List Ty → Carrier}

mutual
theorem Ty.semWith_isStructureFree (hD : ∀ a, D .fresh a = Dsl.base .fresh a) : (t : Ty) → t.isStructureFree = true → Ty.semWith D t = Ty.semWith Dsl.base t
  | .int, _ | .str, _ | .bool, _ | .param _, _ | .point _, _ | .span, _ | .id, _ => rfl
  | .list t, h => by simp only [Ty.semWith]; rw [Ty.semWith_isStructureFree hD t (by simpa [Ty.isStructureFree] using h)]
  | .bag t, h => by simp only [Ty.semWith]; rw [Ty.semWith_isStructureFree hD t (by simpa [Ty.isStructureFree] using h)]
  | .tuple ts, h => by simp only [Ty.semWith]; exact Ty.semsWith_isStructureFree hD ts (by simpa [Ty.isStructureFree] using h)
  | .fn ps r, h => by
    simp only [Ty.isStructureFree, Bool.and_eq_true] at h
    simp only [Ty.semWith]; rw [Ty.semsWith_isStructureFree hD ps h.1, Ty.semWith_isStructureFree hD r h.2]
  | .adt _ _ vs, h => by simp only [Ty.semWith]; exact Ty.semAltsWith_isStructureFree hD vs (by simpa [Ty.isStructureFree] using h)
  | .table k v, h => by
    simp only [Ty.isStructureFree, Bool.and_eq_true] at h
    simp only [Ty.semWith]; rw [Ty.semWith_isStructureFree hD k h.1, Ty.semWith_isStructureFree hD v h.2]
  | .dsl k a, h => by
    simp only [Ty.isStructureFree, beq_iff_eq] at h
    subst h; exact hD a
theorem Ty.semsWith_isStructureFree (hD : ∀ a, D .fresh a = Dsl.base .fresh a) : (ts : List Ty) → Ty.isStructureFrees ts = true → Ty.semsWith D ts = Ty.semsWith Dsl.base ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.isStructureFrees, Bool.and_eq_true] at h
    simp only [Ty.semsWith]; rw [Ty.semWith_isStructureFree hD t h.1, Ty.semsWith_isStructureFree hD ts h.2]
theorem Ty.semAltsWith_isStructureFree (hD : ∀ a, D .fresh a = Dsl.base .fresh a) : (vs : List (Alt Ty)) → Ty.isStructureFreess vs = true →
    Ty.semAltsWith D vs = Ty.semAltsWith Dsl.base vs
  | [], _ => rfl
  | ⟨_, fs⟩ :: vs, h => by
    simp only [Ty.isStructureFreess, Bool.and_eq_true] at h
    simp only [Ty.semAltsWith]; rw [Ty.semFieldsWith_isStructureFree hD fs h.1, Ty.semAltsWith_isStructureFree hD vs h.2]
theorem Ty.semFieldsWith_isStructureFree (hD : ∀ a, D .fresh a = Dsl.base .fresh a) : (fs : List (Field Ty)) →
    Ty.isStructureFreeFields fs = true → Ty.semFieldsWith D fs = Ty.semFieldsWith Dsl.base fs
  | [], _ => rfl
  | ⟨_, t⟩ :: fs, h => by
    simp only [Ty.isStructureFreeFields, Bool.and_eq_true] at h
    simp only [Ty.semFieldsWith]; rw [Ty.semWith_isStructureFree hD t h.1, Ty.semFieldsWith_isStructureFree hD fs h.2]
end

end

namespace Fields

variable {D : Dsl → List Ty → Carrier}

/-- A variant's field values as values of its fields' types: the same pairs, which `semFieldsWith` and `semsWith`
build by recursions on different lists. -/
def toDens : {fs : List (Field Ty)} → (Ty.semFieldsWith D fs).1 → (Ty.semsWith D (fs.map Field.ty)).1
  | [], () => ()
  | ⟨_, _⟩ :: _, (x, xs) => (x, toDens xs)

def ofDens : {fs : List (Field Ty)} → (Ty.semsWith D (fs.map Field.ty)).1 → (Ty.semFieldsWith D fs).1
  | [], () => ()
  | ⟨_, _⟩ :: _, (x, xs) => (x, ofDens xs)

@[simp] theorem toDens_ofDens : {fs : List (Field Ty)} → (x : (Ty.semsWith D (fs.map Field.ty)).1) →
    toDens (D := D) (ofDens x) = x
  | [], () => rfl
  | ⟨_, _⟩ :: _, (x, xs) => congrArg (Prod.mk x) (toDens_ofDens xs)

@[simp] theorem ofDens_toDens : {fs : List (Field Ty)} → (x : (Ty.semFieldsWith D fs).1) →
    ofDens (D := D) (toDens x) = x
  | [], () => rfl
  | ⟨_, _⟩ :: _, (x, xs) => congrArg (Prod.mk x) (ofDens_toDens xs)

/-- Fields without labels, one per type: what a variant built from a list of types holds. -/
def positional (ts : List Ty) : List (Field Ty) := ts.map (⟨none, ·⟩)

def ofPositional : {ts : List Ty} → (Ty.semsWith D ts).1 → (Ty.semFieldsWith D (positional ts)).1
  | [], () => ()
  | _ :: _, (x, xs) => (x, ofPositional xs)

def toPositional : {ts : List Ty} → (Ty.semFieldsWith D (positional ts)).1 → (Ty.semsWith D ts).1
  | [], () => ()
  | _ :: _, (x, xs) => (x, toPositional xs)

@[simp] theorem toPositional_ofPositional : {ts : List Ty} → (x : (Ty.semsWith D ts).1) →
    toPositional (D := D) (ofPositional x) = x
  | [], () => rfl
  | _ :: _, (x, xs) => congrArg (Prod.mk x) (toPositional_ofPositional xs)

end Fields

section
variable {D : Dsl → List Ty → Carrier}

theorem Fields.beq_toDens : (fs : List (Field Ty)) → (x y : (Ty.semFieldsWith D fs).1) →
    (Ty.semFieldsWith D fs).2 x y = (Ty.semsWith D (fs.map Field.ty)).2 (Fields.toDens x) (Fields.toDens y)
  | [], _, _ => rfl
  | ⟨_, _⟩ :: fs, (_, as), (_, bs) => by
    show (_ && _) = (_ && _)
    rw [Fields.beq_toDens fs as bs]; rfl

theorem Field.ext_map {α : Type} : (fs gs : List (Field α)) → fs.map Field.label = gs.map Field.label →
    fs.map Field.ty = gs.map Field.ty → fs = gs
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | ⟨l, t⟩ :: fs, ⟨l', t'⟩ :: gs, hl, ht => by
    simp only [List.map_cons, List.cons.injEq] at hl ht
    rw [hl.1, ht.1, Field.ext_map fs gs hl.2 ht.2]

theorem Field.sizeOf_map_ty : (fs : List (Field Ty)) → sizeOf (fs.map Field.ty) ≤ sizeOf fs
  | [] => Nat.le_refl _
  | ⟨_, t⟩ :: fs => by have := Field.sizeOf_map_ty fs; simp; omega

theorem Ty.isStructureFreeFields_iff : (fs : List (Field Ty)) → Ty.isStructureFreeFields fs = Ty.isStructureFrees (fs.map Field.ty)
  | [] => rfl
  | ⟨_, t⟩ :: fs => by simp [Ty.isStructureFreeFields, Ty.isStructureFrees, Ty.isStructureFreeFields_iff fs]

theorem cast_prod' {A A' B B' : Type} (eA : A = A') (eB : B = B') (e : (A × B) = (A' × B')) (a : A) (b : B) :
    cast e (a, b) = (cast eA a, cast eB b) := by subst eA; subst eB; rfl

/-- Moving a variant's field values between two meanings of structure types, as `semWith_isStructureFree` allows, commutes with
reading them as values of the fields' types. -/
theorem Fields.cast_isStructureFree (hD : ∀ a, D .fresh a = Dsl.base .fresh a) : (fs : List (Field Ty)) →
    (h : Ty.isStructureFreeFields fs = true) → (h' : Ty.isStructureFrees (fs.map Field.ty) = true) → (x : (Ty.semFieldsWith Dsl.base fs).1) →
    cast (congrArg Sigma.fst (Ty.semFieldsWith_isStructureFree hD fs h)).symm x =
      Fields.ofDens (cast (congrArg Sigma.fst (Ty.semsWith_isStructureFree hD _ h')).symm (Fields.toDens x))
  | [], _, _, () => rfl
  | ⟨_, t⟩ :: fs, h, h', (a, xs) => by
    simp only [Ty.isStructureFreeFields, Bool.and_eq_true] at h
    simp only [List.map_cons, Ty.isStructureFrees, Bool.and_eq_true] at h'
    simp only [Fields.toDens]
    erw [cast_prod' (congrArg Sigma.fst (Ty.semWith_isStructureFree hD t h.1)).symm
      (congrArg Sigma.fst (Ty.semFieldsWith_isStructureFree hD fs h.2)).symm,
      cast_prod' (congrArg Sigma.fst (Ty.semWith_isStructureFree hD t h.1)).symm
      (congrArg Sigma.fst (Ty.semsWith_isStructureFree hD _ h'.2)).symm]
    rw [Fields.cast_isStructureFree hD fs h.2 h'.2 xs]; rfl

end

end Tazuna.Ir
