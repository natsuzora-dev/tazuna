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

def Carrier.unit : Carrier := ⟨Unit, fun _ _ => true⟩

/-- A tuple of carriers: nested pairs, the first on the left, ended by `Unit`. -/
def Carrier.prod : List Carrier → Carrier
  | [] => Carrier.unit
  | c :: cs => Carrier.pair c (Carrier.prod cs)

/-- A declared type's carrier: one variant's fields on the left of each sum, the first variant's first, ended by
`Empty`. -/
def Carrier.alts : List (List Carrier) → Carrier
  | [] => ⟨Empty, fun _ _ => false⟩
  | cs :: css => Carrier.sum (Carrier.prod cs) (Carrier.alts css)

/-- A type's meaning, read with the structure types meaning `D`. -/
abbrev Sem := (Dsl → List Ty → Carrier) → Carrier

/-- What a type means and what `==` means on it, in one recursion: a table's keys are unique by the equality of its key
type, so the carrier of a table needs that equality. The structure types' meaning `D` is read only at the leaves, so
the declarations' meanings are one table whatever `D` is: two readings of a type differ only where they read `D`, and
comparing them never compares two tables. -/
def Ty.semAlg : TyAlg Sem where
  int _ := ⟨Int, fun x y => @BEq.beq Int _ x y⟩
  str _ := ⟨Str, fun x y => @BEq.beq Str _ x y⟩
  bool _ := ⟨Bool, fun x y => x == y⟩
  list c D := ⟨List (c D).1, listBeq (c D).2⟩
  tuple cs D := Carrier.prod (cs.map (· D))
  fn ps r D := ⟨(Carrier.prod (ps.map (· D))).1 → (r D).1, fun _ _ => false⟩
  param _ := Carrier.unit
  bag c D := ⟨List (c D).1, bagBeq (c D).2⟩
  table k v D := Carrier.table (k D) (v D)
  point _ _ := ⟨Int, fun x y => @BEq.beq Int _ x y⟩
  span _ := ⟨Int, fun x y => @BEq.beq Int _ x y⟩
  id _ := ⟨IdV, fun x y => decide (x = y)⟩
  dsl k ts _ D := D k ts
  alts css D := Carrier.alts (css.map (·.map (· D)))

abbrev Ty.semWith (D : Dsl → List Ty → Carrier) (T : List TypeDecl) (t : Ty) : Carrier := Ty.semAlg.fold T t D
abbrev Ty.semsWith (D : Dsl → List Ty → Carrier) (T : List TypeDecl) (ts : List Ty) : Carrier :=
  Carrier.prod ((Ty.semAlg.folds T ts).map (· D))
abbrev Ty.semAltsWith (D : Dsl → List Ty → Carrier) (T : List TypeDecl) (vs : List (Alt Ty)) : Carrier :=
  Ty.semAlg.foldAlts T vs D
/-- One variant's fields: the same carrier as their types' tuple. -/
abbrev Ty.semFieldsWith (D : Dsl → List Ty → Carrier) (T : List TypeDecl) (fs : List (Field Ty)) : Carrier :=
  Ty.semsWith D T (fs.map Field.ty)

/-- A declared type means its variants at its arguments. -/
theorem Ty.semWith_adt (D : Dsl → List Ty → Carrier) (T : List TypeDecl) (i : Nat) (args : List Ty) :
    Ty.semWith D T (.adt i args) = Ty.semAltsWith D T (TypeDecl.altsAt T i args) :=
  congrFun (TyAlg.fold_adt T i args) D

@[simp] theorem Ty.semAltsWith_nil (D : Dsl → List Ty → Carrier) (T : List TypeDecl) :
    Ty.semAltsWith D T [] = ⟨Empty, fun _ _ => false⟩ := rfl

theorem Ty.semAltsWith_cons (D : Dsl → List Ty → Carrier) (T : List TypeDecl) (a : Alt Ty) (vs : List (Alt Ty)) :
    Ty.semAltsWith D T (a :: vs) = Carrier.sum (Ty.semsWith D T a.tys) (Ty.semAltsWith D T vs) := rfl

section push
variable {D : Dsl → List Ty → Carrier} {T : List TypeDecl} (d : TypeDecl)

/-- A type within `T` means the same carrier under `T ++ [d]`: an extension of the table adds a declaration and
changes none before it. -/
theorem Ty.semWith_push {t : Ty} (h : t.within T.length = true) : Ty.semWith D (T ++ [d]) t = Ty.semWith D T t :=
  congrFun (Ty.semAlg.fold_push d h) D

theorem Ty.semAltsWith_push {vs : List (Alt Ty)} (h : ∀ a ∈ vs, ∀ u ∈ a.tys, u.within T.length = true) :
    Ty.semAltsWith D (T ++ [d]) vs = Ty.semAltsWith D T vs :=
  congrFun (Ty.semAlg.foldAlts_push d fun a ha f hf => h a ha f.ty (List.mem_map_of_mem hf)) D

end push

/-- `==` read across an equality of carriers. -/
theorem Carrier.beq_cast (S S' : Carrier) (e : S = S') (a b : S.1) :
    S'.2 (cast (congrArg Sigma.fst e) a) (cast (congrArg Sigma.fst e) b) = S.2 a b := by subst e; rfl

/-- A value of a declared type as a value of its variants at its arguments (`Ty.semWith_adt`), and back. -/
def Adt.toAlts {D : Dsl → List Ty → Carrier} {T : List TypeDecl} {i : Nat} {args : List Ty}
    (x : (Ty.semWith D T (.adt i args)).1) : (Ty.semAltsWith D T (TypeDecl.altsAt T i args)).1 :=
  cast (congrArg Sigma.fst (Ty.semWith_adt D T i args)) x

def Adt.ofAlts {D : Dsl → List Ty → Carrier} {T : List TypeDecl} {i : Nat} {args : List Ty}
    (y : (Ty.semAltsWith D T (TypeDecl.altsAt T i args)).1) : (Ty.semWith D T (.adt i args)).1 :=
  cast (congrArg Sigma.fst (Ty.semWith_adt D T i args)).symm y

section
variable {D : Dsl → List Ty → Carrier} {T : List TypeDecl} {i : Nat} {args : List Ty}

@[simp] theorem Adt.toAlts_ofAlts (y : (Ty.semAltsWith D T (TypeDecl.altsAt T i args)).1) :
    Adt.toAlts (Adt.ofAlts (D := D) y) = y := by simp [Adt.toAlts, Adt.ofAlts]

@[simp] theorem Adt.ofAlts_toAlts (x : (Ty.semWith D T (.adt i args)).1) : Adt.ofAlts (Adt.toAlts x) = x := by
  simp [Adt.toAlts, Adt.ofAlts]

/-- `==` on a declared type is `==` on its variants. -/
theorem Adt.beq_toAlts (x y : (Ty.semWith D T (.adt i args)).1) :
    (Ty.semWith D T (.adt i args)).2 x y = (Ty.semAltsWith D T (TypeDecl.altsAt T i args)).2 (Adt.toAlts x) (Adt.toAlts y) :=
  (Carrier.beq_cast _ _ (Ty.semWith_adt D T i args) x y).symm

end

section eqWith
variable (D : Dsl → List Ty → Carrier) (T : List TypeDecl)

/-- `==` on two tuples of `ts`, each pair of items compared by `f`, which gets the item's type's membership. -/
def Ty.eqsMem : (ts : List Ty) → (Ty.semsWith D T ts).1 → (Ty.semsWith D T ts).1 →
    ((t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → (Ty.semWith D T t).1 → Bool) → Bool
  | [], _, _, _ => true
  | _ :: ts, (x, xs), (y, ys), f =>
    f _ List.mem_cons_self x y && Ty.eqsMem ts xs ys fun u h => f u (List.mem_cons_of_mem _ h)

/-- `==` on two values of the variants `vs`: the same variant, and its fields equal by `f`. -/
def Ty.eqAltsMem : (vs : List (Alt Ty)) → (Ty.semAltsWith D T vs).1 → (Ty.semAltsWith D T vs).1 →
    ((a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → (Ty.semWith D T t).1 → (Ty.semWith D T t).1 → Bool) → Bool
  | a :: _, .inl x, .inl y, f => Ty.eqsMem D T a.tys x y (f a List.mem_cons_self)
  | _ :: vs, .inr x, .inr y, f => Ty.eqAltsMem vs x y fun b h => f b (List.mem_cons_of_mem _ h)
  | _ :: _, .inl _, .inr _, _ | _ :: _, .inr _, .inl _, _ => false

/-- `==` on a type's values, by one recursion on the type that reads a declared type's variants (`altsAt`) where it
meets one: what evaluation runs. `Ty.semWith`'s own `==` (`eqWith_eq`) is the meaning; it reads a declared type through
the table's meanings, which a run would rebuild at every comparison. -/
def Ty.eqWith : (t : Ty) → (Ty.semWith D T t).1 → (Ty.semWith D T t).1 → Bool
  | .int, x, y => @BEq.beq Int _ x y
  | .str, x, y => @BEq.beq Str _ x y
  | .bool, x, y => @BEq.beq Bool _ x y
  | .list t, xs, ys => listBeq (Ty.eqWith t) xs ys
  | .tuple ts, x, y => Ty.eqsMem D T ts x y fun t _ => Ty.eqWith t
  | .fn _ _, _, _ => false
  | .param _, _, _ => true
  | .bag t, xs, ys => bagBeq (Ty.eqWith t) xs ys
  | .table k v, x, y => tableBeq (Ty.eqWith k) (Ty.eqWith v) x.1 y.1
  | .point _, x, y | .span, x, y => @BEq.beq Int _ x y
  | .id, x, y => @decide (x = y) (instDecidableEqIdV x y)
  | .dsl k ts, x, y => (D k ts).2 x y
  | .adt i args, x, y =>
    Ty.eqAltsMem D T (TypeDecl.altsAt T i args) (Adt.toAlts x) (Adt.toAlts y) fun _ _ t _ => Ty.eqWith t
termination_by t => t.size T

theorem Ty.eqsMem_eq : (ts : List Ty) → (f : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → (Ty.semWith D T t).1 → Bool) →
    (∀ t (m : t ∈ ts), f t m = (Ty.semWith D T t).2) → (x y : (Ty.semsWith D T ts).1) →
    Ty.eqsMem D T ts x y f = (Ty.semsWith D T ts).2 x y
  | [], _, _, _, _ => rfl
  | t :: ts, f, h, (x, xs), (y, ys) => by
    show (f t _ x y && _) = ((Ty.semWith D T t).2 x y && (Ty.semsWith D T ts).2 xs ys)
    rw [h t List.mem_cons_self, Ty.eqsMem_eq ts _ (fun u m => h u (List.mem_cons_of_mem _ m)) xs ys]

theorem Ty.eqAltsMem_eq : (vs : List (Alt Ty)) →
    (f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → (Ty.semWith D T t).1 → (Ty.semWith D T t).1 → Bool) →
    (∀ a (ma : a ∈ vs) t (m : t ∈ a.tys), f a ma t m = (Ty.semWith D T t).2) → (x y : (Ty.semAltsWith D T vs).1) →
    Ty.eqAltsMem D T vs x y f = (Ty.semAltsWith D T vs).2 x y
  | a :: _, _, h, .inl x, .inl y => Ty.eqsMem_eq D T a.tys _ (h a List.mem_cons_self) x y
  | _ :: vs, _, h, .inr x, .inr y =>
    Ty.eqAltsMem_eq vs _ (fun b mb => h b (List.mem_cons_of_mem _ mb)) x y
  | _ :: _, _, _, .inl _, .inr _ | _ :: _, _, _, .inr _, .inl _ => rfl

/-- What evaluation runs for `==` is the meaning's `==`. -/
theorem Ty.eqWith_eq (t : Ty) : Ty.eqWith D T t = (Ty.semWith D T t).2 := by
  funext x y
  match t with
  | .int | .str | .bool | .fn _ _ | .param _ | .point _ | .span | .id | .dsl _ _ => unfold Ty.eqWith; rfl
  | .list u => unfold Ty.eqWith; rw [Ty.eqWith_eq u]; rfl
  | .bag u => unfold Ty.eqWith; rw [Ty.eqWith_eq u]; rfl
  | .table k v => unfold Ty.eqWith; rw [Ty.eqWith_eq k, Ty.eqWith_eq v]; rfl
  | .tuple ts =>
    unfold Ty.eqWith
    exact Ty.eqsMem_eq D T ts _ (fun u _ => Ty.eqWith_eq u) x y
  | .adt i args =>
    unfold Ty.eqWith
    rw [Ty.eqAltsMem_eq D T _ _ (fun _ _ u _ => Ty.eqWith_eq u)]
    exact (Adt.beq_toAlts x y).symm
termination_by t.size T

end eqWith

/-- What structure types mean among structure-free values: nothing, except a fresh-id source, which is a counter. -/
def Dsl.base : Dsl → List Ty → Carrier
  | .fresh, _ => ⟨Nat, fun x y => @BEq.beq Nat _ x y⟩
  | _, _ => ⟨Unit, fun _ _ => false⟩

abbrev Ty.den0 (T : List TypeDecl) (t : Ty) : Type := (Ty.semWith Dsl.base T t).1

namespace TyAlg

-- A parameter no argument binds is structure-free, as `structureFreeAlg.param` says.
set_option linter.tazuna.silentDefault false in
/-- The parameters read the same with `D` and `D'` wherever a structure-free reading says the parameter is
structure-free. -/
def EnvAgree (D D' : Dsl → List Ty → Carrier) : Env Sem → Env Bool → Prop
  | none, none => True
  | some (a : List (Ty × Sem)), some (p : List (Ty × Bool)) =>
      a.length = p.length ∧
      ∀ k : Nat, (p[k]?.map Prod.snd).getD true = true → a[k]?.map (·.2 D) = a[k]?.map (·.2 D')
  | _, _ => False

/-- The table's meanings read the same with `D` and `D'` on every declaration whose structure-free reading holds. -/
def DeclsAgree (D D' : Dsl → List Ty → Carrier) (S : Decls Sem) (SP : Decls Bool) : Prop :=
  S.length = SP.length ∧ ∀ (i : Nat) (f : List (Ty × Sem) → Sem) (h : List (Ty × Bool) → Bool),
    S[i]? = some f → SP[i]? = some h → ∀ a p, EnvAgree D D' (some a) (some p) → h p = true → f a D = f a D'

variable {D D' : Dsl → List Ty → Carrier} (hD : ∀ a, D .fresh a = D' .fresh a)
  {S : Decls Sem} {SP : Decls Bool} (hS : DeclsAgree D D' S SP)
include hD hS

-- The list theorems use `hD` and `hS` only through `interp_agree`, which the linter does not see across the mutual block.
set_option linter.unusedSectionVars false in
mutual
theorem interp_agree {e : Env Sem} {eP : Env Bool} (he : EnvAgree D D' e eP) : (t : Ty) →
    Ty.structureFreeAlg.interp SP eP t = true → Ty.semAlg.interp S e t D = Ty.semAlg.interp S e t D'
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .span, _ | .id, _ => rfl
  | .list t, h => congrArg (fun c : Carrier => (⟨List c.1, listBeq c.2⟩ : Carrier)) (interp_agree he t h)
  | .bag t, h => congrArg (fun c : Carrier => (⟨List c.1, bagBeq c.2⟩ : Carrier)) (interp_agree he t h)
  | .table k v, h => by
    simp only [interp, Ty.structureFreeAlg, Bool.and_eq_true] at h
    exact (congrArg (fun c : Carrier => Carrier.table c (Ty.semAlg.interp S e v D)) (interp_agree he k h.1)).trans
      (congrArg (fun c : Carrier => Carrier.table (Ty.semAlg.interp S e k D') c) (interp_agree he v h.2))
  | .tuple ts, h => congrArg Carrier.prod (interps_agree he ts h)
  | .fn ps r, h => by
    simp only [interp, Ty.structureFreeAlg, Bool.and_eq_true] at h
    have e1 := interps_agree he ps h.1
    have e2 := interp_agree he r h.2
    exact (congrArg (fun cs : List Carrier => (⟨(Carrier.prod cs).1 → (Ty.semAlg.interp S e r D).1, fun _ _ => false⟩ :
      Carrier)) e1).trans (congrArg (fun c : Carrier => (⟨(Carrier.prod _).1 → c.1, fun _ _ => false⟩ : Carrier)) e2)
  | .dsl k ts, h => by
    simp only [interp, Ty.structureFreeAlg, beq_iff_eq] at h
    subst h; exact hD _
  | .param k, h => by
    cases e <;> cases eP <;> simp only [EnvAgree] at he
    · rfl
    · rename_i a p
      simp only [interp] at h ⊢
      have hk := he.2 k h
      cases ha : a[k]? with
      | none => rfl
      | some x => rw [ha] at hk; simpa using hk
  | .adt i ts, h => by
    simp only [interp] at h ⊢
    have ha := interpArgs_agree he ts
    cases hp : SP[i]? with
    | none =>
      have h1 : S[i]? = none := List.getElem?_eq_none (hS.1 ▸ List.getElem?_eq_none_iff.1 hp)
      rw [h1]; rfl
    | some fp =>
      have hi : i < SP.length := (List.getElem?_eq_some_iff.1 hp).1
      have hd := List.getElem?_eq_getElem (l := S) (i := i) (hS.1 ▸ hi)
      rw [hp, Option.getD_some] at h
      rw [hd, Option.getD_some]
      exact hS.2 i _ fp hd hp _ _ ha h
theorem interps_agree {e : Env Sem} {eP : Env Bool} (he : EnvAgree D D' e eP) : (ts : List Ty) →
    (Ty.structureFreeAlg.interps SP eP ts).all _root_.id = true →
    (Ty.semAlg.interps S e ts).map (· D) = (Ty.semAlg.interps S e ts).map (· D')
  | [], _ => rfl
  | t :: ts, h => by
    simp only [interps, List.all_cons, Bool.and_eq_true] at h
    simp only [interps, List.map_cons]; rw [interp_agree he t h.1, interps_agree he ts h.2]
theorem interpArgs_agree {e : Env Sem} {eP : Env Bool} (he : EnvAgree D D' e eP) : (ts : List Ty) →
    EnvAgree D D' (some (Ty.semAlg.interpArgs S e ts)) (some (Ty.structureFreeAlg.interpArgs SP eP ts))
  | [] => ⟨rfl, fun _ _ => rfl⟩
  | t :: ts => by
    have ih := interpArgs_agree he ts
    refine ⟨by simp [interpArgs, ih.1], ?_⟩
    intro k hk
    cases k with
    | zero => simp only [interpArgs, List.getElem?_cons_zero, Option.map_some, Option.getD_some] at hk ⊢
              rw [interp_agree he t hk]
    | succ k => simp only [interpArgs, List.getElem?_cons_succ] at hk ⊢; exact ih.2 k hk
end

omit hD hS in
theorem interpVariants_agree (hD : ∀ a, D .fresh a = D' .fresh a) (hS : DeclsAgree D D' S SP)
    {a : List (Ty × Sem)} {p : List (Ty × Bool)} (he : EnvAgree D D' (some a) (some p)) :
    (vs : List (Alt Ty)) → ((Ty.structureFreeAlg.interpVariants SP (some p) vs).all fun ts => ts.all _root_.id) = true →
    (Ty.semAlg.interpVariants S (some a) vs).map (·.map (· D)) =
      (Ty.semAlg.interpVariants S (some a) vs).map (·.map (· D'))
  | [], _ => rfl
  | v :: vs, h => by
    simp only [interpVariants, List.all_cons, Bool.and_eq_true, List.map_cons] at h ⊢
    rw [interps_agree hD hS he _ h.1, interpVariants_agree hD hS he vs h.2]

end TyAlg

open TyAlg in
theorem TyAlg.decls_agree {D D' : Dsl → List Ty → Carrier} (hD : ∀ a, D .fresh a = D' .fresh a) (T : List TypeDecl) :
    DeclsAgree D D' (Ty.semAlg.decls T) (Ty.structureFreeAlg.decls T) := by
  suffices ∀ (T : List TypeDecl) S SP, DeclsAgree D D' S SP →
      DeclsAgree D D' (Ty.semAlg.declsFrom S T) (Ty.structureFreeAlg.declsFrom SP T) from
    this (TypeDecl.wired T) [] [] ⟨rfl, fun _ _ _ h => by simp at h⟩
  intro T
  induction T with
  | nil => exact fun _ _ h => by simpa using h
  | cons d ds ih =>
    intro S SP hS
    rw [declsFrom_cons, declsFrom_cons]
    apply ih
    refine ⟨by simp [hS.1], ?_⟩
    intro i f h hf hh a p he hp
    by_cases hi : i < SP.length
    · rw [List.getElem?_append_left (hS.1 ▸ hi)] at hf
      rw [List.getElem?_append_left hi] at hh
      exact hS.2 i f h hf hh a p he hp
    · have hle : SP.length ≤ i := Nat.le_of_not_lt hi
      rw [List.getElem?_append_right (hS.1 ▸ hle), hS.1] at hf
      rw [List.getElem?_append_right hle] at hh
      cases e : i - SP.length with
      | succ n => rw [e] at hf; simp at hf
      | zero =>
        rw [e] at hf hh
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hf hh
        subst hf hh
        simp only [entry, hS.1] at hp ⊢
        split
        · rename_i hn
          simp only [hn, ↓reduceIte] at hp
          simp only [interpAlts, Ty.structureFreeAlg] at hp ⊢
          exact congrArg Carrier.alts (interpVariants_agree hD hS he _ hp)
        · rfl

theorem Ty.semWith_isStructureFree {D : Dsl → List Ty → Carrier} {T : List TypeDecl}
    (hD : ∀ a, D .fresh a = Dsl.base .fresh a) (t : Ty) (h : t.isStructureFree T = true) :
    Ty.semWith D T t = Ty.semWith Dsl.base T t :=
  TyAlg.interp_agree hD (TyAlg.decls_agree hD T) (e := none) (eP := none) trivial t h

theorem Ty.semsWith_isStructureFree {D : Dsl → List Ty → Carrier} {T : List TypeDecl}
    (hD : ∀ a, D .fresh a = Dsl.base .fresh a) (ts : List Ty) (h : Ty.isStructureFrees T ts = true) :
    Ty.semsWith D T ts = Ty.semsWith Dsl.base T ts := by
  simp only [Ty.semsWith, TyAlg.folds]
  rw [TyAlg.interps_agree hD (TyAlg.decls_agree hD T) (e := none) (eP := none) trivial ts h]

theorem Ty.semAltsWith_isStructureFree {D : Dsl → List Ty → Carrier} {T : List TypeDecl}
    (hD : ∀ a, D .fresh a = Dsl.base .fresh a) : (vs : List (Alt Ty)) → Ty.isStructureFreess T vs = true →
    Ty.semAltsWith D T vs = Ty.semAltsWith Dsl.base T vs
  | [], _ => rfl
  | a :: vs, h => by
    simp only [Ty.isStructureFreess_cons, Bool.and_eq_true] at h
    rw [Ty.semAltsWith_cons, Ty.semAltsWith_cons, Ty.semsWith_isStructureFree hD _ h.1,
      Ty.semAltsWith_isStructureFree hD vs h.2]

namespace Fields

variable {D : Dsl → List Ty → Carrier} {T : List TypeDecl}

/-- A variant's field values as values of its fields' types: the same carrier. -/
def toDens {fs : List (Field Ty)} (x : (Ty.semFieldsWith D T fs).1) : (Ty.semsWith D T (fs.map Field.ty)).1 := x

def ofDens {fs : List (Field Ty)} (x : (Ty.semsWith D T (fs.map Field.ty)).1) : (Ty.semFieldsWith D T fs).1 := x

@[simp] theorem toDens_ofDens {fs : List (Field Ty)} (x : (Ty.semsWith D T (fs.map Field.ty)).1) :
    toDens (D := D) (ofDens x) = x := rfl

@[simp] theorem ofDens_toDens {fs : List (Field Ty)} (x : (Ty.semFieldsWith D T fs).1) :
    ofDens (D := D) (toDens x) = x := rfl

def positional (ts : List Ty) : List (Field Ty) := ts.map (⟨none, ·⟩)

def ofPositional : {ts : List Ty} → (Ty.semsWith D T ts).1 → (Ty.semFieldsWith D T (positional ts)).1
  | [], () => ()
  | _ :: _, (x, xs) => (x, ofPositional xs)

def toPositional : {ts : List Ty} → (Ty.semFieldsWith D T (positional ts)).1 → (Ty.semsWith D T ts).1
  | [], () => ()
  | _ :: _, (x, xs) => (x, toPositional xs)

@[simp] theorem toPositional_ofPositional : {ts : List Ty} → (x : (Ty.semsWith D T ts).1) →
    toPositional (D := D) (ofPositional x) = x
  | [], () => rfl
  | _ :: _, (x, xs) => congrArg (Prod.mk x) (toPositional_ofPositional xs)

end Fields

section
variable {D : Dsl → List Ty → Carrier} {T : List TypeDecl}

theorem Fields.beq_toDens (fs : List (Field Ty)) (x y : (Ty.semFieldsWith D T fs).1) :
    (Ty.semFieldsWith D T fs).2 x y = (Ty.semsWith D T (fs.map Field.ty)).2 (Fields.toDens x) (Fields.toDens y) := rfl

end

end Tazuna.Ir
