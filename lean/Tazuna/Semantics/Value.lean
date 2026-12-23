import Tazuna.Semantics.Structure
import Tazuna.Semantics.Lists

namespace Tazuna.Ir

variable {T : Signatures}

abbrev Ty.sem (T : Signatures) (t : Ty) : Carrier := Ty.semWith (Dsl.val T) T t
abbrev Ty.den (T : Signatures) (t : Ty) : Type := (t.sem T).1
abbrev Ty.dens (T : Signatures) (ts : List Ty) : Type := (Ty.semsWith (Dsl.val T) T ts).1
abbrev Ty.alts (T : Signatures) (vs : List (Alt Ty)) : Type := (Ty.semAltsWith (Dsl.val T) T vs).1
abbrev Ty.deq (T : Signatures) (t : Ty) : t.den T → t.den T → Bool := (t.sem T).2
/-- `==` as evaluation runs it (`Ty.eqWith`), equal to `Ty.deq` (`eqV_eq`). -/
abbrev Ty.eqV (T : Signatures) (t : Ty) : t.den T → t.den T → Bool := Ty.eqWith (Dsl.val T) T t

theorem Ty.eqV_eq (t : Ty) : Ty.eqV T t = Ty.deq T t := Ty.eqWith_eq _ T t

def Var.get : {Γ : List Ty} → {t : Ty} → Var Γ t → Ty.dens T Γ → t.den T
  | _ :: _, _, .here, (x, _) => x
  | _ :: _, _, .there v, (_, xs) => v.get xs

section
variable {T' : Signatures} {D D' : Dsl → List Ty → Carrier}

namespace Dens

def append : {a b : List Ty} → (Ty.semsWith D T a).1 → (Ty.semsWith D T b).1 → (Ty.semsWith D T (a ++ b)).1
  | [], _, (), ys => ys
  | _ :: _, _, (x, xs), ys => (x, append xs ys)

def get : {ts : List Ty} → (Ty.semsWith D T ts).1 → (k : Fin ts.length) → (Ty.semWith D T (ts.get k)).1
  | _ :: _, (x, _), ⟨0, _⟩ => x
  | _ :: _, (_, xs), ⟨k + 1, h⟩ => get xs ⟨k, Nat.lt_of_succ_lt_succ h⟩

def field : {ts : List Ty} → {t : Ty} → (Ty.semsWith D T ts).1 → (k : Nat) → ts[k]? = some t → (Ty.semWith D T t).1
  | [], _, _, _, h => nomatch h
  | _ :: _, _, (x, _), 0, h => by simp at h; exact h ▸ x
  | _ :: _, _, (_, xs), k + 1, h => field xs k (by simpa using h)

/-- Each value read with the proof that its type is among `ts`, in order, as `List.attach` gives a list's items: a
function recursing on types reaches the values of a tuple or a variant's fields through it. -/
def mapMem {β : Type} (ts : List Ty) (x : (Ty.semsWith D T ts).1) (f : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → β) :
    List β :=
  go ts (fun _ h => h) x
where
  /-- The walk over a suffix `us` of `ts`. -/
  go : (us : List Ty) → (∀ t ∈ us, t ∈ ts) → (Ty.semsWith D T us).1 → List β
    | [], _, () => []
    | u :: us, h, (x, xs) => f u (h u List.mem_cons_self) x :: go us (fun t m => h t (List.mem_cons_of_mem _ m)) xs

theorem mapMem_go_eq {β : Type} {ts : List Ty} (f : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → β) :
    (us : List Ty) → (h : ∀ t ∈ us, t ∈ ts) → (x : (Ty.semsWith D T us).1) →
    mapMem.go ts f us h x = mapMem us x fun t m => f t (h t m)
  | [], _, () => rfl
  | u :: us, h, (x, xs) => by
    show f u _ x :: mapMem.go ts f us _ xs = f u _ x :: mapMem.go (u :: us) (fun t m => f t (h t m)) us _ xs
    rw [mapMem_go_eq f us _ xs, mapMem_go_eq _ us _ xs]

@[simp] theorem mapMem_nil {β : Type} (f : (t : Ty) → t ∈ ([] : List Ty) → (Ty.semWith D T t).1 → β) :
    mapMem [] () f = [] := rfl

@[simp] theorem mapMem_cons {β : Type} {t : Ty} {ts : List Ty} (x : (Ty.semWith D T t).1) (xs : (Ty.semsWith D T ts).1)
    (f : (u : Ty) → u ∈ t :: ts → (Ty.semWith D T u).1 → β) :
    mapMem (t :: ts) (x, xs) f = f t List.mem_cons_self x :: mapMem ts xs fun u h => f u (List.mem_cons_of_mem _ h) := by
  show f t _ x :: mapMem.go (t :: ts) f ts _ xs = _
  rw [mapMem_go_eq f ts _ xs]

theorem length_mapMem {β : Type} : (ts : List Ty) → (x : (Ty.semsWith D T ts).1) →
    (f : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → β) → (mapMem ts x f).length = ts.length
  | [], (), _ => rfl
  | _ :: ts, (_, xs), _ => by rw [mapMem_cons, List.length_cons, length_mapMem ts xs, List.length_cons]

/-- `==` on a tuple is equality of what a function reads its values as, when it is so on each type. -/
theorem beq_iff_mapMem {β : Type} : (ts : List Ty) → (f : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → β) →
    (∀ t (m : t ∈ ts) x y, (Ty.semWith D T t).2 x y = true ↔ f t m x = f t m y) →
    (x y : (Ty.semsWith D T ts).1) → ((Ty.semsWith D T ts).2 x y = true ↔ mapMem ts x f = mapMem ts y f)
  | [], _, _, (), () => by simp [mapMem_nil]; rfl
  | t :: ts, f, h, (x, xs), (y, ys) => by
    show ((Ty.semWith D T t).2 x y && (Ty.semsWith D T ts).2 xs ys) = true ↔ _
    simp only [Bool.and_eq_true, mapMem_cons, List.cons.injEq, h t List.mem_cons_self x y,
      beq_iff_mapMem ts _ (fun t' m => h t' (List.mem_cons_of_mem _ m)) xs ys]

/-- `==` on a tuple is equality when it is so on each type. -/
theorem beq_iff_eq : (ts : List Ty) → (∀ t ∈ ts, ∀ x y, (Ty.semWith D T t).2 x y = true ↔ x = y) →
    (x y : (Ty.semsWith D T ts).1) → ((Ty.semsWith D T ts).2 x y = true ↔ x = y)
  | [], _, (), () => ⟨fun _ => rfl, fun _ => rfl⟩
  | t :: ts, h, (x, xs), (y, ys) => by
    show ((Ty.semWith D T t).2 x y && (Ty.semsWith D T ts).2 xs ys) = true ↔ _
    rw [Bool.and_eq_true, h t List.mem_cons_self x y,
      beq_iff_eq ts (fun t' m => h t' (List.mem_cons_of_mem _ m)) xs ys]
    exact ⟨fun ⟨e1, e2⟩ => e1 ▸ e2 ▸ rfl, fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩

/-- Two tuples whose values relate pairwise, each pair by the relation for its type, given with the proof that the
type is among `ts` (as `mapMem`): a relation recursing on types relates tuples and variants' fields through it. -/
def Rel2 : (ts : List Ty) → ((t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → (Ty.semWith D' T' t).1 → Prop) →
    (Ty.semsWith D T ts).1 → (Ty.semsWith D' T' ts).1 → Prop
  | [], _, (), () => True
  | t :: ts, r, (x, xs), (y, ys) => r t List.mem_cons_self x y ∧ Rel2 ts (fun t' h => r t' (List.mem_cons_of_mem _ h)) xs ys

theorem rel2_swap : {ts : List Ty} → {r : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → (Ty.semWith D' T' t).1 → Prop} →
    {r' : (t : Ty) → t ∈ ts → (Ty.semWith D' T' t).1 → (Ty.semWith D T t).1 → Prop} → (∀ t m a b, r t m a b ↔ r' t m b a) →
    (x : (Ty.semsWith D T ts).1) → (y : (Ty.semsWith D' T' ts).1) → (Rel2 ts r x y ↔ Rel2 ts r' y x)
  | [], _, _, _, (), () => Iff.rfl
  | _ :: _, _, _, h, (x, xs), (y, ys) =>
    and_congr (h _ _ x y) (rel2_swap (fun t' m => h t' (List.mem_cons_of_mem _ m)) xs ys)

/-- A tuple whose values each hold the property for their type, given with the proof that the type is among `ts`
(as `Rel2`, unary). -/
def All : (ts : List Ty) → ((t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → Prop) → (Ty.semsWith D T ts).1 → Prop
  | [], _, () => True
  | t :: ts, p, (x, xs) => p t List.mem_cons_self x ∧ All ts (fun t' h => p t' (List.mem_cons_of_mem _ h)) xs

/-- Whether every value of a tuple passes the test for its type (`All`, decided). -/
def all : (ts : List Ty) → (Ty.semsWith D T ts).1 → ((t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → Bool) → Bool
  | [], (), _ => true
  | t :: ts, (x, xs), p => p t List.mem_cons_self x && all ts xs fun t' h => p t' (List.mem_cons_of_mem _ h)

/-- `==` on related tuples agrees when it agrees on each type's related values. -/
theorem beq_rel2 : {ts : List Ty} → {r : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → (Ty.semWith D' T' t).1 → Prop} →
    (∀ t m a b a' b', r t m a b → r t m a' b' → (Ty.semWith D T t).2 a a' = (Ty.semWith D' T' t).2 b b') →
    {x x' : (Ty.semsWith D T ts).1} → {y y' : (Ty.semsWith D' T' ts).1} → Rel2 ts r x y → Rel2 ts r x' y' →
    (Ty.semsWith D T ts).2 x x' = (Ty.semsWith D' T' ts).2 y y'
  | [], _, _, (), (), (), (), _, _ => rfl
  | t :: ts, _, h, (x, xs), (x', xs'), (y, ys), (y', ys'), hr, hr' => by
    show ((Ty.semWith D T t).2 x x' && (Ty.semsWith D T ts).2 xs xs') =
      ((Ty.semWith D' T' t).2 y y' && (Ty.semsWith D' T' ts).2 ys ys')
    rw [h t _ _ _ _ _ hr.1 hr'.1, beq_rel2 (fun t' m => h t' (List.mem_cons_of_mem _ m)) hr.2 hr'.2]

/-- A relation that `==` on its left keeps relates tuples so. -/
theorem beq_rel2_left : {ts : List Ty} → {r : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → (Ty.semWith D' T' t).1 → Prop} →
    (∀ t m a a1 b, (Ty.semWith D T t).2 a a1 = true → r t m a1 b → r t m a b) →
    {x x1 : (Ty.semsWith D T ts).1} → {y : (Ty.semsWith D' T' ts).1} → (Ty.semsWith D T ts).2 x x1 = true → Rel2 ts r x1 y → Rel2 ts r x y
  | [], _, _, (), (), (), _, _ => trivial
  | t :: ts, _, h, (x, xs), (x1, xs1), (y, ys), e, hr => by
    have e : ((Ty.semWith D T t).2 x x1 && (Ty.semsWith D T ts).2 xs xs1) = true := e
    rw [Bool.and_eq_true] at e
    exact ⟨h t _ _ _ _ e.1 hr.1, beq_rel2_left (fun t' m => h t' (List.mem_cons_of_mem _ m)) e.2 hr.2⟩

theorem rel2_refl : {ts : List Ty} → {r : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → (Ty.semWith D T t).1 → Prop} →
    (∀ t m a, r t m a a) → (x : (Ty.semsWith D T ts).1) → Rel2 ts r x x
  | [], _, _, () => trivial
  | _ :: _, _, h, (x, xs) => ⟨h _ _ x, rel2_refl (fun t' m => h t' (List.mem_cons_of_mem _ m)) xs⟩

/-- A tuple related to some tuple is related to itself by a relation that holds of `a, a` whenever the first holds of
`a, b`. -/
theorem rel2_self_of : {ts : List Ty} →
    {r s : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → (Ty.semWith D T t).1 → Prop} →
    (∀ t m a b, r t m a b → s t m a a) → {x y : (Ty.semsWith D T ts).1} → Rel2 ts r x y → Rel2 ts s x x
  | [], _, _, _, (), (), _ => trivial
  | _ :: _, _, _, h, (_, _), (_, _), hr =>
    ⟨h _ _ _ _ hr.1, rel2_self_of (fun t' m => h t' (List.mem_cons_of_mem _ m)) hr.2⟩

/-- Tuples whose images under two readers agree relate value by value, when equal images of each pair of values
(with their leaves in `A` and `B`) relate them. -/
theorem rel2_of_mapMem {β γ : Type} {P Q : γ → Prop} : {ts : List Ty} →
    {f g : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → β} → {lf lg : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → List γ} →
    {r : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → (Ty.semWith D T t).1 → Prop} →
    (∀ t m x y, (∀ c ∈ lf t m x, P c) → (∀ c ∈ lg t m y, Q c) → f t m x = g t m y → r t m x y) →
    (x y : (Ty.semsWith D T ts).1) → (∀ c ∈ (Dens.mapMem ts x lf).flatten, P c) →
    (∀ c ∈ (Dens.mapMem ts y lg).flatten, Q c) → Dens.mapMem ts x f = Dens.mapMem ts y g → Dens.Rel2 ts r x y
  | [], _, _, _, _, _, _, (), (), _, _, _ => trivial
  | _ :: _, _, _, _, _, _, h, (x, xs), (y, ys), hx, hy, e => by
    simp only [Dens.mapMem_cons, List.flatten_cons, List.mem_append, List.cons.injEq] at hx hy e
    exact ⟨h _ _ x y (fun c m => hx c (.inl m)) (fun c m => hy c (.inl m)) e.1,
      rel2_of_mapMem (fun t m => h t (List.mem_cons_of_mem _ m)) xs ys (fun c m => hx c (.inr m))
        (fun c m => hy c (.inr m)) e.2⟩

/-- The leaves of two tuples, read from each value, are permutations of each other when they are so value by value. -/
theorem flatten_mapMem_perm {β : Type} : {ts : List Ty} → {f g : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → List β} →
    (∀ t m a, (f t m a).Perm (g t m a)) → (x : (Ty.semsWith D T ts).1) →
    (Dens.mapMem ts x f).flatten.Perm (Dens.mapMem ts x g).flatten
  | [], _, _, _, () => .refl _
  | _ :: _, _, _, h, (x, xs) => by
    simp only [Dens.mapMem_cons, List.flatten_cons]
    exact (h _ _ x).append (flatten_mapMem_perm (fun t m => h t (List.mem_cons_of_mem _ m)) xs)

/-- Related tuples read to lists that `Multi Q` relates, when each pair of related values does. -/
theorem flatten_mapMem_multi {β : Type} {Q : β → β → Prop} : {ts : List Ty} →
    {f g : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → List β} → {r : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → (Ty.semWith D T t).1 → Prop} →
    (∀ t m a b, r t m a b → Multi Q (f t m a) (g t m b)) → (x y : (Ty.semsWith D T ts).1) →
    Dens.Rel2 ts r x y → Multi Q (Dens.mapMem ts x f).flatten (Dens.mapMem ts y g).flatten
  | [], _, _, _, _, (), (), _ => Multi.nil
  | _ :: _, _, _, _, h, (x, xs), (y, ys), hr => by
    simp only [Dens.mapMem_cons, List.flatten_cons]
    exact (h _ _ x y hr.1).append (flatten_mapMem_multi (fun t m => h t (List.mem_cons_of_mem _ m)) xs ys hr.2)

/-- A test over a tuple's values reads related tuples alike when it reads each pair of related values alike. -/
theorem all_rel2 : {ts : List Ty} → {p q : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → Bool} →
    {r : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → (Ty.semWith D T t).1 → Prop} → (∀ t m a b, r t m a b → p t m a = q t m b) →
    {x y : (Ty.semsWith D T ts).1} → Dens.Rel2 ts r x y → Dens.all ts x p = Dens.all ts y q
  | [], _, _, _, _, (), (), _ => rfl
  | _ :: _, _, _, _, h, (x, xs), (y, ys), hr => by
    simp only [Dens.all]
    rw [h _ _ x y hr.1, all_rel2 (fun t m => h t (List.mem_cons_of_mem _ m)) hr.2]

/-- Related tuples read alike by readers that read each pair of related values alike. -/
theorem mapMem_rel2 {β : Type} : {ts : List Ty} → {f g : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → β} →
    {r : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → (Ty.semWith D T t).1 → Prop} → (∀ t m a b, r t m a b → f t m a = g t m b) →
    {x y : (Ty.semsWith D T ts).1} → Dens.Rel2 ts r x y → Dens.mapMem ts x f = Dens.mapMem ts y g
  | [], _, _, _, _, (), (), _ => rfl
  | _ :: _, _, _, _, h, (x, xs), (y, ys), hr => by
    simp only [Dens.mapMem_cons]
    rw [h _ _ x y hr.1, mapMem_rel2 (fun t m => h t (List.mem_cons_of_mem _ m)) hr.2]

/-- A tuple read by a reader that reads every value to the empty list reads to the empty list. -/
theorem flatten_mapMem_nil {β : Type} : {ts : List Ty} → {f : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → List β} →
    (∀ t m y, f t m y = []) → (x : (Ty.semsWith D T ts).1) → (Dens.mapMem ts x f).flatten = []
  | [], _, _, () => rfl
  | _ :: _, _, h, (x, xs) => by
    simp only [Dens.mapMem_cons, List.flatten_cons, h _ _ x, List.nil_append]
    exact flatten_mapMem_nil (fun t m => h t (List.mem_cons_of_mem _ m)) xs

end Dens

namespace Alts

def inj : {vs : List (Alt Ty)} → (v : Fin vs.length) → (Ty.semsWith D T (vs.get v).tys).1 → (Ty.semAltsWith D T vs).1
  | _ :: _, ⟨0, _⟩, x => .inl x
  | _ :: _, ⟨k + 1, h⟩, x => .inr (inj ⟨k, Nat.lt_of_succ_lt_succ h⟩ x)

def view : {vs : List (Alt Ty)} → (Ty.semAltsWith D T vs).1 → (v : Fin vs.length) × (Ty.semsWith D T (vs.get v).tys).1
  | [], e => nomatch e
  | _ :: _, .inl x => ⟨⟨0, by simp⟩, x⟩
  | _ :: _, .inr y => ⟨(view y).1.succ, (view y).2⟩

def proj : {vs : List (Alt Ty)} → (Ty.semAltsWith D T vs).1 → (v : Fin vs.length) → Option ((Ty.semsWith D T (vs.get v).tys).1)
  | _ :: _, .inl x, ⟨0, _⟩ => some x
  | _ :: _, .inr y, ⟨k + 1, h⟩ => proj y ⟨k, Nat.lt_of_succ_lt_succ h⟩
  | _ :: _, .inl _, ⟨_ + 1, _⟩ | _ :: _, .inr _, ⟨0, _⟩ => none

def only {a : Alt Ty} : (Ty.semAltsWith D T [a]).1 → (Ty.semsWith D T a.tys).1
  | .inl x => x

/-- A value's variant reads back its fields. -/
theorem proj_view : {vs : List (Alt Ty)} → (x : (Ty.semAltsWith D T vs).1) → proj x (view x).1 = some (view x).2
  | [], e => nomatch e
  | _ :: _, .inl _ => rfl
  | _ :: _, .inr y => proj_view y

theorem view_inj : {vs : List (Alt Ty)} → (v : Fin vs.length) → (x : (Ty.semsWith D T (vs.get v).tys).1) → (view (inj v x)).1 = v
  | _ :: _, ⟨0, _⟩, _ => rfl
  | _ :: _, ⟨k + 1, h⟩, x => by
    have := view_inj (v := ⟨k, Nat.lt_of_succ_lt_succ h⟩) x
    simp only [inj, view, this]
    rfl

/-- `==` on a declared type's values is equality of what a function reads them as, when it tells variants apart and
is so on each variant's fields. -/
theorem beq_iff_view {β : Type} : {vs : List (Alt Ty)} → (g : (v : Fin vs.length) → (Ty.semsWith D T (vs.get v).tys).1 → β) →
    (∀ v w x y, g v x = g w y → v = w) →
    (∀ v x y, (Ty.semsWith D T (vs.get v).tys).2 x y = true ↔ g v x = g v y) →
    (a b : (Ty.semAltsWith D T vs).1) →
    ((Ty.semAltsWith D T vs).2 a b = true ↔ g (view a).1 (view a).2 = g (view b).1 (view b).2)
  | [], _, _, _, a, _ => nomatch a
  | _ :: _, _, _, h2, .inl x, .inl y => h2 ⟨0, by simp⟩ x y
  | _ :: _, g, h1, h2, .inr x, .inr y =>
    beq_iff_view (fun v => g v.succ) (fun v w x y e => Fin.succ_inj.1 (h1 _ _ x y e)) (fun v => h2 v.succ) x y
  | _ :: _, g, h1, _, .inl x, .inr y => by
    show false = true ↔ _
    simp only [Bool.false_eq_true, false_iff]
    exact fun e => (Fin.succ_ne_zero _ (h1 _ _ _ _ e).symm)
  | _ :: _, g, h1, _, .inr x, .inl y => by
    show false = true ↔ _
    simp only [Bool.false_eq_true, false_iff]
    exact fun e => (Fin.succ_ne_zero _ (h1 _ _ _ _ e))

/-- `==` on a declared type's variants is equality when it is so on each variant's fields. -/
theorem beq_iff_eq : (vs : List (Alt Ty)) → (∀ a ∈ vs, ∀ x y, (Ty.semsWith D T a.tys).2 x y = true ↔ x = y) →
    (x y : (Ty.semAltsWith D T vs).1) → ((Ty.semAltsWith D T vs).2 x y = true ↔ x = y)
  | [], _, x, _ => nomatch x
  | a :: _, h, .inl x, .inl y => (h a List.mem_cons_self x y).trans ⟨congrArg Sum.inl, Sum.inl.inj⟩
  | _ :: vs, h, .inr x, .inr y =>
    (beq_iff_eq vs (fun a m => h a (List.mem_cons_of_mem _ m)) x y).trans ⟨congrArg Sum.inr, Sum.inr.inj⟩
  | _ :: _, _, .inl _, .inr _ | _ :: _, _, .inr _, .inl _ => ⟨fun e => Bool.noConfusion e, fun e => by cases e⟩

/-- Two values of declared variants that relate: the same variant, with fields related by that variant's relation. -/
def Rel2 : {vs : List (Alt Ty)} →
    ((v : Fin vs.length) → (Ty.semsWith D T (vs.get v).tys).1 → (Ty.semsWith D' T' (vs.get v).tys).1 → Prop) →
    (Ty.semAltsWith D T vs).1 → (Ty.semAltsWith D' T' vs).1 → Prop
  | [], _, x, _ => nomatch x
  | _ :: _, r, .inl x, .inl y => r ⟨0, by simp⟩ x y
  | _ :: _, r, .inr x, .inr y => Rel2 (fun v => r v.succ) x y
  | _ :: _, _, .inl _, .inr _ | _ :: _, _, .inr _, .inl _ => False

/-- A value of declared variants whose variant's fields hold that variant's property (`Rel2`, unary). -/
def All : {vs : List (Alt Ty)} → ((v : Fin vs.length) → (Ty.semsWith D T (vs.get v).tys).1 → Prop) →
    (Ty.semAltsWith D T vs).1 → Prop
  | [], _, x => nomatch x
  | _ :: _, p, .inl x => p ⟨0, by simp⟩ x
  | _ :: _, p, .inr y => All (fun v => p v.succ) y

/-- `All` reads the property at the value's variant. -/
theorem all_iff_view : {vs : List (Alt Ty)} → (p : (v : Fin vs.length) → (Ty.semsWith D T (vs.get v).tys).1 → Prop) →
    (x : (Ty.semAltsWith D T vs).1) → (All p x ↔ p (view x).1 (view x).2)
  | [], _, x => nomatch x
  | _ :: _, _, .inl _ => Iff.rfl
  | _ :: _, p, .inr y => all_iff_view (fun v => p v.succ) y

theorem rel2_swap : {vs : List (Alt Ty)} →
    {r : (v : Fin vs.length) → (Ty.semsWith D T (vs.get v).tys).1 → (Ty.semsWith D' T' (vs.get v).tys).1 → Prop} →
    {r' : (v : Fin vs.length) → (Ty.semsWith D' T' (vs.get v).tys).1 → (Ty.semsWith D T (vs.get v).tys).1 → Prop} →
    (∀ v a b, r v a b ↔ r' v b a) → (x : (Ty.semAltsWith D T vs).1) → (y : (Ty.semAltsWith D' T' vs).1) → (Rel2 r x y ↔ Rel2 r' y x)
  | [], _, _, _, x, _ => nomatch x
  | _ :: _, _, _, h, .inl x, .inl y => h ⟨0, by simp⟩ x y
  | _ :: _, _, _, h, .inr x, .inr y => rel2_swap (fun v => h v.succ) x y
  | _ :: _, _, _, _, .inl _, .inr _ | _ :: _, _, _, _, .inr _, .inl _ => Iff.rfl

theorem beq_cast {vs ws : List (Alt Ty)} (e : vs = ws) (x y : (Ty.semAltsWith D T vs).1) :
    (Ty.semAltsWith D T vs).2 x y = (Ty.semAltsWith D T ws).2 (cast (congrArg (fun vs => (Ty.semAltsWith D T vs).1) e) x)
      (cast (congrArg (fun vs => (Ty.semAltsWith D T vs).1) e) y) := by
  subst e; rfl

/-- `==` on related variants agrees when it agrees on each variant's related fields. -/
theorem beq_rel2 : {vs : List (Alt Ty)} →
    {r : (v : Fin vs.length) → (Ty.semsWith D T (vs.get v).tys).1 → (Ty.semsWith D' T' (vs.get v).tys).1 → Prop} →
    (∀ v a b a' b', r v a b → r v a' b' → (Ty.semsWith D T (vs.get v).tys).2 a a' = (Ty.semsWith D' T' (vs.get v).tys).2 b b') →
    {x : (Ty.semAltsWith D T vs).1} → {y : (Ty.semAltsWith D' T' vs).1} → {x' : (Ty.semAltsWith D T vs).1} →
    {y' : (Ty.semAltsWith D' T' vs).1} → Rel2 r x y → Rel2 r x' y' →
    (Ty.semAltsWith D T vs).2 x x' = (Ty.semAltsWith D' T' vs).2 y y'
  | [], _, _, x, _, _, _, _, _ => nomatch x
  | _ :: _, _, h, .inl _, .inl _, .inl _, .inl _, hr, hr' => h ⟨0, by simp⟩ _ _ _ _ hr hr'
  | _ :: _, _, h, .inr _, .inr _, .inr _, .inr _, hr, hr' => beq_rel2 (fun v => h v.succ) hr hr'
  | _ :: _, _, _, .inl _, .inl _, .inr _, .inr _, _, _ | _ :: _, _, _, .inr _, .inr _, .inl _, .inl _, _, _ => rfl
  | _ :: _, _, _, .inl _, .inr _, _, _, hr, _ | _ :: _, _, _, .inr _, .inl _, _, _, hr, _ => hr.elim
  | _ :: _, _, _, _, _, .inl _, .inr _, _, hr | _ :: _, _, _, _, _, .inr _, .inl _, _, hr => hr.elim

/-- A relation that `==` on its left keeps relates variants so. -/
theorem beq_rel2_left : {vs : List (Alt Ty)} →
    {r : (v : Fin vs.length) → (Ty.semsWith D T (vs.get v).tys).1 → (Ty.semsWith D' T' (vs.get v).tys).1 → Prop} →
    (∀ v a a1 b, (Ty.semsWith D T (vs.get v).tys).2 a a1 = true → r v a1 b → r v a b) →
    {x x1 : (Ty.semAltsWith D T vs).1} → {y : (Ty.semAltsWith D' T' vs).1} → (Ty.semAltsWith D T vs).2 x x1 = true → Rel2 r x1 y → Rel2 r x y
  | [], _, _, x, _, _, _, _ => nomatch x
  | _ :: _, _, h, .inl _, .inl _, .inl _, e, hr => h ⟨0, by simp⟩ _ _ _ e hr
  | _ :: _, _, h, .inr _, .inr _, .inr _, e, hr => beq_rel2_left (fun v => h v.succ) e hr
  | _ :: _, _, _, .inl _, .inr _, _, e, _ | _ :: _, _, _, .inr _, .inl _, _, e, _ => Bool.noConfusion e
  | _ :: _, _, _, .inl _, .inl _, .inr _, _, hr | _ :: _, _, _, .inr _, .inr _, .inl _, _, hr => hr.elim

theorem rel2_refl : {vs : List (Alt Ty)} →
    {r : (v : Fin vs.length) → (Ty.semsWith D T (vs.get v).tys).1 → (Ty.semsWith D T (vs.get v).tys).1 → Prop} →
    (∀ v a, r v a a) → (x : (Ty.semAltsWith D T vs).1) → Rel2 r x x
  | [], _, _, x => nomatch x
  | _ :: _, _, h, .inl x => h ⟨0, by simp⟩ x
  | _ :: _, _, h, .inr y => rel2_refl (fun v => h v.succ) y

/-- Variants related to some value are related to themselves (`Dens.rel2_self_of`). -/
theorem rel2_self_of : {vs : List (Alt Ty)} →
    {r s : (v : Fin vs.length) → (Ty.semsWith D T (vs.get v).tys).1 → (Ty.semsWith D T (vs.get v).tys).1 → Prop} →
    (∀ v a b, r v a b → s v a a) → {x y : (Ty.semAltsWith D T vs).1} → Rel2 r x y → Rel2 s x x
  | [], _, _, _, x, _, _ => nomatch x
  | _ :: _, _, _, h, .inl _, .inl _, hr => h ⟨0, by simp⟩ _ _ hr
  | _ :: _, _, _, h, .inr _, .inr _, hr => rel2_self_of (fun v => h v.succ) hr
  | _ :: _, _, _, _, .inl _, .inr _, hr | _ :: _, _, _, _, .inr _, .inl _, hr => hr.elim

/-- Values of declared variants whose images under two readers agree relate, when the readers tell variants apart and
equal images of one variant's fields (with their properties `p`, `q`) relate them. -/
theorem rel2_of_view {β : Type} : {vs : List (Alt Ty)} →
    {g g' : (v : Fin vs.length) → (Ty.semsWith D T (vs.get v).tys).1 → β} →
    {p q : (v : Fin vs.length) → (Ty.semsWith D T (vs.get v).tys).1 → Prop} →
    {r : (v : Fin vs.length) → (Ty.semsWith D T (vs.get v).tys).1 → (Ty.semsWith D T (vs.get v).tys).1 →
      Prop} →
    (∀ v w x y, g v x = g' w y → v = w) → (∀ v x y, p v x → q v y → g v x = g' v y → r v x y) →
    (a b : (Ty.semAltsWith D T vs).1) → p (Alts.view a).1 (Alts.view a).2 → q (Alts.view b).1 (Alts.view b).2 →
    g (Alts.view a).1 (Alts.view a).2 = g' (Alts.view b).1 (Alts.view b).2 → Alts.Rel2 r a b
  | [], _, _, _, _, _, _, _, a, _, _, _, _ => nomatch a
  | _ :: _, _, _, _, _, _, _, h2, .inl x, .inl y, hp, hq, e => h2 ⟨0, by simp⟩ _ _ hp hq e
  | _ :: _, _, _, _, _, _, h1, h2, .inr x, .inr y, hp, hq, e =>
    rel2_of_view (fun v w x y e => Fin.succ_inj.1 (h1 _ _ x y e)) (fun v => h2 v.succ) x y hp hq e
  | _ :: _, _, _, _, _, _, h1, _, .inl _, .inr _, _, _, e => absurd (h1 _ _ _ _ e).symm (Fin.succ_ne_zero _)
  | _ :: _, _, _, _, _, _, h1, _, .inr _, .inl _, _, _, e => absurd (h1 _ _ _ _ e) (Fin.succ_ne_zero _)

/-- Related variants read alike: what holds of each pair of related fields of one variant holds of the two values'
views. -/
theorem rel2_view {β : Type} {S : β → β → Prop} : {vs : List (Alt Ty)} →
    {F : (v : Fin vs.length) → (Ty.semsWith D T (vs.get v).tys).1 → β} →
    {G : (v : Fin vs.length) → (Ty.semsWith D' T' (vs.get v).tys).1 → β} →
    {r : (v : Fin vs.length) → (Ty.semsWith D T (vs.get v).tys).1 → (Ty.semsWith D' T' (vs.get v).tys).1 →
      Prop} →
    (∀ v a b, r v a b → S (F v a) (G v b)) → (a : (Ty.semAltsWith D T vs).1) → (b : (Ty.semAltsWith D' T' vs).1) → Alts.Rel2 r a b →
    S (F (Alts.view a).1 (Alts.view a).2) (G (Alts.view b).1 (Alts.view b).2)
  | [], _, _, _, _, a, _, _ => nomatch a
  | _ :: _, _, _, _, h, .inl x, .inl y, hr => h ⟨0, by simp⟩ _ _ hr
  | _ :: _, _, _, _, h, .inr x, .inr y, hr => rel2_view (fun v => h v.succ) x y hr
  | _ :: _, _, _, _, _, .inl _, .inr _, hr | _ :: _, _, _, _, _, .inr _, .inl _, hr => hr.elim

end Alts

/-- `==` on a declared type is equality when it is so on each variant's fields. -/
theorem Adt.beq_iff_eq {D : Dsl → List Ty → Carrier} {n : TypeName} {args : List Ty}
    (h : ∀ a ∈ TypeDecl.altsAt T n args, ∀ x y, (Ty.semsWith D T a.tys).2 x y = true ↔ x = y)
    (x y : (Ty.semWith D T (.adt n args)).1) : (Ty.semWith D T (.adt n args)).2 x y = true ↔ x = y := by
  rw [Adt.beq_toAlts, Alts.beq_iff_eq _ h]
  exact ⟨fun e => by simpa using congrArg Adt.ofAlts e, fun e => e ▸ rfl⟩

end

def Ty.ofBool (b : Bool) : Ty.bool.den T := b

/-- A `Bool` carrier value read as a `Bool`: the term is the value itself, but its type is `Bool`, so `==`, `if` and
Bool lemmas elaborate on it, which they do not on `Ty.bool.den T` (instances are found up to reducible unfolding only). -/
def Ty.toBool (b : Bool) : Bool := b

theorem bagBeq_perm {α : Type} (f : α → α → Bool) {xs xs' ys ys' : List α} (hx : xs.Perm xs') (hy : ys.Perm ys') :
    bagBeq f xs ys = bagBeq f xs' ys' := by
  simp only [bagBeq, countBy, hx.length_eq, hy.length_eq, hx.all_eq, fun z => (hx.filter (f z)).length_eq,
    fun z => (hy.filter (f z)).length_eq]

theorem Ty.deq_bag_perm (t : Ty) {xs ys : List (t.den T)} (h : xs.Perm ys) : Ty.deq T (.bag t) xs ys = true := by
  show bagBeq (Ty.deq T t) xs ys = true
  simp only [bagBeq, countBy, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  exact ⟨h.length_eq, fun x _ => (h.filter _).length_eq⟩

end Tazuna.Ir
