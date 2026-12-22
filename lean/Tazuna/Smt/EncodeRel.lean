import Tazuna.Smt.Encode
import Tazuna.Smt.Fits

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {D : Dsl → List Ty → Carrier}

/-- A tuple's values related item by item to `vals` by `r`, which gets each item's membership. -/
def RelsMem : (ts : List Ty) → (Ty.semsWith D T ts).1 → List Val →
    ((t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → Val → Prop) → Prop
  | [], _, vals, _ => vals = []
  | t :: ts, (x, xs), vals, r => ∃ v vs, vals = v :: vs ∧ r t List.mem_cons_self x v ∧
      RelsMem ts xs vs fun u h => r u (List.mem_cons_of_mem _ h)

/-- A variants' value related to constructor `k` plus its variant's position of datatype `d`, the fields by `r`. -/
def AltsRelMem (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (Ty.semAltsWith D T vs).1 → Val →
    ((a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → (Ty.semWith D T t).1 → Val → Prop) → Prop
  | k, a :: _, .inl x, v, r => ∃ vals, v = .ctor d k vals ∧ RelsMem a.tys x vals (r a List.mem_cons_self)
  | k, _ :: vs, .inr y, v, r => AltsRelMem d (k + 1) vs y v fun b h => r b (List.mem_cons_of_mem _ h)

end

/-- What an encoder step builds, claimed when it succeeds. -/
abbrev MadeOk {α : Type} (st : TermTable) (r : Except EncodeGaps α × TermTable) (P : TermTable → α → Prop) : Prop :=
  Made st r fun T e => ∀ a, e = .ok a → P T a

section
variable {L : Layout}

/-- The terms a DSL code holds are in `X`. -/
def DslCoding.Valid (X : TermTable) {s : SmtSort} : (c : DslCoding) → c.Code s → Prop
  | .closure, cc => X.AllValid cc.env
  | .name, _ => True
  | .nameEnsures, (_, cc) => X.AllValid cc.env
  | .term, x => x.Valid X

mutual
/-- A code built in `X`: the terms it holds are in `X`. A closure, run from any state whose table extends `X` on codes
built there, succeeds or fails, and what it builds is built in every table after it. -/
def Code.Valid (X : TermTable) : (t : Ty) → Code L t → Prop
  | .fn ps r, sf => ∀ (st : TermTable) ss, X.Le st → Codes.Valid st ps ss →
      MadeOk st ((sf ss).run st) fun T' sc => sc.2.Valid T' ∧ Code.Valid T' r sc.1
  | .dsl k _, c => k.coding.Valid X c
  | t, c => ∀ x, Code.sorted? t c = some x → x.Valid X
def Codes.Valid (X : TermTable) : (ts : List Ty) → Codes L ts → Prop
  | [], _ => True
  | t :: ts, (c, cs) => Code.Valid X t c ∧ Codes.Valid X ts cs
end

end

section
variable (X : TermTable) (M : SolverModel) (L : Layout)

def idVal (d : Nat) : IdV → Val
  | .fresh s i => .ctor d 0 [.int s, .str i]
  | .named s => .ctor d 1 [.str s]

def RelWith (D : Dsl → List Ty → Carrier) (dsl : (k : Dsl) → (a : List Ty) → (D k a).1 → Val → Prop) :
    (t : Ty) → (Ty.semWith D T t).1 → Val → Prop
  | .int, x, v | .span, x, v => v = .int x
  | .str, x, v => v = .str (x : Str)
  | .point _, x, v => v = .int x
  | .id, x, v => ∃ d n, L.find? .id = some (d, n) ∧ v = idVal d x
  | .bool, x, v => v = .bool x
  | .adt i a, x, v => ∃ d n, L.find? (.adt i a) = some (d, n) ∧
      AltsRelMem d 0 _ (Adt.toAlts x) v fun _ _ t _ y z => RelWith D dsl t y z
  | .tuple ts, x, v => ∃ d n vals, L.find? (.tuple ts) = some (d, n) ∧ v = .ctor d 0 vals ∧
      RelsMem ts x vals fun t _ y z => RelWith D dsl t y z
  | .bag t, xs, v => ∃ d n dt sv, L.coll? (.bag t) [t] = some (d, n, dt) ∧ sv.length = n ∧ v = slotsVal d dt sv ∧ (∀ p ∈ sv, p.2.length = 1) ∧
      ∃ ys : List (Ty.semWith D T t).1, ys.Perm xs ∧ Holds2 (fun y vs => ∃ z, vs = [z] ∧ RelWith D dsl t y z) ys sv
  | .table k w, x, v => ∃ d n dt sv, L.coll? (.table k w) [k, w] = some (d, n, dt) ∧ sv.length = n ∧ v = slotsVal d dt sv ∧
      (∀ p ∈ sv, p.2.length = 2) ∧ ∃ ys : List ((Ty.semWith D T k).1 × (Ty.semWith D T w).1), ys.Perm x.1 ∧
        Holds2 (fun e vs => ∃ zk zv, vs = [zk, zv] ∧ RelWith D dsl k e.1 zk ∧ RelWith D dsl w e.2 zv) ys sv
  | .list t, xs, v => ∃ d n dt sv, L.coll? (.list t) [t] = some (d, n, dt) ∧ sv.length = n ∧ v = slotsVal d dt sv ∧ (∀ p ∈ sv, p.2.length = 1) ∧
      Holds2 (fun y vs => ∃ z, vs = [z] ∧ RelWith D dsl t y z) xs sv
  | .dsl k a, x, v => dsl k a x v
  | .fn .., _, _ | .param _, _, _ => False
termination_by t => t.size T

abbrev RelWiths (D : Dsl → List Ty → Carrier) (dsl : (k : Dsl) → (a : List Ty) → (D k a).1 → Val → Prop)
    (ts : List Ty) (x : (Ty.semsWith D T ts).1) (vals : List Val) : Prop :=
  RelsMem ts x vals fun t _ => RelWith L D dsl t

abbrev RelWithAlts (D : Dsl → List Ty → Carrier) (dsl : (k : Dsl) → (a : List Ty) → (D k a).1 → Val → Prop) (d k : Nat)
    (vs : List (Alt Ty)) (x : (Ty.semAltsWith D T vs).1) (v : Val) : Prop :=
  AltsRelMem d k vs x v fun _ _ t _ => RelWith L D dsl t

section
variable {D : Dsl → List Ty → Carrier} {dsl : (k : Dsl) → (a : List Ty) → (D k a).1 → Val → Prop}

theorem RelWith_adt {i : Nat} {a : List Ty} {x : (Ty.semWith D T (.adt i a)).1} {v : Val} :
    RelWith L D dsl (.adt i a) x v ↔
      ∃ d n, L.find? (.adt i a) = some (d, n) ∧ RelWithAlts L D dsl d 0 _ (Adt.toAlts x) v := by
  rw [RelWith]
theorem RelWith_tuple {ts : List Ty} {x : (Ty.semWith D T (.tuple ts)).1} {v : Val} :
    RelWith L D dsl (.tuple ts) x v ↔
      ∃ d n vals, L.find? (.tuple ts) = some (d, n) ∧ v = .ctor d 0 vals ∧ RelWiths L D dsl ts x vals := by
  rw [RelWith]
theorem RelWith_int {x : (Ty.semWith D T .int).1} {v : Val} : RelWith L D dsl .int x v ↔ v = .int x := by rw [RelWith]
theorem RelWith_span {x : (Ty.semWith D T .span).1} {v : Val} : RelWith L D dsl .span x v ↔ v = .int x := by rw [RelWith]
theorem RelWith_point {u : TimeUnit} {x : (Ty.semWith D T (.point u)).1} {v : Val} :
    RelWith L D dsl (.point u) x v ↔ v = .int x := by rw [RelWith]
theorem RelWith_str {x : (Ty.semWith D T .str).1} {v : Val} : RelWith L D dsl .str x v ↔ v = .str (x : Str) := by
  rw [RelWith]
theorem RelWith_bool {x : (Ty.semWith D T .bool).1} {v : Val} : RelWith L D dsl .bool x v ↔ v = .bool x := by
  rw [RelWith]
theorem RelWith_id {x : (Ty.semWith D T .id).1} {v : Val} :
    RelWith L D dsl .id x v ↔ ∃ d n, L.find? .id = some (d, n) ∧ v = idVal d x := by rw [RelWith]
theorem RelWith_list {t : Ty} {xs : (Ty.semWith D T (.list t)).1} {v : Val} :
    RelWith L D dsl (.list t) xs v ↔ ∃ d n dt sv, L.coll? (.list t) [t] = some (d, n, dt) ∧ sv.length = n ∧
      v = slotsVal d dt sv ∧ (∀ p ∈ sv, p.2.length = 1) ∧
      Holds2 (fun y vs => ∃ z, vs = [z] ∧ RelWith L D dsl t y z) xs sv := by rw [RelWith]
theorem RelWith_bag {t : Ty} {xs : (Ty.semWith D T (.bag t)).1} {v : Val} :
    RelWith L D dsl (.bag t) xs v ↔ ∃ d n dt sv, L.coll? (.bag t) [t] = some (d, n, dt) ∧ sv.length = n ∧
      v = slotsVal d dt sv ∧ (∀ p ∈ sv, p.2.length = 1) ∧ ∃ ys : List (Ty.semWith D T t).1, ys.Perm xs ∧
        Holds2 (fun y vs => ∃ z, vs = [z] ∧ RelWith L D dsl t y z) ys sv := by rw [RelWith]
theorem RelWith_table {k w : Ty} {x : (Ty.semWith D T (.table k w)).1} {v : Val} :
    RelWith L D dsl (.table k w) x v ↔ ∃ d n dt sv, L.coll? (.table k w) [k, w] = some (d, n, dt) ∧ sv.length = n ∧
      v = slotsVal d dt sv ∧ (∀ p ∈ sv, p.2.length = 2) ∧
      ∃ ys : List ((Ty.semWith D T k).1 × (Ty.semWith D T w).1), ys.Perm x.1 ∧
        Holds2 (fun e vs => ∃ zk zv, vs = [zk, zv] ∧ RelWith L D dsl k e.1 zk ∧ RelWith L D dsl w e.2 zv) ys sv := by
  rw [RelWith]
theorem RelWith_fn {ps : List Ty} {r : Ty} {x : (Ty.semWith D T (.fn ps r)).1} {v : Val} :
    RelWith L D dsl (.fn ps r) x v ↔ False := by rw [RelWith]
theorem RelWith_param {k : Nat} {x : (Ty.semWith D T (.param k)).1} {v : Val} :
    RelWith L D dsl (.param k) x v ↔ False := by rw [RelWith]
theorem RelWith_dsl {k : Dsl} {a : List Ty} {x : (Ty.semWith D T (.dsl k a)).1} {v : Val} :
    RelWith L D dsl (.dsl k a) x v ↔ dsl k a x v := by
  rw [RelWith]

end

def RelDsl.base : (k : Dsl) → (a : List Ty) → (Dsl.base k a).1 → Val → Prop
  | .fresh, _, x, v => v = .int (Int.ofNat x)
  | _, _, _, _ => False

abbrev RelStructureFree : (t : Ty) → t.den0 T → Val → Prop := RelWith L Dsl.base RelDsl.base
abbrev RelStructureFrees : (ts : List Ty) → (Ty.semsWith Dsl.base T ts).1 → List Val → Prop := RelWiths L Dsl.base RelDsl.base
abbrev RelStructureFreeAlts (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (Ty.semAltsWith Dsl.base T vs).1 → Val → Prop :=
  RelWithAlts L Dsl.base RelDsl.base d

def CapRel {t : Ty} (f : Fun T t) (v : Val) : Prop :=
  ∃ d n vals, L.find? (.tuple f.Γ) = some (d, n) ∧ v = .ctor d 0 vals ∧ RelStructureFrees L f.Γ f.env vals

def ExternalKey.Holds {e : Ty} (key : ExternalKey) (r : ExternalRequestV T e) (vals : List Val) : Prop :=
  r.handle = key.name ∧ r.payload = key.payload ∧ r.result = key.result ∧
    r.rejection = key.rejection ∧ r.onResponse.source.site = key.response.site ∧ r.onResponse.Γ = key.response.Γ ∧
    ∃ vi ve va, vals = [vi, ve, va] ∧ RelStructureFree L r.payload r.value vi ∧ CapRel L r.onResponse va ∧
    match r.ensures.get?, key.ensures.get? with
    | none, none => ∃ d n, L.find? (.tuple []) = some (d, n) ∧ ve = .ctor d 0 []
    | some f, some sk => f.source.site = sk.site ∧ f.Γ = sk.Γ ∧ CapRel L f ve
    | _, _ => False

def _root_.Tazuna.Ir.OwnKey.Holds {e : Ty} : OwnKey → OwnRequestV T e → List Val → Prop
  | .command _ name i j a, .command name' i' j' value onResponse, vals =>
      name' = name ∧ i' = i ∧ j' = j ∧ onResponse.source.site = a.site ∧ onResponse.Γ = a.Γ ∧
      ∃ vi va, vals = [vi, va] ∧ RelStructureFree L i' value vi ∧ CapRel L onResponse va
  | .query _ name i o a, .query name' i' o' value onResponse, vals =>
      name' = name ∧ i' = i ∧ o' = o ∧ onResponse.source.site = a.site ∧ onResponse.Γ = a.Γ ∧
      ∃ vi va, vals = [vi, va] ∧ RelStructureFree L i' value vi ∧ CapRel L onResponse va
  | _, _, _ => False

def RequestRel {e : Ty} (req : RequestV T e) (v : Val) : Prop :=
  ∃ d n, L.find? (.dsl .request [e]) = some (d, n) ∧
    match req with
    | .external r => ∃ k key vals, (L.externalsOf e)[k]? = some key ∧ v = .ctor d k vals ∧ key.Holds L r vals
    | .own o => ∃ k key vals, (L.ownsOf e)[k]? = some key ∧ v = .ctor d ((L.externalsOf e).length + k) vals ∧
        key.Holds L o vals

def RelDsl.val : (k : Dsl) → (a : List Ty) → ((Dsl.val T) k a).1 → Val → Prop
  | .fresh, _, x, v => v = .int (Int.ofNat x)
  | .request, [_], x, v => RequestRel L x v
  | .rule, _, _, _ => True
  | _, _, _, _ => False

abbrev RelV : (t : Ty) → t.den T → Val → Prop := RelWith L (Dsl.val T) (RelDsl.val L)
abbrev RelVs : (ts : List Ty) → Ty.dens T ts → List Val → Prop := RelWiths L (Dsl.val T) (RelDsl.val L)
abbrev RelAlts (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → Ty.alts T vs → Val → Prop :=
  RelWithAlts L (Dsl.val T) (RelDsl.val L) d

def ClosureRel {t : Ty} (f : Fun T t) (c : ClosureCode) : Prop :=
  X.AllValid c.env ∧ f.source.site = c.key.site ∧ f.Γ = c.key.Γ ∧ RelStructureFrees L f.Γ f.env (X.dens M c.env)

def DslRel : (k : Dsl) → (a : List Ty) → (Ty.dsl k a).den T → DslCode L k a → Prop
  | .closure, [_], f, c => ClosureRel X M L f c
  | .externalCommand, [_, _, _], n, c => n = c
  | .externalQuery, [_, _], (n, f), (c, cc) => n = c ∧ ClosureRel X M L f cc
  | .command, [_, _, _, _, _], x, c => x.1.handle = c
  | .query, [_, _, _, _], x, c => x.1.handle = c
  | .ownCommand, [_, _, _, _], x, c => x.1.handle = c
  | .ownQuery, [_, _, _], x, c => x.1.handle = c
  | .callers, _, _, _ => True
  | .rule, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .rule a x (X.den M s.id)
  | .spec, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .spec a x (X.den M s.id)
  | .service, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .service a x (X.den M s.id)
  | .machine, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .machine a x (X.den M s.id)
  | .reaction, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .reaction a x (X.den M s.id)
  | .external, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .external a x (X.den M s.id)
  | .topic, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .topic a x (X.den M s.id)
  | .declared, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .declared a x (X.den M s.id)
  | .inputKind, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .inputKind a x (X.den M s.id)
  | .explore, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .explore a x (X.den M s.id)
  | .search, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .search a x (X.den M s.id)
  | .request, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .request a x (X.den M s.id)
  | .subscription, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .subscription a x (X.den M s.id)
  | .model, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .model a x (X.den M s.id)
  | .scope, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .scope a x (X.den M s.id)
  | .values, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .values a x (X.den M s.id)
  | .valuesFor, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .valuesFor a x (X.den M s.id)
  | .budgets, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .budgets a x (X.den M s.id)
  | .bound, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .bound a x (X.den M s.id)
  | .deadline, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .deadline a x (X.den M s.id)
  | .fresh, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .fresh a x (X.den M s.id)
  | .requestClosure, a, x, s => Tm.Valid X s ∧ RelDsl.val (T := T) L .requestClosure a x (X.den M s.id)
  | _, _, _, _ => False

mutual
/-- A term code is related in `X` when it is built in `X` and its value there is related, so a relation holds in every
table extending `X` (`Rel.le`). At `.fn`, the closure runs from any state whose table extends `X` on codes built there,
builds codes and a condition, and on codes related there what it builds is related in every table after it. -/
def Rel (X : TermTable) : (t : Ty) → t.den T → Code L t → Prop
  | .fn ps r, f, sf => ∀ (st : TermTable) ss, X.Le st → Codes.Valid st ps ss →
      MadeOk st ((sf ss).run st) fun T' sc => sc.2.Valid T' ∧ Code.Valid T' r sc.1 ∧
        ∀ xs, Rels st ps xs ss → T'.Holds M sc.2 → Rel T' r (f xs) sc.1
  | .list t, x, s => Tm.Valid X s ∧ RelV L (.list t) x (X.den M s.id)
  | .int, x, s => Tm.Valid X s ∧ RelV (T := T) L .int x (X.den M s.id)
  | .span, x, s => Tm.Valid X s ∧ RelV (T := T) L .span x (X.den M s.id)
  | .str, x, s => Tm.Valid X s ∧ RelV L .str x (X.den M s.id)
  | .bool, x, s => Tm.Valid X s ∧ RelV L .bool x (X.den M s.id)
  | .tuple ts, x, s => Tm.Valid X s ∧ RelV L (.tuple ts) x (X.den M s.id)
  | .adt i a, x, s => Tm.Valid X s ∧ RelV L (.adt i a) x (X.den M s.id)
  | .param k, x, s => Tm.Valid X s ∧ RelV L (.param k) x (X.den M s.id)
  | .bag t, x, s => Tm.Valid X s ∧ RelV L (.bag t) x (X.den M s.id)
  | .table k v, x, s => Tm.Valid X s ∧ RelV L (.table k v) x (X.den M s.id)
  | .point u, x, s => Tm.Valid X s ∧ RelV L (.point u) x (X.den M s.id)
  | .id, x, s => Tm.Valid X s ∧ RelV L .id x (X.den M s.id)
  | .dsl k a, x, s => DslRel X M L k a x s
def Rels (X : TermTable) : (ts : List Ty) → Ty.dens T ts → Codes L ts → Prop
  | [], _, _ => True
  | t :: ts, (x, xs), (s, ss) => Rel X t x s ∧ Rels X ts xs ss
end

end

section
variable {M : SolverModel} {L : Layout}

theorem map_down_up (t : Ty) (ht : t.isStructureFree T = true) (xs : List (t.den0 T)) :
    (xs.map (Ty.up (T := T) t ht)).map (Ty.down t ht) = xs := by
  simp [List.map_map, Function.comp_def, Ty.down_up]

/-- A tuple's relation read on values cast into `Dsl.val` is the relation on the structure-free values, item by item. -/
theorem rels_up : (ts : List Ty) → (h : (Ty.tuple ts).isStructureFree T = true) →
    (y : (Ty.semsWith Dsl.base T ts).1) → (vals : List Val) →
    (r : (t : Ty) → t ∈ ts → (Ty.semWith (Dsl.val T) T t).1 → Val → Prop) →
    (r' : (t : Ty) → t ∈ ts → (Ty.semWith Dsl.base T t).1 → Val → Prop) →
    (∀ t ht (hs : t.isStructureFree T = true) z w, r t ht (Ty.up t hs z) w ↔ r' t ht z w) →
    (RelsMem ts (Ty.up (.tuple ts) h y) vals r ↔ RelsMem ts y vals r')
  | [], _, _, _, _, _, _ => Iff.rfl
  | t :: ts, h, (y1, y2), vals, r, r', hr => by
    have h' := h
    simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Bool.and_eq_true] at h'
    have ht : t.isStructureFree T = true := h'.1
    have hts : (Ty.tuple ts).isStructureFree T = true := by rw [Ty.isStructureFree_tuple]; exact h'.2
    erw [Ty.up_tuple t ts h ht hts]
    simp only [RelsMem]
    exact exists_congr fun v => exists_congr fun vs => and_congr_right fun _ =>
      and_congr (hr t _ ht _ _) (rels_up ts hts y2 vs _ _ (fun u hu => hr u _))

/-- A variants' relation read on values cast into `Dsl.val` is the relation on the structure-free values. -/
theorem altsRel_up (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (h : Ty.isStructureFreess T vs = true) →
    (y : (Ty.semAltsWith Dsl.base T vs).1) → (v : Val) →
    (r : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → (Ty.semWith (Dsl.val T) T t).1 → Val → Prop) →
    (r' : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → (Ty.semWith Dsl.base T t).1 → Val → Prop) →
    (∀ a ha t ht (hs : t.isStructureFree T = true) z w, r a ha t ht (Ty.up t hs z) w ↔ r' a ha t ht z w) →
    (AltsRelMem d k vs (Ty.upAlts vs h y) v r ↔ AltsRelMem d k vs y v r')
  | _, [], _, y, _, _, _, _ => nomatch y
  | k, a :: vs, h, .inl x, v, r, r', hr => by
    have ha : (Ty.tuple a.tys).isStructureFree T = true := by
      rw [Ty.isStructureFree_tuple]; simp only [Ty.isStructureFreess_cons, Bool.and_eq_true] at h; exact h.1
    erw [Ty.upAlts_inl a vs h ha x]
    simp only [AltsRelMem]
    exact exists_congr fun vals => and_congr_right fun _ => rels_up a.tys ha _ vals _ _ (fun t ht => hr a _ t ht)
  | k, a :: vs, h, .inr y, v, r, r', hr => by
    have hvs : Ty.isStructureFreess T vs = true := by
      simp only [Ty.isStructureFreess_cons, Bool.and_eq_true] at h; exact h.2
    erw [Ty.upAlts_inr a vs h hvs y]
    simp only [AltsRelMem]
    exact altsRel_up d (k + 1) vs hvs y v _ _ (fun b hb => hr b _)

/-- A structure-free value's relation, read on the value cast into `Dsl.val`, is its relation as it is. -/
theorem relV_up_iff : (t : Ty) → (h : t.isStructureFree T = true) → (y : t.den0 T) → (v : Val) →
    (RelV (T := T) L t (Ty.up t h y) v ↔ RelStructureFree L t y v)
  | .int, _, _, _ | .str, _, _, _ | .point _, _, _, _ | .id, _, _, _ | .dsl .fresh _, _, _, _
  | .span, _, _, _ | .bool, _, _, _ => by
    constructor <;> intro hv <;> simp only [RelV, RelStructureFree, RelWith] at hv ⊢ <;> exact hv
  | .adt i a, h, y, v => by
    refine (RelWith_adt L).trans (Iff.trans ?_ (RelWith_adt L).symm)
    rw [Ty.up_adt, Adt.toAlts_ofAlts]
    exact exists_congr fun d => exists_congr fun n => and_congr_right fun _ =>
      altsRel_up d 0 _ _ _ v _ _ (fun _ _ t _ hs z w => relV_up_iff t hs z w)
  | .tuple ts, h, y, v => by
    refine (RelWith_tuple L).trans (Iff.trans ?_ (RelWith_tuple L).symm)
    exact exists_congr fun d => exists_congr fun n => exists_congr fun vals => and_congr_right fun _ =>
      and_congr_right fun _ => rels_up ts h y vals _ _ (fun t _ hs z w => relV_up_iff t hs z w)
  | .bag t, h, xs, v => by
    have ht : t.isStructureFree T = true := by simpa using h
    unfold RelV RelStructureFree; rw [RelWith, RelWith]
    constructor
    · rintro ⟨d, n, dt, sv, h1, h3, h4, h5, ys, hp, hh⟩
      rw [Ty.up_bag t h ht] at hp
      refine ⟨d, n, dt, sv, h1, h3, h4, h5, ys.map (Ty.down t ht), ?_, ?_⟩
      · have := hp.map (Ty.down t ht)
        erw [map_down_up t ht] at this
        exact this
      · exact forall2_map _ (fun y vs ⟨z, hz, hyz⟩ =>
          ⟨z, hz, (relV_up_iff t ht _ z).1 (by rw [Ty.up_down]; exact hyz)⟩) hh
    · rintro ⟨d, n, dt, sv, h1, h3, h4, h5, ys, hp, hh⟩
      rw [Ty.up_bag t h ht]
      exact ⟨d, n, dt, sv, h1, h3, h4, h5, ys.map (Ty.up t ht), hp.map _,
        forall2_map _ (fun y vs ⟨z, hz, hyz⟩ => ⟨z, hz, (relV_up_iff t ht _ z).2 hyz⟩) hh⟩
  | .list t, h, xs, v => by
    have ht : t.isStructureFree T = true := by simpa using h
    unfold RelV RelStructureFree; rw [RelWith, RelWith]
    constructor
    · rintro ⟨d, n, dt, sv, h1, h3, h4, h5, hh⟩
      rw [Ty.up_list t h ht] at hh
      refine ⟨d, n, dt, sv, h1, h3, h4, h5, ?_⟩
      have := forall2_map (R := fun y vs => ∃ z, vs = [z] ∧ RelV L t y z)
        (R' := fun y vs => ∃ z, vs = [z] ∧ RelStructureFree L t y z) (Ty.down t ht)
        (fun y vs ⟨z, hz, hyz⟩ => ⟨z, hz, (relV_up_iff t ht _ z).1 (by rw [Ty.up_down]; exact hyz)⟩) hh
      erw [map_down_up t ht] at this
      exact this
    · rintro ⟨d, n, dt, sv, h1, h3, h4, h5, hh⟩
      rw [Ty.up_list t h ht]
      exact ⟨d, n, dt, sv, h1, h3, h4, h5,
        forall2_map _ (fun y vs ⟨z, hz, hyz⟩ => ⟨z, hz, (relV_up_iff t ht _ z).2 hyz⟩) hh⟩
  | .table k w, h, x, v => by
    have h' := h
    simp only [Ty.isStructureFree_table, Bool.and_eq_true] at h'
    have hk : k.isStructureFree T = true := h'.1
    have hw : w.isStructureFree T = true := h'.2
    unfold RelV RelStructureFree; rw [RelWith, RelWith]
    constructor
    · rintro ⟨d, n, dt, sv, h1, h3, h4, h5, ys, hp, hh⟩
      rw [Ty.up_table k w h hk hw] at hp
      let dn : k.den T × w.den T → k.den0 T × w.den0 T := fun p => (Ty.down k hk p.1, Ty.down w hw p.2)
      refine ⟨d, n, dt, sv, h1, h3, h4, h5, ys.map dn, ?_, ?_⟩
      · have := hp.map dn
        rwa [List.map_map, show dn ∘ (fun p : k.den0 T × w.den0 T => (Ty.up k hk p.1, Ty.up w hw p.2)) = id from
          funext fun p => by simp [dn, Ty.down_up], List.map_id] at this
      · exact forall2_map dn (fun e vs ⟨zk, zv, hz, h1, h2⟩ => ⟨zk, zv, hz,
          (relV_up_iff k hk _ zk).1 (by show RelV L k (Ty.up k hk (Ty.down k hk e.1)) zk; rw [Ty.up_down]; exact h1),
          (relV_up_iff w hw _ zv).1 (by show RelV L w (Ty.up w hw (Ty.down w hw e.2)) zv; rw [Ty.up_down]; exact h2)⟩) hh
    · rintro ⟨d, n, dt, sv, h1, h3, h4, h5, ys, hp, hh⟩
      let up : k.den0 T × w.den0 T → k.den T × w.den T := fun p => (Ty.up k hk p.1, Ty.up w hw p.2)
      refine ⟨d, n, dt, sv, h1, h3, h4, h5, ys.map up, ?_, ?_⟩
      · rw [Ty.up_table k w h hk hw]; exact hp.map _
      · exact forall2_map up (fun e vs ⟨zk, zv, hz, h1, h2⟩ =>
          ⟨zk, zv, hz, (relV_up_iff k hk _ zk).2 h1, (relV_up_iff w hw _ zv).2 h2⟩) hh
  | .fn .., _, _, _ | .param _, _, _, _ => by
    constructor <;> intro hv <;> simp only [RelV, RelStructureFree, RelWith] at hv
  | .dsl .request _, h, _, _ => by simp at h
  | .dsl .spec _, _, _, _ | .dsl .service _, _, _, _ | .dsl .command _, _, _, _
  | .dsl .query _, _, _, _ | .dsl .ownCommand _, _, _, _ | .dsl .ownQuery _, _, _, _ | .dsl .machine _, _, _, _ | .dsl .reaction _, _, _, _
  | .dsl .external _, _, _, _ | .dsl .externalCommand _, _, _, _ | .dsl .externalQuery _, _, _, _
  | .dsl .topic _, _, _, _ | .dsl .declared _, _, _, _ | .dsl .inputKind _, _, _, _ | .dsl .explore _, _, _, _ | .dsl .search _, _, _, _ | .dsl .subscription _, _, _, _
  | .dsl .model _, _, _, _ | .dsl .scope _, _, _, _ | .dsl .values _, _, _, _ | .dsl .valuesFor _, _, _, _ | .dsl .bound _, _, _, _ | .dsl .deadline _, _, _, _
  | .dsl .closure _, _, _, _ | .dsl .requestClosure _, _, _, _ => by
    constructor <;> intro hv <;> simp [RelV, RelStructureFree, RelWith, RelDsl.val, RelDsl.base] at hv
termination_by t => t.size T

theorem relV_up (t : Ty) (h : t.isStructureFree T = true) (y : t.den0 T) (v : Val)
    (hv : RelV (T := T) L t (Ty.up t h y) v) : RelStructureFree L t y v := (relV_up_iff t h y v).1 hv

theorem relStructureFree_up (t : Ty) (h : t.isStructureFree T = true) (y : t.den0 T) (v : Val)
    (hv : RelStructureFree L t y v) : RelV (T := T) L t (Ty.up t h y) v := (relV_up_iff t h y v).2 hv

theorem relVs_up_iff (ts : List Ty) (h : (Ty.tuple ts).isStructureFree T = true) (y : (Ty.semsWith Dsl.base T ts).1)
    (vals : List Val) : RelVs (T := T) L ts (Ty.up (.tuple ts) h y) vals ↔ RelStructureFrees L ts y vals :=
  rels_up ts h y vals _ _ (fun t _ hs z w => relV_up_iff t hs z w)

theorem relVs_up (ts : List Ty) (h : (Ty.tuple ts).isStructureFree T = true) (y : (Ty.semsWith Dsl.base T ts).1)
    (vals : List Val) (hv : RelVs (T := T) L ts (Ty.up (.tuple ts) h y) vals) : RelStructureFrees L ts y vals :=
  (relVs_up_iff ts h y vals).1 hv

theorem relStructureFrees_up (ts : List Ty) (h : (Ty.tuple ts).isStructureFree T = true)
    (y : (Ty.semsWith Dsl.base T ts).1) (vals : List Val) (hv : RelStructureFrees L ts y vals) :
    RelVs (T := T) L ts (Ty.up (.tuple ts) h y) vals :=
  (relVs_up_iff ts h y vals).2 hv

end

/-! ### Reading a value under an extended table

A type within `T` means the same carrier under `T.push d` (`Ty.semWith_push`); `Ty.pullV` casts a value along it, and
`relWith_pull` says the encoding relation does not see the cast. -/

section push
variable {L : Layout} {D : Dsl → List Ty → Carrier} (d : CheckedDecl T.size)

/-- A value read under `T` as the same value read under `T.push d`. -/
def Ty.pullV {t : Ty} (h : t.within T.size = true) (y : (Ty.semWith D T t).1) : (Ty.semWith D (T.push d) t).1 :=
  cast (congrArg Sigma.fst (Ty.semWith_push d h)).symm y

/-- A value read under `T.push d` as the same value read under `T`. -/
def Ty.pushV {t : Ty} (h : t.within T.size = true) (x : (Ty.semWith D (T.push d) t).1) : (Ty.semWith D T t).1 :=
  cast (congrArg Sigma.fst (Ty.semWith_push d h)) x

def Ty.pullAlts {vs : List (Alt Ty)} (h : ∀ a ∈ vs, ∀ u ∈ a.tys, u.within T.size = true)
    (y : (Ty.semAltsWith D T vs).1) : (Ty.semAltsWith D (T.push d) vs).1 :=
  cast (congrArg Sigma.fst (Ty.semAltsWith_push d h)).symm y

@[simp] theorem Ty.pushV_pullV {t : Ty} (h : t.within T.size = true) (y : (Ty.semWith D T t).1) :
    Ty.pushV d h (Ty.pullV d h y) = y := by simp [Ty.pushV, Ty.pullV]

theorem Ty.map_pushV_pullV {t : Ty} (h : t.within T.size = true) (ys : List (Ty.semWith D T t).1) :
    (ys.map (Ty.pullV d h)).map (Ty.pushV d h) = ys := by
  simp [List.map_map, Function.comp_def]

@[simp] theorem Ty.pullV_pushV {t : Ty} (h : t.within T.size = true) (x : (Ty.semWith D (T.push d) t).1) :
    Ty.pullV d h (Ty.pushV d h x) = x := by simp [Ty.pushV, Ty.pullV]

theorem Ty.pullV_tuple {t : Ty} {ts : List Ty} (h : (Ty.tuple (t :: ts)).within T.size = true)
    (ht : t.within T.size = true) (hts : (Ty.tuple ts).within T.size = true) (y : (Ty.semWith D T (.tuple (t :: ts))).1) :
    Ty.pullV d h y = ((Ty.pullV d ht y.1, Ty.pullV d hts y.2) : (Ty.semWith D (T.push d) (.tuple (t :: ts))).1) := by
  obtain ⟨a, b⟩ := y
  unfold Ty.pullV; exact cast_prod _ _ _ a b

theorem Ty.pullV_list {t : Ty} (h : (Ty.list t).within T.size = true) (ht : t.within T.size = true)
    (ys : (Ty.semWith D T (.list t)).1) : Ty.pullV d h ys = ys.map (Ty.pullV d ht) := by
  unfold Ty.pullV; exact cast_list _ _ ys

theorem Ty.pullV_bag {t : Ty} (h : (Ty.bag t).within T.size = true) (ht : t.within T.size = true)
    (ys : (Ty.semWith D T (.bag t)).1) : Ty.pullV d h ys = ys.map (Ty.pullV d ht) := by
  unfold Ty.pullV; exact cast_list _ _ ys

theorem Ty.pullV_table {k w : Ty} (h : (Ty.table k w).within T.size = true) (hk : k.within T.size = true)
    (hw : w.within T.size = true) (y : (Ty.semWith D T (.table k w)).1) :
    (Ty.pullV d h y).1 = y.1.map fun p => (Ty.pullV d hk p.1, Ty.pullV d hw p.2) := by
  unfold Ty.pullV
  exact cast_table_val _ _ _ _ (Ty.semWith_push d hk).symm (Ty.semWith_push d hw).symm _ y

theorem Ty.pullAlts_inl (a : Alt Ty) (vs : List (Alt Ty)) (h : ∀ b ∈ a :: vs, ∀ u ∈ b.tys, u.within T.size = true)
    (ha : (Ty.tuple a.tys).within T.size = true) (y : (Ty.semsWith D T a.tys).1) :
    Ty.pullAlts d h (.inl y) = .inl (Ty.pullV d ha y) := by
  unfold Ty.pullAlts Ty.pullV
  exact cast_sumL _ (congrArg Sigma.fst (Ty.semAltsWith_push d fun b hb => h b (List.mem_cons_of_mem _ hb))).symm _ y

theorem Ty.pullAlts_inr (a : Alt Ty) (vs : List (Alt Ty)) (h : ∀ b ∈ a :: vs, ∀ u ∈ b.tys, u.within T.size = true)
    (hvs : ∀ b ∈ vs, ∀ u ∈ b.tys, u.within T.size = true) (y : (Ty.semAltsWith D T vs).1) :
    Ty.pullAlts d h (.inr y) = .inr (Ty.pullAlts d hvs y) := by
  unfold Ty.pullAlts
  exact cast_sumR (congrArg Sigma.fst (Ty.semWith_push (D := D) d (t := .tuple a.tys)
    (Ty.within_tuple.2 (h a List.mem_cons_self)))).symm _ _ y

/-- A declared type's value pulled to `T.push d` is its variants' value pulled, read at the same variants. -/
theorem Ty.pullV_adt {i : Nat} {args : List Ty} (h : (Ty.adt i args).within T.size = true)
    (y : (Ty.semWith D T (.adt i args)).1) :
    Adt.toAlts (Ty.pullV d h y) =
      cast (congrArg (fun vs => (Ty.semAltsWith D (T.push d) vs).1)
        (TypeDecl.altsAt_push d (by simp only [Ty.within, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1) args).symm)
        (Ty.pullAlts d (TypeDecl.altsAt_within h) (Adt.toAlts y)) := by
  simp only [Adt.toAlts, Ty.pullV, Ty.pullAlts, cast_cast]

theorem altsRelMem_cast {dsl : (k : Dsl) → (a : List Ty) → (D k a).1 → Val → Prop} {T' : TypeTable} (dd k : Nat)
    {vs vs' : List (Alt Ty)} (e : vs = vs') (x : (Ty.semAltsWith D T' vs).1) (v : Val) :
    AltsRelMem dd k vs' (cast (congrArg (fun vs => (Ty.semAltsWith D T' vs).1) e) x) v
        (fun _ _ t _ => RelWith (T := T') L D dsl t) ↔
      AltsRelMem dd k vs x v (fun _ _ t _ => RelWith (T := T') L D dsl t) := by
  subst e; exact Iff.rfl

theorem rels_pull : (ts : List Ty) → (h : (Ty.tuple ts).within T.size = true) →
    (y : (Ty.semsWith D T ts).1) → (vals : List Val) →
    (r : (t : Ty) → t ∈ ts → (Ty.semWith D (T.push d) t).1 → Val → Prop) →
    (r' : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → Val → Prop) →
    (∀ t ht (hw : t.within T.size = true) z w, r t ht (Ty.pullV d hw z) w ↔ r' t ht z w) →
    (RelsMem ts (Ty.pullV d h y) vals r ↔ RelsMem ts y vals r')
  | [], _, _, _, _, _, _ => Iff.rfl
  | t :: ts, h, (y1, y2), vals, r, r', hr => by
    have h' := Ty.within_tuple.1 h
    have ht : t.within T.size = true := h' t List.mem_cons_self
    have hts : (Ty.tuple ts).within T.size = true := Ty.within_tuple.2 fun u hu => h' u (List.mem_cons_of_mem _ hu)
    erw [Ty.pullV_tuple d h ht hts]
    simp only [RelsMem]
    exact exists_congr fun v => exists_congr fun vs => and_congr_right fun _ =>
      and_congr (hr t _ ht _ _) (rels_pull ts hts y2 vs _ _ (fun u hu => hr u _))

theorem altsRel_pull (dd : Nat) : (k : Nat) → (vs : List (Alt Ty)) →
    (h : ∀ a ∈ vs, ∀ u ∈ a.tys, u.within T.size = true) →
    (y : (Ty.semAltsWith D T vs).1) → (v : Val) →
    (r : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → (Ty.semWith D (T.push d) t).1 → Val → Prop) →
    (r' : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → (Ty.semWith D T t).1 → Val → Prop) →
    (∀ a ha t ht (hw : t.within T.size = true) z w, r a ha t ht (Ty.pullV d hw z) w ↔ r' a ha t ht z w) →
    (AltsRelMem dd k vs (Ty.pullAlts d h y) v r ↔ AltsRelMem dd k vs y v r')
  | _, [], _, y, _, _, _, _ => nomatch y
  | k, a :: vs, h, .inl x, v, r, r', hr => by
    have ha : (Ty.tuple a.tys).within T.size = true := Ty.within_tuple.2 (h a List.mem_cons_self)
    erw [Ty.pullAlts_inl d a vs h ha x]
    simp only [AltsRelMem]
    exact exists_congr fun vals => and_congr_right fun _ => rels_pull d a.tys ha _ vals _ _ (fun t ht => hr a _ t ht)
  | k, a :: vs, h, .inr y, v, r, r', hr => by
    have hvs : ∀ b ∈ vs, ∀ u ∈ b.tys, u.within T.size = true := fun b hb => h b (List.mem_cons_of_mem _ hb)
    erw [Ty.pullAlts_inr d a vs h hvs y]
    simp only [AltsRelMem]
    exact altsRel_pull dd (k + 1) vs hvs y v _ _ (fun b hb => hr b _)

/-- The encoding relation of a type within `T` does not see the table pushed past it. -/
theorem relWith_pull {dsl : (k : Dsl) → (a : List Ty) → (D k a).1 → Val → Prop} : (t : Ty) →
    (h : t.within T.size = true) → (y : (Ty.semWith D T t).1) → (v : Val) →
    (RelWith (T := T.push d) L D dsl t (Ty.pullV d h y) v ↔ RelWith (T := T) L D dsl t y v)
  | .int, _, _, _ => by rw [RelWith_int, RelWith_int]; exact Iff.rfl
  | .span, _, _, _ => by rw [RelWith_span, RelWith_span]; exact Iff.rfl
  | .point _, _, _, _ => by rw [RelWith_point, RelWith_point]; exact Iff.rfl
  | .str, _, _, _ => by rw [RelWith_str, RelWith_str]; exact Iff.rfl
  | .bool, _, _, _ => by rw [RelWith_bool, RelWith_bool]; exact Iff.rfl
  | .id, _, _, _ => by rw [RelWith_id, RelWith_id]; exact Iff.rfl
  | .dsl _ _, _, _, _ => by rw [RelWith_dsl, RelWith_dsl]; exact Iff.rfl
  | .fn _ _, _, _, _ => by rw [RelWith_fn, RelWith_fn]
  | .param _, _, _, _ => by rw [RelWith_param, RelWith_param]
  | .adt i a, h, y, v => by
    have hi : i < T.size := by simp only [Ty.within, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    refine (RelWith_adt L).trans (Iff.trans ?_ (RelWith_adt L).symm)
    rw [Ty.pullV_adt]
    refine exists_congr fun dd => exists_congr fun n => ?_
    refine and_congr_right fun _ => ?_
    refine (altsRelMem_cast dd 0 (TypeDecl.altsAt_push d hi a).symm _ v).trans ?_
    exact altsRel_pull d dd 0 _ _ _ v _ _ (fun _ _ t _ hw z w => relWith_pull t hw z w)
  | .tuple ts, h, y, v => by
    refine (RelWith_tuple L).trans (Iff.trans ?_ (RelWith_tuple L).symm)
    exact exists_congr fun dd => exists_congr fun n => exists_congr fun vals => and_congr_right fun _ =>
      and_congr_right fun _ => rels_pull d ts h y vals _ _ (fun t _ hw z w => relWith_pull t hw z w)
  | .bag t, h, ys, v => by
    have ht : t.within T.size = true := by simpa [Ty.within] using h
    rw [RelWith_bag, RelWith_bag]
    constructor
    · rintro ⟨dd, n, dt, sv, h1, h3, h4, h5, zs, hp, hh⟩
      rw [Ty.pullV_bag d h ht] at hp
      refine ⟨dd, n, dt, sv, h1, h3, h4, h5, zs.map (Ty.pushV d ht), ?_, ?_⟩
      · have := hp.map (Ty.pushV d ht)
        erw [Ty.map_pushV_pullV d ht] at this
        exact this
      · exact forall2_map _ (fun z vs ⟨u, hu, hzu⟩ =>
          ⟨u, hu, (relWith_pull t ht _ u).1 (by rw [Ty.pullV_pushV]; exact hzu)⟩) hh
    · rintro ⟨dd, n, dt, sv, h1, h3, h4, h5, zs, hp, hh⟩
      rw [Ty.pullV_bag d h ht]
      exact ⟨dd, n, dt, sv, h1, h3, h4, h5, zs.map (Ty.pullV d ht), hp.map _,
        forall2_map _ (fun z vs ⟨u, hu, hzu⟩ => ⟨u, hu, (relWith_pull t ht _ u).2 hzu⟩) hh⟩
  | .list t, h, ys, v => by
    have ht : t.within T.size = true := by simpa [Ty.within] using h
    rw [RelWith_list, RelWith_list, Ty.pullV_list d h ht]
    constructor
    · rintro ⟨dd, n, dt, sv, h1, h3, h4, h5, hh⟩
      refine ⟨dd, n, dt, sv, h1, h3, h4, h5, ?_⟩
      have := forall2_map (R := fun z vs => ∃ u, vs = [u] ∧ RelWith (T := T.push d) L D dsl t z u)
        (R' := fun z vs => ∃ u, vs = [u] ∧ RelWith (T := T) L D dsl t z u) (Ty.pushV d ht)
        (fun z vs ⟨u, hu, hzu⟩ => ⟨u, hu, (relWith_pull t ht _ u).1 (by rw [Ty.pullV_pushV]; exact hzu)⟩) hh
      erw [Ty.map_pushV_pullV d ht] at this
      exact this
    · rintro ⟨dd, n, dt, sv, h1, h3, h4, h5, hh⟩
      exact ⟨dd, n, dt, sv, h1, h3, h4, h5,
        forall2_map _ (fun z vs ⟨u, hu, hzu⟩ => ⟨u, hu, (relWith_pull t ht _ u).2 hzu⟩) hh⟩
  | .table k w, h, y, v => by
    have h' : k.within T.size = true ∧ w.within T.size = true := by simpa [Ty.within] using h
    have hk := h'.1
    have hw := h'.2
    rw [RelWith_table, RelWith_table, Ty.pullV_table d h hk hw]
    let pl : (Ty.semWith D T k).1 × (Ty.semWith D T w).1 → (Ty.semWith D (T.push d) k).1 × (Ty.semWith D (T.push d) w).1 :=
      fun p => (Ty.pullV d hk p.1, Ty.pullV d hw p.2)
    let ps : (Ty.semWith D (T.push d) k).1 × (Ty.semWith D (T.push d) w).1 → (Ty.semWith D T k).1 × (Ty.semWith D T w).1 :=
      fun p => (Ty.pushV d hk p.1, Ty.pushV d hw p.2)
    have hps : ∀ p, ps (pl p) = p := fun p => by simp [ps, pl]
    constructor
    · rintro ⟨dd, n, dt, sv, h1, h3, h4, h5, zs, hp, hh⟩
      refine ⟨dd, n, dt, sv, h1, h3, h4, h5, zs.map ps, ?_, ?_⟩
      · have := hp.map ps
        rwa [List.map_map, show ps ∘ pl = id from funext hps, List.map_id] at this
      · exact forall2_map ps (fun e vs ⟨zk, zv, hz, h1, h2⟩ => ⟨zk, zv, hz,
          (relWith_pull k hk _ zk).1 (by simp only [ps, Ty.pullV_pushV]; exact h1),
          (relWith_pull w hw _ zv).1 (by simp only [ps, Ty.pullV_pushV]; exact h2)⟩) hh
    · rintro ⟨dd, n, dt, sv, h1, h3, h4, h5, zs, hp, hh⟩
      exact ⟨dd, n, dt, sv, h1, h3, h4, h5, zs.map pl, hp.map _,
        forall2_map pl (fun e vs ⟨zk, zv, hz, h1, h2⟩ =>
          ⟨zk, zv, hz, (relWith_pull k hk _ zk).2 h1, (relWith_pull w hw _ zv).2 h2⟩) hh⟩
termination_by t => t.size T

end push

section
variable {M : SolverModel} {L : Layout} {X : TermTable}
open TermTable

theorem EncM.run_bind {α β : Type} (y : EncM α) (f : α → EncM β) (st : TermTable) :
    (y >>= f).run st = match y.run st with
      | (.ok a, st') => (f a).run st'
      | (.error e, st') => (.error e, st') := by
  simp only [bind, ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, StateT.bind]
  rcases y st with ⟨_ | _, _⟩ <;> rfl

theorem placedB_run {α : Type} (pl : SpecPlace) (x : EncM α) (st : TermTable) :
    (placedB pl x).run st = (((x.run st).1).mapError (EncodeGaps.at pl), (x.run st).2) := rfl

/-- Some model: a claim that holds in every model gives its facts that read no model from this one. -/
def SolverModel.arbitrary : SolverModel :=
  ⟨fun _ => .bool false, id, id, fun _ _ _ v => v, fun _ => .bool false, fun _ _ => 0, fun _ => .bool false,
    fun _ _ => .bool false, fun _ => .bool false⟩

/-- A claim for every model from one claim per model: what a run builds reads no model. -/
theorem Made.forall_models {α : Type} {st : TermTable} {r : α × TermTable} {P : SolverModel → TermTable → α → Prop}
    (h : ∀ M, Made st r (P M)) : Made st r fun T a => ∀ M, P M T a :=
  ⟨(h SolverModel.arbitrary).1, fun T hT M => (h M).2 T hT⟩

theorem Made.mapM {α β : Type} {f : α → B β} {R : α → TermTable → β → Prop} : {st : TermTable} → (xs : List α) →
    (∀ x ∈ xs, ∀ st' : TermTable, st.Le st' → Made st' (f x st') (R x)) →
    Made st (xs.mapM f st) fun X ys => Forall2 (fun x y => R x X y) xs ys
  | st, [], _ => by rw [List.mapM_nil]; exact Made.pure' fun _ _ => trivial
  | st, x :: xs, h => by
    rw [List.mapM_cons]
    refine Made.bind' (h x List.mem_cons_self st (TermTable.Le.refl _)) fun y st1 h1 hy => ?_
    refine Made.bind' (Made.mapM xs fun z hz st' h' => h z (List.mem_cons_of_mem _ hz) st' (h1.trans h'))
      fun ys st2 h2 hys => Made.pure' fun X hX => ⟨hy X (h2.trans hX), hys X hX⟩

theorem Made.flatMapM_loop {α β : Type} {f : α → B (List β)} {R : α → TermTable → List β → Prop} :
    {st : TermTable} → (xs : List α) → (acc : List (List β)) →
    (∀ x ∈ xs, ∀ st' : TermTable, st.Le st' → Made st' (f x st') (R x)) →
    Made st (List.flatMapM.loop f xs acc st) fun X ys => ∃ yss, Forall2 (fun x y => R x X y) xs yss ∧
      ys = (acc.reverse ++ yss).flatten
  | st, [], acc, _ => by
    simp only [List.flatMapM.loop]
    exact Made.pure' fun _ _ => ⟨[], trivial, by simp⟩
  | st, x :: xs, acc, h => by
    simp only [List.flatMapM.loop]
    refine Made.bind' (h x List.mem_cons_self st (TermTable.Le.refl _)) fun y st1 h1 hy => ?_
    have hr := Made.flatMapM_loop xs (y :: acc) fun z hz st' h' => h z (List.mem_cons_of_mem _ hz) st' (h1.trans h')
    exact hr.mono fun X ys hX ⟨yss, hf, he⟩ => ⟨y :: yss, ⟨hy X ((Made.le hr).trans hX), hf⟩, by simp [he]⟩

theorem Made.flatMapM {α β : Type} {f : α → B (List β)} {R : α → TermTable → List β → Prop} {st : TermTable}
    (xs : List α) (h : ∀ x ∈ xs, ∀ st' : TermTable, st.Le st' → Made st' (f x st') (R x)) :
    Made st (xs.flatMapM f st) fun X ys => ∃ yss, Forall2 (fun x y => R x X y) xs yss ∧ ys = yss.flatten :=
  (Made.flatMapM_loop xs [] h).mono fun _ _ _ ⟨yss, hf, he⟩ => ⟨yss, hf, by simpa using he⟩

namespace MadeOk
variable {α β : Type} {st : TermTable} {P Q : TermTable → α → Prop}

theorem bind {R : TermTable → β → Prop} {y : EncM α} {f : α → EncM β} (hy : MadeOk st (y.run st) P)
    (hf : ∀ a st', st.Le st' → (∀ T, st'.Le T → P T a) → MadeOk st' ((f a).run st') R) :
    MadeOk st ((y >>= f).run st) R := by
  rw [EncM.run_bind]
  revert hy
  generalize y.run st = r
  obtain ⟨e, st1⟩ := r
  intro hy
  cases e with
  | error e => exact ⟨hy.1, fun _ _ a h => nomatch h⟩
  | ok a =>
    have h := hf a st1 hy.1 fun T hT => hy.2 T hT a rfl
    exact ⟨hy.1.trans h.1, h.2⟩

theorem ofB {x : B α} (hx : Made st (x st) P) : MadeOk st ((monadLift x : EncM α).run st) P :=
  ⟨hx.1, fun T hT a h => by cases h; exact hx.2 T hT⟩

theorem pure {a : α} (h : ∀ T, st.Le T → P T a) : MadeOk st ((Pure.pure a : EncM α).run st) P :=
  ⟨TermTable.Le.refl _, fun T hT b hb => by cases hb; exact h T hT⟩

theorem throw {e : EncodeGaps} : MadeOk st ((throw e : EncM α).run st) P :=
  ⟨TermTable.Le.refl _, fun _ _ _ h => nomatch h⟩

theorem ofExcept {e : Except EncodeGaps α} (h : ∀ a, e = .ok a → ∀ T, st.Le T → P T a) :
    MadeOk st ((monadLift e : EncM α).run st) P :=
  ⟨TermTable.Le.refl _, fun T hT a ha => h a ha T hT⟩

theorem mono {r : Except EncodeGaps α × TermTable} (h : MadeOk st r P) (hq : ∀ T a, r.2.Le T → P T a → Q T a) :
    MadeOk st r Q :=
  ⟨h.1, fun T hT a ha => hq T a hT (h.2 T hT a ha)⟩

theorem mapM {β' : Type} {f : α → EncM β'} {R : α → TermTable → β' → Prop} : {st : TermTable} → (xs : List α) →
    (∀ x ∈ xs, ∀ st' : TermTable, st.Le st' → MadeOk st' ((f x).run st') (R x)) →
    MadeOk st ((xs.mapM f).run st) fun X ys => Forall2 (fun x y => R x X y) xs ys
  | st, [], _ => by
    rw [List.mapM_nil]
    exact MadeOk.pure fun _ _ => trivial
  | st, x :: xs, h => by
    rw [List.mapM_cons]
    refine MadeOk.bind (h x List.mem_cons_self st (TermTable.Le.refl _)) fun y st1 h1 hy => ?_
    refine MadeOk.bind (mapM xs fun z hz st' h' => h z (List.mem_cons_of_mem _ hz) st' (h1.trans h')) fun ys st2 h2 hys =>
      MadeOk.pure fun X hX => ⟨hy X (h2.trans hX), hys X hX⟩

theorem bothB_run {β' : Type} (x : EncM α) (y : EncM β') (st : TermTable) :
    (Smt.bothB x y).run st = (bothE (x.run st).1 (y.run (x.run st).2).1, (y.run (x.run st).2).2) := rfl

/-- Both run, the second from where the first ends whatever the first gives. -/
theorem bothB {β' : Type} {Q : TermTable → β' → Prop} {x : EncM α} {y : EncM β'} (hx : MadeOk st (x.run st) P)
    (hy : ∀ st', st.Le st' → MadeOk st' (y.run st') Q) :
    MadeOk st ((Smt.bothB x y).run st) fun X ab => P X ab.1 ∧ Q X ab.2 := by
  rw [bothB_run]
  have h2 := hy _ hx.1
  refine ⟨hx.1.trans h2.1, fun X hX ab hab => ?_⟩
  obtain ⟨a, b⟩ := ab
  obtain ⟨ha, hb⟩ := bothE_ok.1 hab
  exact ⟨hx.2 X (h2.1.trans hX) a ha, h2.2 X hX b hb⟩

theorem placedB {pl : SpecPlace} {x : EncM α} (h : MadeOk st (x.run st) P) : MadeOk st ((Smt.placedB pl x).run st) P := by
  rw [placedB_run]
  refine ⟨h.1, fun X hX a ha => h.2 X hX a ?_⟩
  revert ha; cases (x.run st).1 <;> simp [Except.mapError]

theorem of_map {γ : Type} {f : α → γ} {x : EncM α} {P : TermTable → γ → Prop}
    (h : MadeOk st ((f <$> x).run st) P) : MadeOk st (x.run st) fun X a => P X (f a) := by
  have e : (f <$> x).run st = (((x.run st).1).map f, (x.run st).2) := by
    simp only [ExceptT.run_map]; rfl
  rw [e] at h
  exact ⟨h.1, fun T hT a ha => h.2 T hT (f a) (by rw [ha]; rfl)⟩

theorem map {γ : Type} {f : α → γ} {x : EncM α} {P : TermTable → γ → Prop}
    (h : MadeOk st (x.run st) fun X a => P X (f a)) : MadeOk st ((f <$> x).run st) P := by
  have e : (f <$> x).run st = (((x.run st).1).map f, (x.run st).2) := by
    simp only [ExceptT.run_map]; rfl
  rw [e]
  refine ⟨h.1, fun T hT c hc => ?_⟩
  have h2 := h.2 T hT
  revert hc h2
  cases (x.run st).1 with
  | ok a => intro hc h2; simp only [Except.map, Except.ok.injEq] at hc; subst hc; exact h2 a rfl
  | error _ => intro hc; simp [Except.map] at hc

theorem and {r : Except EncodeGaps α × TermTable} (h1 : MadeOk st r P) (h2 : MadeOk st r Q) :
    MadeOk st r fun X a => P X a ∧ Q X a :=
  ⟨h1.1, fun T hT a ha => ⟨h1.2 T hT a ha, h2.2 T hT a ha⟩⟩

theorem forall_models {P : SolverModel → TermTable → α → Prop} {r : Except EncodeGaps α × TermTable}
    (h : ∀ M, MadeOk st r (P M)) : MadeOk st r fun X a => ∀ M, P M X a :=
  (Made.forall_models h).mono fun _ _ _ h a ha M => h M a ha

/-- A run's claim for any inputs joined with its claims under each condition: one run, the meaning only where the
condition (say, a related closure) holds. -/
theorem forall_imp {ι : Sort _} {C : ι → Prop} {P : ι → TermTable → α → Prop} {r : Except EncodeGaps α × TermTable}
    (hq : MadeOk st r Q) (hp : ∀ i, C i → MadeOk st r (P i)) :
    MadeOk st r fun X a => Q X a ∧ ∀ i, C i → P i X a :=
  ⟨hq.1, fun T hT a ha => ⟨hq.2 T hT a ha, fun i hi => (hp i hi).2 T hT a ha⟩⟩

end MadeOk

/-- A claim on what a run that gathers every gap gives, where it gives a value. -/
def MadeAll {ε α : Type} (st : TermTable) (r : Except (List ε) α × TermTable) (P : TermTable → α → Prop) : Prop :=
  Made st r fun X e => ∀ a, e = .ok a → P X a

namespace MadeAll
variable {α β : Type} {st : TermTable} {P : TermTable → α → Prop}

theorem singleB {x : EncM α} (h : MadeOk st (x.run st) P) : MadeAll st (Smt.singleB x st) P := by
  show Made st ((x.run >>= fun r => Pure.pure (single r)) st) _
  refine Made.bind' h fun r st1 h1 hr => Made.pure' fun X hX a ha => ?_
  cases r with
  | ok b => exact hr X hX a (by simpa [single, Except.mapError] using ha)
  | error _ => simp [single, Except.mapError] at ha

theorem bothAll {ε : Type} {Q : TermTable → β → Prop} {x : B (Except (List ε) α)} {y : B (Except (List ε) β)}
    (hx : MadeAll st (x st) P) (hy : ∀ st', st.Le st' → MadeAll st' (y st') Q) :
    MadeAll st (Smt.bothAll x y st) fun X ab => P X ab.1 ∧ Q X ab.2 := by
  show Made st ((x >>= fun a => y >>= fun b => Pure.pure (both a b)) st) _
  refine Made.bind' hx fun a st1 h1 ha => Made.bind' (hy st1 h1) fun b st2 h2 hb => Made.pure' fun X hX ab hab => ?_
  cases a <;> cases b <;> simp only [both, reduceCtorEq] at hab
  cases hab
  exact ⟨ha X (h2.trans hX) _ rfl, hb X hX _ rfl⟩

theorem pure {ε : Type} {e : Except (List ε) α} (h : ∀ a, e = .ok a → ∀ T, st.Le T → P T a) :
    MadeAll st ((Pure.pure e : B _) st) P :=
  Made.pure' fun T hT a ha => h a ha T hT

theorem map {ε γ : Type} {f : α → γ} {x : B (Except (List ε) α)} {R : TermTable → γ → Prop}
    (h : MadeAll st (x st) fun X a => R X (f a)) : MadeAll st ((x >>= fun r => Pure.pure (f <$> r)) st) R := by
  refine Made.bind' h fun r st1 h1 hr => Made.pure' fun X hX c hc => ?_
  cases r with
  | ok a => simp only [Functor.map, Except.map, Except.ok.injEq] at hc; subst hc; exact hr X hX a rfl
  | error _ => simp [Functor.map, Except.map] at hc

theorem mono {ε : Type} {Q : TermTable → α → Prop} {r : Except (List ε) α × TermTable} (h : MadeAll st r P)
    (hq : ∀ T a, r.2.Le T → P T a → Q T a) : MadeAll st r Q :=
  Made.mono h fun T _ hT he a ha => hq T a hT (he a ha)

theorem run_bind {ε : Type} (y : ExceptT (List ε) B α) (f : α → ExceptT (List ε) B β) (st : TermTable) :
    (y >>= f).run st = match y.run st with
      | (.ok a, st') => (f a).run st'
      | (.error e, st') => (.error e, st') := by
  simp only [bind, ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, StateT.bind]
  rcases y st with ⟨_ | _, _⟩ <;> rfl

/-- `bind` in `ExceptT (List ε) B`, the monad that collects every gap. -/
theorem bindE {ε : Type} {R : TermTable → β → Prop} {y : ExceptT (List ε) B α} {f : α → ExceptT (List ε) B β}
    (hy : MadeAll st (y.run st) P)
    (hf : ∀ a st', st.Le st' → (∀ T, st'.Le T → P T a) → MadeAll st' ((f a).run st') R) :
    MadeAll st ((y >>= f).run st) R := by
  rw [run_bind]
  revert hy
  generalize y.run st = r
  obtain ⟨e, st1⟩ := r
  intro hy
  cases e with
  | error e => exact ⟨hy.1, fun _ _ a h => nomatch h⟩
  | ok a =>
    have h := hf a st1 hy.1 fun T hT => hy.2 T hT a rfl
    exact ⟨hy.1.trans h.1, h.2⟩

theorem ofExcept {ε : Type} {e : Except (List ε) α} (h : ∀ a, e = .ok a → ∀ T, st.Le T → P T a) :
    MadeAll st ((monadLift e : ExceptT (List ε) B α).run st) P :=
  ⟨TermTable.Le.refl _, fun T hT a ha => h a ha T hT⟩

theorem pureE {ε : Type} {a : α} (h : ∀ T, st.Le T → P T a) :
    MadeAll st ((Pure.pure a : ExceptT (List ε) B α).run st) P :=
  ⟨TermTable.Le.refl _, fun T hT b hb => by cases hb; exact h T hT⟩

theorem throwE {ε : Type} {e : List ε} : MadeAll st ((throw e : ExceptT (List ε) B α).run st) P :=
  ⟨TermTable.Le.refl _, fun _ _ _ h => nomatch h⟩

end MadeAll

/-- Each item built, every one meaning what `P` says of it. -/
theorem PerItem.ofMemAllB_made {ε α : Type} {β : α → Type} {P : TermTable → (x : α) → β x → Prop} :
    {xs : List α} → (f : (x : α) → x ∈ xs → B (Except (List ε) (β x))) → {st : TermTable} →
    (∀ x h (st' : TermTable), st.Le st' → MadeAll st' (f x h st') fun X b => P X x b) →
    MadeAll st (PerItem.ofMemAllB f st) fun X p => ∀ q ∈ p.toSigma, P X q.1 q.2
  | [], _, _, _ => MadeAll.pure fun a ha _ _ q hq => by cases ha; simp [PerItem.toSigma] at hq
  | x :: xs, f, st, h => by
    simp only [PerItem.ofMemAllB]
    refine MadeAll.map (MadeAll.mono (MadeAll.bothAll (h x _ st (TermTable.Le.refl _)) fun st' h' =>
      PerItem.ofMemAllB_made _ fun y hy st'' h'' => h y _ st'' (h'.trans h'')) fun T p _ hp => ?_)
    intro q hq
    simp only [PerItem.toSigma, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hp.1
    · exact hp.2 q hq

theorem rel_placed {pl : SpecPlace} : {t : Ty} → {x : t.den T} → {c : Code L t} → Rel M L X t x c →
    Rel M L X t x (Code.placed pl t c)
  | .fn _ _, _, f, h => fun st ss hX hs => by
    have h' := h st ss hX hs
    simp only [Code.placed]
    rw [placedB_run]
    revert h'
    generalize ExceptT.run (f ss) st = r
    obtain ⟨e, st'⟩ := r
    intro h'
    exact ⟨h'.1, fun T' hT a hok => h'.2 T' hT a (by cases e <;> simp_all [Except.mapError])⟩
  | .dsl _ _, _, _, h | .list _, _, _, h | .int, _, _, h | .str, _, _, h | .tuple _, _, _, h | .adt .., _, _, h
  | .param _, _, _, h | .bag _, _, _, h | .table .., _, _, h | .point _, _, _, h | .id, _, _, h | .span, _, _, h
  | .bool, _, _, h => h

theorem Code.Valid.placed {pl : SpecPlace} : {t : Ty} → {c : Code L t} → Code.Valid X t c →
    Code.Valid X t (Code.placed pl t c)
  | .fn _ _, _, h => fun st ss hX hs => MadeOk.placedB (h st ss hX hs)
  | .dsl _ _, _, h | .list _, _, h | .int, _, h | .str, _, h | .tuple _, _, h | .adt .., _, h
  | .param _, _, h | .bag _, _, h | .table .., _, h | .point _, _, h | .id, _, h | .span, _, h
  | .bool, _, h => h

theorem rel_sorted? : {t : Ty} → {s : Code L t} → {x : Tm (L.sort t)} → Code.sorted? t s = some x → (v : t.den T) →
    (Rel M L X t v s ↔ x.Valid X ∧ RelV L t v (X.den M x.id))
  | .fn .., _, _, h, _ => nomatch h
  | .dsl k _, _, _, h, _ => by
    simp only [RelV, RelWith_dsl]
    cases k <;> simp only [Code.sorted?, Dsl.coding, DslCoding.sorted?, reduceCtorEq] at h <;> cases h <;>
      first | exact Iff.rfl | exact ⟨fun h => h.elim, fun h => h.2⟩
  | .list _, _, _, h, _ | .int, _, _, h, _ | .str, _, _, h, _ | .tuple _, _, _, h, _ | .adt .., _, _, h, _
  | .param _, _, _, h, _ | .bag _, _, _, h, _ | .table .., _, _, h, _ | .point _, _, _, h, _ | .id, _, _, h, _
  | .span, _, _, h, _ | .bool, _, _, h, _ => by
    cases h; rw [Rel]

theorem rel_sorted {t : Ty} {s : Code L t} {h : t.termCoded = true} (v : t.den T) :
    Rel M L X t v s ↔ (Code.sorted t s h).Valid X ∧ RelV L t v (X.den M (Code.sorted t s h).id) :=
  rel_sorted? Code.sorted?_eq v

theorem rel_ofSorted? : {t : Ty} → {x : Tm (L.sort t)} → {s : Code L t} → Code.ofSorted? t x = some s → (v : t.den T) →
    (Rel M L X t v s ↔ x.Valid X ∧ RelV L t v (X.den M x.id))
  | .fn .., _, _, h, _ => nomatch h
  | .dsl k _, _, _, h, _ => by
    simp only [RelV, RelWith_dsl]
    cases k <;> simp only [Code.ofSorted?, Dsl.coding, DslCoding.ofSorted?, reduceCtorEq] at h <;> cases h <;>
      first | exact Iff.rfl | exact ⟨fun h => h.elim, fun h => h.2⟩
  | .list _, _, _, h, _ | .int, _, _, h, _ | .str, _, _, h, _ | .tuple _, _, _, h, _ | .adt .., _, _, h, _
  | .param _, _, _, h, _ | .bag _, _, _, h, _ | .table .., _, _, h, _ | .point _, _, _, h, _ | .id, _, _, h, _
  | .span, _, _, h, _ | .bool, _, _, h, _ => by
    cases h; rw [Rel]

theorem rel_ofSorted {t : Ty} {x : Tm (L.sort t)} {h : t.termCoded = true} (v : t.den T) :
    Rel M L X t v (Code.ofSorted t x h) ↔ x.Valid X ∧ RelV L t v (X.den M x.id) :=
  rel_ofSorted? Code.ofSorted?_some v

theorem sorted?_of_ofSorted? : {t : Ty} → {x : Tm (L.sort t)} → {s : Code L t} → Code.ofSorted? t x = some s →
    Code.sorted? t s = some x
  | .fn .., _, _, h => nomatch h
  | .dsl k _, _, _, h => by
    cases k <;> simp only [Code.ofSorted?, Dsl.coding, DslCoding.ofSorted?, reduceCtorEq] at h <;> cases h <;> rfl
  | .list _, _, _, h | .int, _, _, h | .str, _, _, h | .tuple _, _, _, h | .adt .., _, _, h
  | .param _, _, _, h | .bag _, _, _, h | .table .., _, _, h | .point _, _, _, h | .id, _, _, h
  | .span, _, _, h | .bool, _, _, h => by cases h; rfl

theorem DslCoding.Valid.le {X' : TermTable} (hle : X.Le X') {s : SmtSort} : {c : DslCoding} → {x : c.Code s} →
    c.Valid X x → c.Valid X' x
  | .closure, _, h => TermTable.AllValid.le h hle
  | .name, _, _ => trivial
  | .nameEnsures, (_, _), h => TermTable.AllValid.le h hle
  | .term, _, h => Tm.Valid.le h hle

theorem Code.Valid.sorted : {t : Ty} → {c : Code L t} → {x : Tm (L.sort t)} → Code.Valid X t c →
    Code.sorted? t c = some x → x.Valid X
  | .fn .., _, _, _, hx => nomatch hx
  | .dsl k _, _, _, h, hx => by
    cases k <;> simp only [Code.sorted?, Dsl.coding, DslCoding.sorted?, reduceCtorEq] at hx <;> cases hx <;> exact h
  | .list _, _, _, h, hx | .int, _, _, h, hx | .str, _, _, h, hx | .tuple _, _, _, h, hx
  | .adt .., _, _, h, hx | .param _, _, _, h, hx | .bag _, _, _, h, hx | .table .., _, _, h, hx
  | .point _, _, _, h, hx | .id, _, _, h, hx | .span, _, _, h, hx | .bool, _, _, h, hx => h _ hx

theorem Code.valid_of_sorted : {t : Ty} → {c : Code L t} → {x : Tm (L.sort t)} → Code.sorted? t c = some x →
    x.Valid X → Code.Valid X t c
  | .fn .., _, _, hx, _ => nomatch hx
  | .dsl k _, _, _, hx, h => by
    cases k <;> simp only [Code.sorted?, Dsl.coding, DslCoding.sorted?, reduceCtorEq] at hx <;> cases hx <;> exact h
  | .list _, _, _, hx, h | .int, _, _, hx, h | .str, _, _, hx, h | .tuple _, _, _, hx, h
  | .adt .., _, _, hx, h | .param _, _, _, hx, h | .bag _, _, _, hx, h | .table .., _, _, hx, h
  | .point _, _, _, hx, h | .id, _, _, hx, h | .span, _, _, hx, h | .bool, _, _, hx, h => fun _ hy => by
    rw [hx] at hy; cases hy; exact h

theorem Code.Valid.le {X' : TermTable} (hle : X.Le X') : {t : Ty} → {c : Code L t} → Code.Valid X t c →
    Code.Valid X' t c
  | .fn .., _, h => fun st ss hX hs => h st ss (hle.trans hX) hs
  | .dsl k _, _, h => DslCoding.Valid.le (c := k.coding) hle h
  | .list _, _, h | .int, _, h | .str, _, h | .tuple _, _, h
  | .adt .., _, h | .param _, _, h | .bag _, _, h | .table .., _, h
  | .point _, _, h | .id, _, h | .span, _, h | .bool, _, h => fun x hx => (h x hx).le hle

theorem Codes.Valid.le {X' : TermTable} (hle : X.Le X') : {ts : List Ty} → {cs : Codes L ts} → Codes.Valid X ts cs →
    Codes.Valid X' ts cs
  | [], _, _ => trivial
  | _ :: _, _, ⟨h1, h2⟩ => ⟨h1.le hle, Codes.Valid.le hle h2⟩

variable (L) in
/-- A code whose terms are in `u`: the plain code with one proof. -/
abbrev CodeIn (ty : Ty) := In (α := Code L ty) (Code.Valid · ty)

instance {ty : Ty} : Stays (α := Code L ty) (Code.Valid · ty) := ⟨fun h hle => h.le hle⟩

theorem dslRel_valid {k : Dsl} {a : List Ty} {x : (Ty.dsl k a).den T} {c : DslCode L k a} (h : DslRel X M L k a x c) :
    k.coding.Valid X c := by
  cases k
  all_goals first
    | exact h.1
    | exact trivial
    | (match a, x, c, h with
       | [_], _, _, h => exact h.1
       | [], _, _, h => exact h.elim
       | _ :: _ :: _, _, _, h => exact h.elim)
    | (match a, x, c, h with
       | [_, _], (_, _), (_, _), h => exact h.2.1
       | [], _, _, h | [_], _, _, h | _ :: _ :: _ :: _, _, _, h => exact h.elim)
    | exact h.elim

theorem rel_valid : {t : Ty} → {x : t.den T} → {c : Code L t} → Rel M L X t x c → Code.Valid X t c
  | .fn .., _, _, h => fun st ss hX hs => (h st ss hX hs).mono fun _ _ _ h' => ⟨h'.1, h'.2.1⟩
  | .dsl .., _, _, h => dslRel_valid h
  | .list _, x, _, h | .int, x, _, h | .str, x, _, h | .tuple _, x, _, h
  | .adt .., x, _, h | .param _, x, _, h | .bag _, x, _, h | .table .., x, _, h
  | .point _, x, _, h | .id, x, _, h | .span, x, _, h | .bool, x, _, h => fun _ hy => ((rel_sorted? hy x).1 h).1

theorem codes_valid_ofItems : {ts : List Ty} → {xs : SlotItems (ts.map L.sort)} → {ss : Codes L ts} →
    Codes.ofItems? ts xs = some ss → xs.Valid X → Codes.Valid X ts ss
  | [], (), _, _, _ => trivial
  | t :: ts, (x, xs), ss, h, hv => by
    cases hx : Code.ofSorted? t x with
    | none => simp [Codes.ofItems?, hx] at h
    | some s =>
      cases hy : Codes.ofItems? (L := L) ts xs with
      | none => simp [Codes.ofItems?, hx, hy] at h
      | some ss' =>
        simp only [Codes.ofItems?, hx, hy, bind, Option.bind, pure] at h
        cases h
        exact ⟨Code.valid_of_sorted (sorted?_of_ofSorted? hx) hv.1, codes_valid_ofItems hy hv.2⟩

theorem codes_valid_append : {a b : List Ty} → {s : Codes L a} → {t : Codes L b} → Codes.Valid X a s →
    Codes.Valid X b t → Codes.Valid X (a ++ b) (Codes.append s t)
  | [], _, (), _, _, h => h
  | _ :: _, _, (_, _), _, h1, h2 => ⟨h1.1, codes_valid_append h1.2 h2⟩

theorem closureRel_le {X' : TermTable} {t : Ty} {f : Fun T t} {c : ClosureCode} (hle : X.Le X')
    (h : ClosureRel X M L f c) : ClosureRel X' M L f c := by
  obtain ⟨hv, h1, h2, h3⟩ := h
  refine ⟨hv.le hle, h1, h2, ?_⟩
  have : X'.dens M c.env = X.dens M c.env := by
    simp only [TermTable.dens]
    exact List.map_congr_left fun x hx => den_le hle M (hv x hx).1
  rw [this]; exact h3

theorem dslRel_le {X' : TermTable} (hle : X.Le X') : {k : Dsl} → {a : List Ty} → {x : (Ty.dsl k a).den T} →
    {c : DslCode L k a} → DslRel X M L k a x c → DslRel X' M L k a x c := by
  intro k a x c h
  have tm : ∀ {s : SmtSort} {P : Val → Prop} {y : Tm s}, y.Valid X ∧ P (X.den M y.id) → y.Valid X' ∧ P (X'.den M y.id) :=
    fun h => ⟨h.1.le hle, by rw [den_le hle M h.1.1]; exact h.2⟩
  cases k
  all_goals first
    | exact tm h
    | (match a, x, c, h with
       | [_], _, _, h => exact closureRel_le hle h
       | [], _, _, h => exact h.elim
       | _ :: _ :: _, _, _, h => exact h.elim)
    | (match a, x, c, h with
       | [_, _], (_, _), (_, _), h => exact ⟨h.1, closureRel_le hle h.2⟩
       | [], _, _, h | [_], _, _, h | _ :: _ :: _ :: _, _, _, h => exact h.elim)
    | (match a, x, c, h with
       | [_, _, _], _, _, h => exact h
       | [], _, _, h | [_], _, _, h | [_, _], _, _, h | _ :: _ :: _ :: _ :: _, _, _, h => exact h.elim)
    | (match a, x, c, h with
       | [_, _, _, _], _, _, h => exact h
       | [], _, _, h | [_], _, _, h | [_, _], _, _, h | [_, _, _], _, _, h | _ :: _ :: _ :: _ :: _ :: _, _, _, h => exact h.elim)
    | (match a, x, c, h with
       | [_, _, _, _, _], _, _, h => exact h
       | [], _, _, h | [_], _, _, h | [_, _], _, _, h | [_, _, _], _, _, h | [_, _, _, _], _, _, h
       | _ :: _ :: _ :: _ :: _ :: _ :: _, _, _, h => exact h.elim)
    | exact h

mutual
theorem Rel.le {X' : TermTable} (hle : X.Le X') : {t : Ty} → {x : t.den T} → {c : Code L t} → Rel M L X t x c →
    Rel M L X' t x c
  | .fn _ _, _, _, h => fun st ss hX hs => h st ss (hle.trans hX) hs
  | .dsl _ _, _, _, h => dslRel_le hle h
  | .list _, _, _, h | .int, _, _, h | .str, _, _, h | .tuple _, _, _, h | .adt .., _, _, h
  | .param _, _, _, h | .bag _, _, _, h | .table .., _, _, h | .point _, _, _, h | .id, _, _, h | .span, _, _, h
  | .bool, _, _, h => ⟨h.1.le hle, by rw [den_le hle M h.1.1]; exact h.2⟩
theorem Rels.le {X' : TermTable} (hle : X.Le X') : {ts : List Ty} → {xs : Ty.dens T ts} → {cs : Codes L ts} →
    Rels M L X ts xs cs → Rels M L X' ts xs cs
  | [], _, _, _ => trivial
  | _ :: _, _, _, ⟨h1, h2⟩ => ⟨Rel.le hle h1, Rels.le hle h2⟩
end

theorem Codes.Valid.allValid : {ts : List Ty} → {ss : Codes L ts} → {xs : List (Σ s, Tm s)} → Codes.Valid X ts ss →
    Codes.sorted? ts ss = some xs → X.AllValid xs
  | [], (), _, _, h => by cases h; intro _ h; nomatch h
  | t :: ts, (s, ss), xs, ⟨h1, h2⟩, h => by
    cases hx : Code.sorted? t s with
    | none => simp [Codes.sorted?, hx] at h
    | some x =>
      cases hy : Codes.sorted? ts ss with
      | none => simp [Codes.sorted?, hx, hy] at h
      | some ys =>
        simp only [Codes.sorted?, hx, hy, bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        intro y hy'
        rcases List.mem_cons.1 hy' with rfl | hy'
        · exact h1.sorted hx
        · exact Codes.Valid.allValid h2 hy y hy'

theorem rels_sorted : {ts : List Ty} → {ss : Codes L ts} → {xs : List (Σ s, Tm s)} → Codes.sorted? ts ss = some xs →
    (vs : Ty.dens T ts) → Rels M L X ts vs ss → RelVs L ts vs (X.dens M xs)
  | [], (), _, h, _, _ => by cases h; rfl
  | t :: ts, (s, ss), xs, h, (v, vs), ⟨h1, h2⟩ => by
    cases hx : Code.sorted? t s with
    | none => simp [Codes.sorted?, hx] at h
    | some x =>
      cases hy : Codes.sorted? ts ss with
      | none => simp [Codes.sorted?, hx, hy] at h
      | some ys =>
        simp only [Codes.sorted?, hx, hy, bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        exact ⟨_, _, rfl, ((rel_sorted? hx v).1 h1).2, rels_sorted hy vs h2⟩

theorem rels_ofItems : {ts : List Ty} → {xs : SlotItems (ts.map L.sort)} → {ss : Codes L ts} →
    Codes.ofItems? ts xs = some ss → (vs : Ty.dens T ts) → xs.Valid X → RelVs L ts vs (xs.dens X M) →
    Rels M L X ts vs ss
  | [], (), _, _, _, _, _ => trivial
  | t :: ts, (x, xs), ss, h, (v, vs), hvx, hr => by
    cases hx : Code.ofSorted? t x with
    | none => simp [Codes.ofItems?, hx] at h
    | some s =>
      cases hy : Codes.ofItems? (L := L) ts xs with
      | none => simp [Codes.ofItems?, hx, hy] at h
      | some ss' =>
        simp only [Codes.ofItems?, hx, hy, bind, Option.bind, pure] at h
        cases h
        obtain ⟨w, ws, e, h1, h2⟩ := hr
        simp only [SlotItems.dens, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨(rel_ofSorted? hx v).2 ⟨hvx.1, h1⟩, rels_ofItems hy vs hvx.2 h2⟩

theorem var_rel : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → (ρ : Ty.dens T Γ) → (σ : Codes L Γ) →
    Rels M L X Γ ρ σ → Rel M L X t (v.get ρ) (v.code σ)
  | _ :: _, _, .here, (_, _), (_, _), h => h.1
  | _ :: _, _, .there v, (_, _), (_, _), h => var_rel v _ _ h.2

theorem var_valid : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → {σ : Codes L Γ} → Codes.Valid X Γ σ →
    Code.Valid X t (v.code σ)
  | _ :: _, _, .here, (_, _), h => h.1
  | _ :: _, _, .there v, (_, _), h => var_valid v h.2

theorem rels_append : {a b : List Ty} → (x : Ty.dens T a) → (y : Ty.dens T b) → (s : Codes L a) → (t : Codes L b) →
    Rels M L X a x s → Rels M L X b y t → Rels M L X (a ++ b) (Dens.append x y) (Codes.append s t)
  | [], _, (), _, (), _, _, h => h
  | _ :: _, _, (_, _), _, (_, _), _, h1, h2 => ⟨h1.1, rels_append _ _ _ _ h1.2 h2⟩

theorem tt_made {st : TermTable} : Made st (tt st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = .bool true :=
  B.lit_made true

end

section
variable (M : SolverModel) (L : Layout)

mutual
/-- At `.fn`, as `Rel`: the closure runs from any state whose table extends `X` on codes built there. -/
def FRel (X : TermTable) : (t : Ty) → t.den T → Fitting T t → Code L t → Prop
  | .fn ps r, f, φ, sf => ∀ (st : TermTable) ss, X.Le st → Codes.Valid st ps ss →
      MadeOk st ((sf ss).run st) fun T' sc => ∀ xs φs, Rels M L st ps xs ss → FRels st ps xs φs ss →
        (T'.Holds M sc.2 ↔ (φ xs φs).1) ∧ (T'.Holds M sc.2 → FRel T' r (f xs) (φ xs φs).2 sc.1)
  | .dsl _ _, _, _, _ | .list _, _, _, _ | .int, _, _, _ | .str, _, _, _ | .tuple _, _, _, _ | .adt .., _, _, _
  | .param _, _, _, _ | .bag _, _, _, _ | .table .., _, _, _ | .point _, _, _, _ | .id, _, _, _ | .span, _, _, _ | .bool, _, _, _ => True
def FRels (X : TermTable) : (ts : List Ty) → Ty.dens T ts → Fittings T ts → Codes L ts → Prop
  | [], _, _, _ => True
  | t :: ts, (x, xs), (φ, φs), (s, ss) => FRel X t x φ s ∧ FRels X ts xs φs ss
end

end

section
variable {M : SolverModel} {L : Layout} {X : TermTable}

theorem frel_of_notFn : {t : Ty} → t.isFn = false → (x : t.den T) → (φ : Fitting T t) → (s : Code L t) →
    FRel M L X t x φ s
  | .fn .., h, _, _, _ => nomatch h
  | .dsl _ _, _, _, _, _ | .list _, _, _, _, _ | .int, _, _, _, _ | .str, _, _, _, _ | .tuple _, _, _, _, _
  | .adt .., _, _, _, _ | .param _, _, _, _, _ | .bag _, _, _, _, _ | .table .., _, _, _, _ | .point _, _, _, _, _
  | .id, _, _, _, _ | .span, _, _, _, _ | .bool, _, _, _, _ => trivial

theorem FRel.le {X' : TermTable} (hle : X.Le X') : {t : Ty} → {x : t.den T} → {φ : Fitting T t} → {c : Code L t} →
    FRel M L X t x φ c → FRel M L X' t x φ c
  | .fn .., _, _, _, h => fun st ss hX hs => h st ss (hle.trans hX) hs
  | .dsl _ _, _, _, _, h | .list _, _, _, _, h | .int, _, _, _, h | .str, _, _, _, h | .tuple _, _, _, _, h
  | .adt .., _, _, _, h | .param _, _, _, _, h | .bag _, _, _, _, h | .table .., _, _, _, h | .point _, _, _, _, h
  | .id, _, _, _, h | .span, _, _, _, h | .bool, _, _, _, h => h

theorem FRels.le {X' : TermTable} (hle : X.Le X') : {ts : List Ty} → {xs : Ty.dens T ts} → {φs : Fittings T ts} →
    {cs : Codes L ts} → FRels M L X ts xs φs cs → FRels M L X' ts xs φs cs
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, _, ⟨h1, h2⟩ => ⟨FRel.le hle h1, FRels.le hle h2⟩

theorem frel_placed {pl : SpecPlace} : {t : Ty} → {x : t.den T} → {φ : Fitting T t} → {c : Code L t} →
    FRel M L X t x φ c → FRel M L X t x φ (Code.placed pl t c)
  | .fn _ _, _, _, f, h => fun st ss hX hs => by
    have h' := h st ss hX hs
    simp only [Code.placed]
    rw [placedB_run]
    revert h'
    generalize ExceptT.run (f ss) st = r
    obtain ⟨e, st'⟩ := r
    intro h'
    exact ⟨h'.1, fun T' hT a hok => h'.2 T' hT a (by cases e <;> simp_all [Except.mapError])⟩
  | .dsl _ _, _, _, _, h | .list _, _, _, _, h | .int, _, _, _, h | .str, _, _, _, h | .tuple _, _, _, _, h
  | .adt .., _, _, _, h | .param _, _, _, _, h | .bag _, _, _, _, h | .table .., _, _, _, h | .point _, _, _, _, h
  | .id, _, _, _, h | .span, _, _, _, h | .bool, _, _, _, h => h

theorem frels_of_notFn : {ts : List Ty} → (∀ t ∈ ts, t.isFn = false) → (xs : Ty.dens T ts) → (φs : Fittings T ts) →
    (ss : Codes L ts) → FRels M L X ts xs φs ss
  | [], _, _, _, _ => trivial
  | _ :: _, h, (x, xs), (φ, φs), (s, ss) =>
    ⟨frel_of_notFn (h _ (by simp)) x φ s, frels_of_notFn (fun t ht => h t (by simp [ht])) xs φs ss⟩

theorem ofSorted_notFn : {t : Ty} → {x : Tm (L.sort t)} → {s : Code L t} → Code.ofSorted? t x = some s →
    t.isFn = false
  | .fn .., _, _, h => nomatch h
  | .dsl _ _, _, _, _ | .list _, _, _, _ | .int, _, _, _ | .str, _, _, _ | .tuple _, _, _, _ | .adt .., _, _, _
  | .param _, _, _, _ | .bag _, _, _, _ | .table .., _, _, _ | .point _, _, _, _ | .id, _, _, _ | .span, _, _, _
  | .bool, _, _, _ => rfl

theorem ofItems_notFn : {ts : List Ty} → {xs : SlotItems (ts.map L.sort)} → {ss : Codes L ts} →
    Codes.ofItems? ts xs = some ss → ∀ t ∈ ts, t.isFn = false
  | [], _, _, _ => by simp
  | t :: ts, (x, xs), ss, h => by
    simp only [Codes.ofItems?] at h
    cases h1 : Code.ofSorted? t x with
    | none => simp [h1] at h
    | some s =>
      cases h2 : Codes.ofItems? (L := L) ts xs with
      | none => simp [h1, h2] at h
      | some ss' =>
        intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact ofSorted_notFn h1
        · exact ofItems_notFn h2 u hu

theorem var_frel : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → (ρ : Ty.dens T Γ) → (φ : Fittings T Γ) →
    (σ : Codes L Γ) → FRels M L X Γ ρ φ σ → FRel M L X t (v.get ρ) (v.ft φ) (v.code σ)
  | _ :: _, _, .here, (_, _), (_, _), (_, _), ⟨h, _⟩ => h
  | _ :: _, _, .there v, (_, _), (_, _), (_, _), ⟨_, h⟩ => var_frel v _ _ _ h

theorem frels_append : {a b : List Ty} → (x : Ty.dens T a) → (y : Ty.dens T b) → (φ : Fittings T a) →
    (ψ : Fittings T b) → (s : Codes L a) → (t : Codes L b) → FRels M L X a x φ s → FRels M L X b y ψ t →
    FRels M L X (a ++ b) (Dens.append x y) (Fittings.append φ ψ) (Codes.append s t)
  | [], _, _, _, _, _, _, _, _, h => h
  | _ :: _, _, (_, _), _, (_, _), _, (_, _), _, ⟨h1, h2⟩, h => ⟨h1, frels_append _ _ _ _ _ _ h2 h⟩

/-- A closure's relation and exactness from one claim about each run. -/
theorem rel_frel_fn {X : TermTable} {ps : List Ty} {r : Ty} {f : (Ty.fn ps r).den T} {φ : Fitting T (.fn ps r)}
    {sf : Code L (.fn ps r)}
    (h : ∀ (st : TermTable) ss, X.Le st → Codes.Valid st ps ss → MadeOk st ((sf ss).run st) fun T' sc =>
      (sc.2.Valid T' ∧ Code.Valid T' r sc.1 ∧
        ∀ xs, Rels M L st ps xs ss → T'.Holds M sc.2 → Rel M L T' r (f xs) sc.1) ∧
      ∀ xs φs, Rels M L st ps xs ss → FRels M L st ps xs φs ss →
        (T'.Holds M sc.2 ↔ (φ xs φs).1) ∧ (T'.Holds M sc.2 → FRel M L T' r (f xs) (φ xs φs).2 sc.1)) :
    Rel M L X (.fn ps r) f sf ∧ FRel M L X (.fn ps r) f φ sf :=
  ⟨by rw [Rel]; exact fun st ss hX hs => (h st ss hX hs).mono fun _ _ _ h => h.1,
   fun st ss hX hs => (h st ss hX hs).mono fun _ _ _ h => h.2⟩

theorem holds_of_true {X : TermTable} {c : Tm .bool} (h : ∀ M, X.den M c.id = .bool true) : ∀ M, X.Holds M c :=
  fun M => by simp only [TermTable.Holds, h M]; rfl

/-- A condition that always holds is exact for a fitting that always holds. -/
theorem tt_fits {X : TermTable} {r : Ty} (hr : r.isFn = false) {c : Tm .bool} (hc : ∀ M, X.Holds M c) {x : r.den T}
    {φ : Fitting T r} {s : Code L r} : (X.Holds M c ↔ True) ∧ (X.Holds M c → FRel M L X r x φ s) :=
  ⟨⟨fun _ => trivial, fun _ => hc M⟩, fun _ => frel_of_notFn hr x φ s⟩

theorem ite?_made {st : TermTable} {t : Ty} {a b : Code L t} {f : Tm .bool → B (Code L t)}
    (hf : Code.ite? t a b = some f) {c : Tm .bool} (hc : c.Valid st)
    (ha : ∀ x, Code.sorted? t a = some x → x.Valid st) (hb : ∀ x, Code.sorted? t b = some x → x.Valid st) :
    Made st (f c st) fun X s => t.isFn = false ∧ Code.Valid X t s ∧ (∀ M (v : t.den T),
      Rel M L X t v (if (X.den M c.id).toBool then a else b) → Rel M L X t v s) := by
  unfold Code.ite? at hf
  split at hf
  case isFalse => cases hf
  rename_i ht
  simp only [Option.some.injEq] at hf
  subst hf
  have hx : Code.sorted? t a = some (Code.sorted t a ht) := by simp [Code.sorted]
  have hy : Code.sorted? t b = some (Code.sorted t b ht) := by simp [Code.sorted]
  refine Made.bind' (B.ite_made hc (ha _ hx) (hb _ hy)) fun r st' _ hr => Made.pure' fun X hX => ?_
  have hs : Code.ofSorted? t r = some (Code.ofSorted t r ht) := Code.ofSorted?_some
  obtain ⟨hrv, hd⟩ := hr X hX
  refine ⟨ofSorted_notFn hs, Code.valid_of_sorted (sorted?_of_ofSorted? hs) hrv, fun M v hv => ?_⟩
  rw [rel_ofSorted? hs, hd M]
  refine ⟨hrv, ?_⟩
  split at hv
  · rename_i h; simp only [h, ite_true]; exact ((rel_sorted? hx v).1 hv).2
  · rename_i h; simp only [h]; exact ((rel_sorted? hy v).1 hv).2

end

end Tazuna.Smt
