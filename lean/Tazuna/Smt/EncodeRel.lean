import Tazuna.Smt.Layout
import Tazuna.Smt.Fits

namespace Tazuna.Smt


open Tazuna.Ir

section
variable {T : Ir.TypeTable} {D : Dsl → List Ty → Carrier}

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

section
variable {T : Ir.TypeTable} {L : Layout}

/-- The terms a DSL code holds are in `X`. -/
def DslCoding.Valid (X : TermTable) {s : SmtSort} : (c : DslCoding) → c.Code s → Prop
  | .closure, cc => AllIn ArgValid X cc.env
  | .name, _ => True
  | .nameEnsures, (_, cc) => AllIn ArgValid X cc.env
  | .term, x => x.Valid X

end

section
variable (X : TermTable) (M : SolverModel) (L : Layout)

section
variable {T : Ir.TypeTable}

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

theorem RelWith_adt {m : TypeName} {a : List Ty} {x : (Ty.semWith D T (.adt m a)).1} {v : Val} :
    RelWith L D dsl (.adt m a) x v ↔
      ∃ d n, L.find? (.adt m a) = some (d, n) ∧ RelWithAlts L D dsl d 0 _ (Adt.toAlts x) v := by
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

end

variable {T : Ir.Signatures}

def CapRel {t : Ty} (f : Fun T t) (v : Val) : Prop :=
  ∃ d n vals, L.find? (.tuple f.Γ) = some (d, n) ∧ v = .ctor d 0 vals ∧ RelStructureFrees L f.Γ f.env vals

def ExternalKey.Holds {e : Ty} (key : ExternalKey) (r : ExternalRequestV T e) (vals : List Val) : Prop :=
  r.handle = key.name ∧ r.payload = key.payload ∧ r.result = key.result ∧
    r.rejection = key.rejection ∧ r.onResponse.site.name = key.response.site ∧ r.onResponse.Γ = key.response.Γ ∧
    ∃ vi ve va, vals = [vi, ve, va] ∧ RelStructureFree L r.payload r.value vi ∧ CapRel L r.onResponse va ∧
    match r.ensures.get?, key.ensures.get? with
    | none, none => ∃ d n, L.find? (.tuple []) = some (d, n) ∧ ve = .ctor d 0 []
    | some f, some sk => f.site.name = sk.site ∧ f.Γ = sk.Γ ∧ CapRel L f ve
    | _, _ => False

def _root_.Tazuna.Ir.OwnKey.Holds {e : Ty} : OwnKey → OwnRequestV T e → List Val → Prop
  | .command _ name i j a, .command name' i' j' value onResponse _, vals =>
      name' = name ∧ i' = i ∧ j' = j ∧ onResponse.site.name = a.site ∧ onResponse.Γ = a.Γ ∧
      ∃ vi va, vals = [vi, va] ∧ RelStructureFree L i' value vi ∧ CapRel L onResponse va
  | .query _ name i o a, .query name' i' o' value onResponse _, vals =>
      name' = name ∧ i' = i ∧ o' = o ∧ onResponse.site.name = a.site ∧ onResponse.Γ = a.Γ ∧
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
  AllIn ArgValid X c.env ∧ f.site.name = c.key.site ∧ f.Γ = c.key.Γ ∧ RelStructureFrees L f.Γ f.env (X.dens M c.env)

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

end

section
variable {T : Ir.Signatures} {M : SolverModel} {L : Layout}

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
variable {T : Ir.TypeTable} {L : Layout} {D : Dsl → List Ty → Carrier} (d : CheckedDecl T.has)

/-- A value read under `T` as the same value read under `T.push d`. -/
def Ty.pullV {t : Ty} (h : t.within T.has = true) (y : (Ty.semWith D T t).1) : (Ty.semWith D (T.push d) t).1 :=
  cast (congrArg Sigma.fst (Ty.semWith_push d h)).symm y

/-- A value read under `T.push d` as the same value read under `T`. -/
def Ty.pushV {t : Ty} (h : t.within T.has = true) (x : (Ty.semWith D (T.push d) t).1) : (Ty.semWith D T t).1 :=
  cast (congrArg Sigma.fst (Ty.semWith_push d h)) x

def Ty.pullAlts {vs : List (Alt Ty)} (h : ∀ a ∈ vs, ∀ u ∈ a.tys, u.within T.has = true)
    (y : (Ty.semAltsWith D T vs).1) : (Ty.semAltsWith D (T.push d) vs).1 :=
  cast (congrArg Sigma.fst (Ty.semAltsWith_push d h)).symm y

@[simp] theorem Ty.pushV_pullV {t : Ty} (h : t.within T.has = true) (y : (Ty.semWith D T t).1) :
    Ty.pushV d h (Ty.pullV d h y) = y := by simp [Ty.pushV, Ty.pullV]

theorem Ty.map_pushV_pullV {t : Ty} (h : t.within T.has = true) (ys : List (Ty.semWith D T t).1) :
    (ys.map (Ty.pullV d h)).map (Ty.pushV d h) = ys := by
  simp [List.map_map, Function.comp_def]

@[simp] theorem Ty.pullV_pushV {t : Ty} (h : t.within T.has = true) (x : (Ty.semWith D (T.push d) t).1) :
    Ty.pullV d h (Ty.pushV d h x) = x := by simp [Ty.pushV, Ty.pullV]

theorem Ty.pullV_tuple {t : Ty} {ts : List Ty} (h : (Ty.tuple (t :: ts)).within T.has = true)
    (ht : t.within T.has = true) (hts : (Ty.tuple ts).within T.has = true) (y : (Ty.semWith D T (.tuple (t :: ts))).1) :
    Ty.pullV d h y = ((Ty.pullV d ht y.1, Ty.pullV d hts y.2) : (Ty.semWith D (T.push d) (.tuple (t :: ts))).1) := by
  obtain ⟨a, b⟩ := y
  unfold Ty.pullV; exact cast_prod _ _ _ a b

theorem Ty.pullV_list {t : Ty} (h : (Ty.list t).within T.has = true) (ht : t.within T.has = true)
    (ys : (Ty.semWith D T (.list t)).1) : Ty.pullV d h ys = ys.map (Ty.pullV d ht) := by
  unfold Ty.pullV; exact cast_list _ _ ys

theorem Ty.pullV_bag {t : Ty} (h : (Ty.bag t).within T.has = true) (ht : t.within T.has = true)
    (ys : (Ty.semWith D T (.bag t)).1) : Ty.pullV d h ys = ys.map (Ty.pullV d ht) := by
  unfold Ty.pullV; exact cast_list _ _ ys

theorem Ty.pullV_table {k w : Ty} (h : (Ty.table k w).within T.has = true) (hk : k.within T.has = true)
    (hw : w.within T.has = true) (y : (Ty.semWith D T (.table k w)).1) :
    (Ty.pullV d h y).1 = y.1.map fun p => (Ty.pullV d hk p.1, Ty.pullV d hw p.2) := by
  unfold Ty.pullV
  exact cast_table_val _ _ _ _ (Ty.semWith_push d hk).symm (Ty.semWith_push d hw).symm _ y

theorem Ty.pullAlts_inl (a : Alt Ty) (vs : List (Alt Ty)) (h : ∀ b ∈ a :: vs, ∀ u ∈ b.tys, u.within T.has = true)
    (ha : (Ty.tuple a.tys).within T.has = true) (y : (Ty.semsWith D T a.tys).1) :
    Ty.pullAlts d h (.inl y) = .inl (Ty.pullV d ha y) := by
  unfold Ty.pullAlts Ty.pullV
  exact cast_sumL _ (congrArg Sigma.fst (Ty.semAltsWith_push d fun b hb => h b (List.mem_cons_of_mem _ hb))).symm _ y

theorem Ty.pullAlts_inr (a : Alt Ty) (vs : List (Alt Ty)) (h : ∀ b ∈ a :: vs, ∀ u ∈ b.tys, u.within T.has = true)
    (hvs : ∀ b ∈ vs, ∀ u ∈ b.tys, u.within T.has = true) (y : (Ty.semAltsWith D T vs).1) :
    Ty.pullAlts d h (.inr y) = .inr (Ty.pullAlts d hvs y) := by
  unfold Ty.pullAlts
  exact cast_sumR (congrArg Sigma.fst (Ty.semWith_push (D := D) d (t := .tuple a.tys)
    (Ty.within_tuple.2 (h a List.mem_cons_self)))).symm _ _ y

/-- A declared type's value pulled to `T.push d` is its variants' value pulled, read at the same variants. -/
theorem Ty.pullV_adt {n : TypeName} {args : List Ty} (h : (Ty.adt n args).within T.has = true)
    (y : (Ty.semWith D T (.adt n args)).1) :
    Adt.toAlts (Ty.pullV d h y) =
      cast (congrArg (fun vs => (Ty.semAltsWith D (T.push d) vs).1)
        (TypeDecl.altsAt_push d (Ty.within_adt.1 h).1 args).symm)
        (Ty.pullAlts d (TypeDecl.altsAt_within (Ty.within_adt.1 h).2) (Adt.toAlts y)) := by
  simp only [Adt.toAlts, Ty.pullV, Ty.pullAlts, cast_cast]

theorem altsRelMem_cast {dsl : (k : Dsl) → (a : List Ty) → (D k a).1 → Val → Prop} {T' : TypeTable} (dd k : Nat)
    {vs vs' : List (Alt Ty)} (e : vs = vs') (x : (Ty.semAltsWith D T' vs).1) (v : Val) :
    AltsRelMem dd k vs' (cast (congrArg (fun vs => (Ty.semAltsWith D T' vs).1) e) x) v
        (fun _ _ t _ => RelWith (T := T') L D dsl t) ↔
      AltsRelMem dd k vs x v (fun _ _ t _ => RelWith (T := T') L D dsl t) := by
  subst e; exact Iff.rfl

theorem rels_pull : (ts : List Ty) → (h : (Ty.tuple ts).within T.has = true) →
    (y : (Ty.semsWith D T ts).1) → (vals : List Val) →
    (r : (t : Ty) → t ∈ ts → (Ty.semWith D (T.push d) t).1 → Val → Prop) →
    (r' : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → Val → Prop) →
    (∀ t ht (hw : t.within T.has = true) z w, r t ht (Ty.pullV d hw z) w ↔ r' t ht z w) →
    (RelsMem ts (Ty.pullV d h y) vals r ↔ RelsMem ts y vals r')
  | [], _, _, _, _, _, _ => Iff.rfl
  | t :: ts, h, (y1, y2), vals, r, r', hr => by
    have h' := Ty.within_tuple.1 h
    have ht : t.within T.has = true := h' t List.mem_cons_self
    have hts : (Ty.tuple ts).within T.has = true := Ty.within_tuple.2 fun u hu => h' u (List.mem_cons_of_mem _ hu)
    erw [Ty.pullV_tuple d h ht hts]
    simp only [RelsMem]
    exact exists_congr fun v => exists_congr fun vs => and_congr_right fun _ =>
      and_congr (hr t _ ht _ _) (rels_pull ts hts y2 vs _ _ (fun u hu => hr u _))

theorem altsRel_pull (dd : Nat) : (k : Nat) → (vs : List (Alt Ty)) →
    (h : ∀ a ∈ vs, ∀ u ∈ a.tys, u.within T.has = true) →
    (y : (Ty.semAltsWith D T vs).1) → (v : Val) →
    (r : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → (Ty.semWith D (T.push d) t).1 → Val → Prop) →
    (r' : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → (Ty.semWith D T t).1 → Val → Prop) →
    (∀ a ha t ht (hw : t.within T.has = true) z w, r a ha t ht (Ty.pullV d hw z) w ↔ r' a ha t ht z w) →
    (AltsRelMem dd k vs (Ty.pullAlts d h y) v r ↔ AltsRelMem dd k vs y v r')
  | _, [], _, y, _, _, _, _ => nomatch y
  | k, a :: vs, h, .inl x, v, r, r', hr => by
    have ha : (Ty.tuple a.tys).within T.has = true := Ty.within_tuple.2 (h a List.mem_cons_self)
    erw [Ty.pullAlts_inl d a vs h ha x]
    simp only [AltsRelMem]
    exact exists_congr fun vals => and_congr_right fun _ => rels_pull d a.tys ha _ vals _ _ (fun t ht => hr a _ t ht)
  | k, a :: vs, h, .inr y, v, r, r', hr => by
    have hvs : ∀ b ∈ vs, ∀ u ∈ b.tys, u.within T.has = true := fun b hb => h b (List.mem_cons_of_mem _ hb)
    erw [Ty.pullAlts_inr d a vs h hvs y]
    simp only [AltsRelMem]
    exact altsRel_pull dd (k + 1) vs hvs y v _ _ (fun b hb => hr b _)

/-- The encoding relation of a type within `T` does not see the table pushed past it. -/
theorem relWith_pull {dsl : (k : Dsl) → (a : List Ty) → (D k a).1 → Val → Prop} : (t : Ty) →
    (h : t.within T.has = true) → (y : (Ty.semWith D T t).1) → (v : Val) →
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
    have hi := (Ty.within_adt.1 h).1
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
    have ht : t.within T.has = true := by simpa [Ty.within] using h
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
    have ht : t.within T.has = true := by simpa [Ty.within] using h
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
    have h' : k.within T.has = true ∧ w.within T.has = true := by simpa [Ty.within] using h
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
variable {T : Ir.Signatures} {M : SolverModel} {L : Layout} {X : TermTable}
open TermTable

theorem DslCoding.Valid.le {X' : TermTable} (hle : X.Le X') {s : SmtSort} : {c : DslCoding} → {x : c.Code s} →
    c.Valid X x → c.Valid X' x
  | .closure, _, h => AllIn.le (V := ArgValid) h hle
  | .name, _, _ => trivial
  | .nameEnsures, (_, _), h => AllIn.le (V := ArgValid) h hle
  | .term, _, h => Tm.Valid.le h hle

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

end

section
variable {M : SolverModel} {L : Layout} {X : TermTable}

theorem holds_of_true {X : TermTable} {c : Tm .bool} (h : ∀ M, X.den M c.id = .bool true) : ∀ M, X.Holds M c :=
  fun M => by simp only [TermTable.Holds, h M]; rfl

end

end Tazuna.Smt
