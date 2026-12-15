import Tazuna.Smt.Encode

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

section
variable (M : SolverModel) (L : Layout)

def Holds (c : Term .bool) : Prop := (c.denote M).toBool = true

def idVal (d : Nat) : IdV → Val
  | .fresh s i => .ctor d 0 [.int s, .str i]
  | .named s => .ctor d 1 [.str s]

mutual
def RelWith (D : Dsl → List Ty → Carrier) (dsl : (k : Dsl) → (a : List Ty) → (D k a).1 → Val → Prop) :
    (t : Ty) → (Ty.semWith D t).1 → Val → Prop
  | .int, x, v | .span, x, v => v = .int x
  | .str, x, v => v = .str (x : Str)
  | .point _, x, v => v = .int x
  | .id, x, v => ∃ d n, L.find? .id = some (d, n) ∧ v = idVal d x
  | .bool, x, v => v = .bool x
  | .adt i a vs, x, v => ∃ d n, L.find? (.adt i a vs) = some (d, n) ∧ RelWithAlts D dsl d 0 vs x v
  | .tuple ts, x, v => ∃ d n vals, L.find? (.tuple ts) = some (d, n) ∧ v = .ctor d 0 vals ∧ RelWiths D dsl ts x vals
  | .bag t, xs, v => ∃ d n dt sv, L.coll? (.bag t) [t] = some (d, n, dt) ∧ sv.length = n ∧ v = slotsVal d dt sv ∧ (∀ p ∈ sv, p.2.length = 1) ∧
      ∃ ys : List (Ty.semWith D t).1, ys.Perm xs ∧ Holds2 (fun y vs => ∃ z, vs = [z] ∧ RelWith D dsl t y z) ys sv
  | .table k w, x, v => ∃ d n dt sv, L.coll? (.table k w) [k, w] = some (d, n, dt) ∧ sv.length = n ∧ v = slotsVal d dt sv ∧
      (∀ p ∈ sv, p.2.length = 2) ∧ ∃ ys : List ((Ty.semWith D k).1 × (Ty.semWith D w).1), ys.Perm x.1 ∧
        Holds2 (fun e vs => ∃ zk zv, vs = [zk, zv] ∧ RelWith D dsl k e.1 zk ∧ RelWith D dsl w e.2 zv) ys sv
  | .list t, xs, v => ∃ d n dt sv, L.coll? (.list t) [t] = some (d, n, dt) ∧ sv.length = n ∧ v = slotsVal d dt sv ∧ (∀ p ∈ sv, p.2.length = 1) ∧
      Holds2 (fun y vs => ∃ z, vs = [z] ∧ RelWith D dsl t y z) xs sv
  | .dsl k a, x, v => dsl k a x v
  | .fn .., _, _ | .param _, _, _ => False
def RelWiths (D : Dsl → List Ty → Carrier) (dsl : (k : Dsl) → (a : List Ty) → (D k a).1 → Val → Prop) :
    (ts : List Ty) → (Ty.semsWith D ts).1 → List Val → Prop
  | [], _, vals => vals = []
  | t :: ts, (x, xs), vals => ∃ v vs, vals = v :: vs ∧ RelWith D dsl t x v ∧ RelWiths D dsl ts xs vs
def RelWithAlts (D : Dsl → List Ty → Carrier) (dsl : (k : Dsl) → (a : List Ty) → (D k a).1 → Val → Prop) (d : Nat) :
    (k : Nat) → (vs : List (Alt Ty)) → (Ty.semAltsWith D vs).1 → Val → Prop
  | k, ⟨_, fs⟩ :: _, .inl x, v => ∃ vals, v = .ctor d k vals ∧ RelWithFields D dsl fs x vals
  | k, _ :: vs, .inr y, v => RelWithAlts D dsl d (k + 1) vs y v
def RelWithFields (D : Dsl → List Ty → Carrier) (dsl : (k : Dsl) → (a : List Ty) → (D k a).1 → Val → Prop) :
    (ts : List (Field Ty)) → (Ty.semFieldsWith D ts).1 → List Val → Prop
  | [], _, vals => vals = []
  | ⟨_, t⟩ :: ts, (x, xs), vals => ∃ v vs, vals = v :: vs ∧ RelWith D dsl t x v ∧ RelWithFields D dsl ts xs vs
end

theorem RelWithFields_iff (D : Dsl → List Ty → Carrier) (dsl : (k : Dsl) → (a : List Ty) → (D k a).1 → Val → Prop) :
    (fs : List (Field Ty)) → (x : (Ty.semFieldsWith D fs).1) → (vals : List Val) →
    (RelWithFields L D dsl fs x vals ↔ RelWiths L D dsl (fs.map Field.ty) (Fields.toDens x) vals)
  | [], _, _ => Iff.rfl
  | ⟨_, _⟩ :: fs, (_, xs), _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (RelWithFields_iff D dsl fs xs _))

def RelDsl.base : (k : Dsl) → (a : List Ty) → (Dsl.base k a).1 → Val → Prop
  | .fresh, _, x, v => v = .int (Int.ofNat x)
  | _, _, _, _ => False

abbrev RelStructureFree : (t : Ty) → t.den0 → Val → Prop := RelWith L Dsl.base RelDsl.base
abbrev RelStructureFrees : (ts : List Ty) → (Ty.semsWith Dsl.base ts).1 → List Val → Prop := RelWiths L Dsl.base RelDsl.base
abbrev RelStructureFreeFields : (fs : List (Field Ty)) → (Ty.semFieldsWith Dsl.base fs).1 → List Val → Prop :=
  RelWithFields L Dsl.base RelDsl.base
abbrev RelStructureFreeAlts (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (Ty.semAltsWith Dsl.base vs).1 → Val → Prop :=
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
abbrev RelFieldsV : (fs : List (Field Ty)) → Ty.fdens T fs → List Val → Prop := RelWithFields L (Dsl.val T) (RelDsl.val L)
abbrev RelAlts (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → Ty.alts T vs → Val → Prop :=
  RelWithAlts L (Dsl.val T) (RelDsl.val L) d

def ClosureRel {t : Ty} (f : Fun T t) (c : ClosureCode) : Prop :=
  f.source.site = c.key.site ∧ f.Γ = c.key.Γ ∧ RelStructureFrees L f.Γ f.env ((c.env).map (·.2.denote M))

def DslRel : (k : Dsl) → (a : List Ty) → (Ty.dsl k a).den T → DslCode L k a → Prop
  | .closure, [_], f, c => ClosureRel M L f c
  | .externalCommand, [_, _, _], n, c => n = c
  | .externalQuery, [_, _], (n, f), (c, cc) => n = c ∧ ClosureRel M L f cc
  | .command, [_, _, _, _, _], x, c => x.1.handle = c
  | .query, [_, _, _, _], x, c => x.1.handle = c
  | .ownCommand, [_, _, _, _], x, c => x.1.handle = c
  | .ownQuery, [_, _, _], x, c => x.1.handle = c
  | .callers, _, _, _ => True
  | .rule, a, x, s => RelV L (.dsl .rule a) x (Term.denote M s)
  | .spec, a, x, s => RelV L (.dsl .spec a) x (Term.denote M s)
  | .service, a, x, s => RelV L (.dsl .service a) x (Term.denote M s)
  | .machine, a, x, s => RelV L (.dsl .machine a) x (Term.denote M s)
  | .reaction, a, x, s => RelV L (.dsl .reaction a) x (Term.denote M s)
  | .external, a, x, s => RelV L (.dsl .external a) x (Term.denote M s)
  | .topic, a, x, s => RelV L (.dsl .topic a) x (Term.denote M s)
  | .declared, a, x, s => RelV L (.dsl .declared a) x (Term.denote M s)
  | .inputKind, a, x, s => RelV L (.dsl .inputKind a) x (Term.denote M s)
  | .explore, a, x, s => RelV L (.dsl .explore a) x (Term.denote M s)
  | .search, a, x, s => RelV L (.dsl .search a) x (Term.denote M s)
  | .request, a, x, s => RelV L (.dsl .request a) x (Term.denote M s)
  | .subscription, a, x, s => RelV L (.dsl .subscription a) x (Term.denote M s)
  | .model, a, x, s => RelV L (.dsl .model a) x (Term.denote M s)
  | .scope, a, x, s => RelV L (.dsl .scope a) x (Term.denote M s)
  | .values, a, x, s => RelV L (.dsl .values a) x (Term.denote M s)
  | .valuesFor, a, x, s => RelV L (.dsl .valuesFor a) x (Term.denote M s)
  | .budgets, a, x, s => RelV L (.dsl .budgets a) x (Term.denote M s)
  | .bound, a, x, s => RelV L (.dsl .bound a) x (Term.denote M s)
  | .deadline, a, x, s => RelV L (.dsl .deadline a) x (Term.denote M s)
  | .fresh, a, x, s => RelV L (.dsl .fresh a) x (Term.denote M s)
  | .requestClosure, a, x, s => RelV L (.dsl .requestClosure a) x (Term.denote M s)
  | _, _, _, _ => False

mutual
def Rel : (t : Ty) → t.den T → Code L t → Prop
  | .fn ps r, f, sf => ∀ xs ss, Rels ps xs ss → ∀ s c, sf ss = .ok (s, c) → Holds M c → Rel r (f xs) s
  | .list t, x, s => RelV L (.list t) x (Term.denote M s)
  | .int, x, s | .span, x, s => RelV (T := T) L .int x (Term.denote M s)
  | .str, x, s => RelV L .str x (Term.denote M s)
  | .bool, x, s => RelV L .bool x (Term.denote M s)
  | .tuple ts, x, s => RelV L (.tuple ts) x (Term.denote M s)
  | .adt i a vs, x, s => RelV L (.adt i a vs) x (Term.denote M s)
  | .param k, x, s => RelV L (.param k) x (Term.denote M s)
  | .bag t, x, s => RelV L (.bag t) x (Term.denote M s)
  | .table k v, x, s => RelV L (.table k v) x (Term.denote M s)
  | .point u, x, s => RelV L (.point u) x (Term.denote M s)
  | .id, x, s => RelV L .id x (Term.denote M s)
  | .dsl k a, x, s => DslRel M L k a x s
def Rels : (ts : List Ty) → Ty.dens T ts → Codes L ts → Prop
  | [], _, _ => True
  | t :: ts, (x, xs), (s, ss) => Rel t x s ∧ Rels ts xs ss
end

end

section
variable {M : SolverModel} {L : Layout}

theorem rel_placed {pl : SpecPlace} : {t : Ty} → {x : t.den T} → {c : Code L t} → Rel M L t x c →
    Rel M L t x (Code.placed pl t c)
  | .fn _ _, _, _, h => fun xs ss hs s c he => h xs ss hs s c (placed_eq_ok.1 he)
  | .dsl _ _, _, _, h | .list _, _, _, h | .int, _, _, h | .str, _, _, h | .tuple _, _, _, h | .adt .., _, _, h
  | .param _, _, _, h | .bag _, _, _, h | .table .., _, _, h | .point _, _, _, h | .id, _, _, h | .span, _, _, h | .bool, _, _, h => h

theorem map_down_up (t : Ty) (ht : t.isStructureFree = true) (xs : List t.den0) :
    (xs.map (Ty.up (T := T) t ht)).map (Ty.down t ht) = xs := by
  simp [List.map_map, Function.comp_def, Ty.down_up]

mutual
theorem relV_up : (t : Ty) → (h : t.isStructureFree = true) → (y : t.den0) → (v : Val) → RelV (T := T) L t (Ty.up t h y) v →
    RelStructureFree L t y v
  | .int, _, _, _, hv | .str, _, _, _, hv | .point _, _, _, _, hv | .id, _, _, _, hv | .dsl .fresh _, _, _, _, hv | .span, _, _, _, hv
  | .bool, _, _, _, hv => hv
  | .adt i a vs, h, y, v, ⟨d, n, hf, hr⟩ => ⟨d, n, hf, relAlts_up d i a 0 vs h y v hr⟩
  | .tuple ts, h, y, v, ⟨d, n, vals, hf, hv, hr⟩ => ⟨d, n, vals, hf, hv, relVs_up ts h y vals hr⟩
  | .bag t, h, xs, v, ⟨d, n, dt, sv, h1, h3, h4, h5, ys, hp, hh⟩ => by
    have ht : t.isStructureFree = true := by simpa [Ty.isStructureFree] using h
    rw [Ty.up_bag t h ht] at hp
    refine ⟨d, n, dt, sv, h1, h3, h4, h5, ys.map (Ty.down t ht), ?_, ?_⟩
    · have := hp.map (Ty.down t ht)
      erw [map_down_up t ht] at this
      exact this
    · exact forall2_map _ (fun y vs ⟨z, hz, hyz⟩ => ⟨z, hz, relV_up t ht _ z (by rw [Ty.up_down]; exact hyz)⟩) hh
  | .list t, h, xs, v, ⟨d, n, dt, sv, h1, h3, h4, h5, hh⟩ => by
    have ht : t.isStructureFree = true := by simpa [Ty.isStructureFree] using h
    rw [Ty.up_list t h ht] at hh
    refine ⟨d, n, dt, sv, h1, h3, h4, h5, ?_⟩
    have := forall2_map (R := fun y vs => ∃ z, vs = [z] ∧ RelV L t y z)
      (R' := fun y vs => ∃ z, vs = [z] ∧ RelStructureFree L t y z) (Ty.down t ht)
      (fun y vs ⟨z, hz, hyz⟩ => ⟨z, hz, relV_up t ht _ z (by rw [Ty.up_down]; exact hyz)⟩) hh
    erw [map_down_up t ht] at this
    exact this
  | .table k w, h, x, v, ⟨d, n, dt, sv, h1, h3, h4, h5, ys, hp, hh⟩ => by
    have h' := h
    simp only [Ty.isStructureFree, Bool.and_eq_true] at h'
    have hk : k.isStructureFree = true := h'.1
    have hw : w.isStructureFree = true := h'.2
    rw [Ty.up_table k w h hk hw] at hp
    let dn : k.den T × w.den T → k.den0 × w.den0 := fun p => (Ty.down k hk p.1, Ty.down w hw p.2)
    refine ⟨d, n, dt, sv, h1, h3, h4, h5, ys.map dn, ?_, ?_⟩
    · have := hp.map dn
      rwa [List.map_map, show dn ∘ (fun p : k.den0 × w.den0 => (Ty.up k hk p.1, Ty.up w hw p.2)) = id from
        funext fun p => by simp [dn, Ty.down_up], List.map_id] at this
    · exact forall2_map dn (fun e vs ⟨zk, zv, hz, h1, h2⟩ => ⟨zk, zv, hz,
        relV_up k hk _ zk (by show RelV L k (Ty.up k hk (Ty.down k hk e.1)) zk; rw [Ty.up_down]; exact h1),
        relV_up w hw _ zv (by show RelV L w (Ty.up w hw (Ty.down w hw e.2)) zv; rw [Ty.up_down]; exact h2)⟩) hh
  | .fn .., _, _, _, hv | .param _, _, _, _, hv => hv.elim
  | .dsl .request _, h, _, _, _ => by simp [Ty.isStructureFree] at h
  | .dsl .spec _, _, _, _, hv | .dsl .service _, _, _, _, hv | .dsl .command _, _, _, _, hv
  | .dsl .query _, _, _, _, hv | .dsl .ownCommand _, _, _, _, hv | .dsl .ownQuery _, _, _, _, hv | .dsl .machine _, _, _, _, hv | .dsl .reaction _, _, _, _, hv
  | .dsl .external _, _, _, _, hv | .dsl .externalCommand _, _, _, _, hv | .dsl .externalQuery _, _, _, _, hv
  | .dsl .topic _, _, _, _, hv | .dsl .declared _, _, _, _, hv | .dsl .inputKind _, _, _, _, hv | .dsl .explore _, _, _, _, hv | .dsl .search _, _, _, _, hv | .dsl .subscription _, _, _, _, hv
  | .dsl .model _, _, _, _, hv | .dsl .scope _, _, _, _, hv | .dsl .values _, _, _, _, hv | .dsl .valuesFor _, _, _, _, hv | .dsl .bound _, _, _, _, hv | .dsl .deadline _, _, _, _, hv
  | .dsl .closure _, _, _, _, hv => by simp [RelV, RelWith, RelDsl.val] at hv
termination_by t => sizeOf t
theorem relVs_up : (ts : List Ty) → (h : (Ty.tuple ts).isStructureFree = true) → (y : (Ty.semsWith Dsl.base ts).1) →
    (vals : List Val) → RelVs (T := T) L ts (Ty.up (.tuple ts) h y) vals → RelStructureFrees L ts y vals
  | [], _, _, _, hv => hv
  | t :: ts, h, y, vals, hv => by
    have h' := h
    simp only [Ty.isStructureFree, Ty.isStructureFrees, Bool.and_eq_true] at h'
    have ht : t.isStructureFree = true := h'.1
    have hts : (Ty.tuple ts).isStructureFree = true := by simpa [Ty.isStructureFree] using h'.2
    erw [Ty.up_tuple t ts h ht hts] at hv
    obtain ⟨v, vs, e, h1, h2⟩ := hv
    exact ⟨v, vs, e, relV_up t ht y.1 v h1, relVs_up ts hts y.2 vs h2⟩
termination_by ts => sizeOf ts
theorem relAlts_up (d i : Nat) (a : List Ty) : (k : Nat) → (vs : List (Alt Ty)) → (h : (Ty.adt i a vs).isStructureFree = true) →
    (y : (Ty.semAltsWith Dsl.base vs).1) → (v : Val) → RelAlts (T := T) L d k vs (Ty.up (.adt i a vs) h y) v →
    RelStructureFreeAlts L d k vs y v
  | _, [], _, y, _, _ => nomatch y
  | k, ⟨_, fs⟩ :: vs, h, .inl x, v, hv => by
    have h' := h
    simp only [Ty.isStructureFree, Ty.isStructureFreess, Bool.and_eq_true] at h'
    have hfs : (Ty.tuple (fs.map Field.ty)).isStructureFree = true := by
      simpa [Ty.isStructureFree, ← Ty.isStructureFreeFields_iff] using h'.1
    erw [Ty.up_inl i a fs vs h hfs x] at hv
    obtain ⟨vals, e, hr⟩ := hv
    refine ⟨vals, e, (RelWithFields_iff L _ _ fs x vals).2 (relVs_up _ hfs _ vals ?_)⟩
    have := (RelWithFields_iff L _ _ fs _ vals).1 hr
    erw [Fields.toDens_ofDens] at this
    exact this
  | k, ⟨_, fs⟩ :: vs, h, .inr y, v, hv => by
    have h' := h
    simp only [Ty.isStructureFree, Ty.isStructureFreess, Bool.and_eq_true] at h'
    have hvs : (Ty.adt i a vs).isStructureFree = true := by simpa [Ty.isStructureFree] using h'.2
    erw [Ty.up_inr i a fs vs h hvs y] at hv
    exact relAlts_up d i a (k + 1) vs hvs y v hv
termination_by _ vs => sizeOf vs
decreasing_by all_goals first
  | decreasing_tactic
  | (simp_wf; simp only [] at *; have := Field.sizeOf_map_ty fs; omega)
end

theorem rel_sorted? : {t : Ty} → {s : Code L t} → {x : Term (L.sort t)} → Code.sorted? t s = some x → (v : t.den T) →
    (Rel M L t v s ↔ RelV L t v (x.denote M))
  | .fn .., _, _, h, _ => nomatch h
  | .dsl k _, _, _, h, _ => by
    cases k <;> simp only [Code.sorted?, Dsl.coding, DslCoding.sorted?, reduceCtorEq] at h <;> cases h <;> exact Iff.rfl
  | .list _, _, _, h, _ | .int, _, _, h, _ | .str, _, _, h, _ | .tuple _, _, _, h, _ | .adt .., _, _, h, _ | .param _, _, _, h, _
  | .bag _, _, _, h, _ | .table .., _, _, h, _ | .point _, _, _, h, _ | .id, _, _, h, _ | .span, _, _, h, _ | .bool, _, _, h, _ => by
    cases h; exact Iff.rfl

theorem rel_sorted {t : Ty} {s : Code L t} {h : t.termCoded = true} (v : t.den T) :
    Rel M L t v s ↔ RelV L t v ((Code.sorted t s h).denote M) :=
  rel_sorted? Code.sorted?_eq v

theorem rel_ofSorted? : {t : Ty} → {x : Term (L.sort t)} → {s : Code L t} → Code.ofSorted? t x = some s → (v : t.den T) →
    (Rel M L t v s ↔ RelV L t v (x.denote M))
  | .fn .., _, _, h, _ => nomatch h
  | .dsl k _, _, _, h, _ => by
    cases k <;> simp only [Code.ofSorted?, Dsl.coding, DslCoding.ofSorted?, reduceCtorEq] at h <;> cases h <;>
      exact Iff.rfl
  | .list _, _, _, h, _ | .int, _, _, h, _ | .str, _, _, h, _ | .tuple _, _, _, h, _ | .adt .., _, _, h, _ | .param _, _, _, h, _
  | .bag _, _, _, h, _ | .table .., _, _, h, _ | .point _, _, _, h, _ | .id, _, _, h, _ | .span, _, _, h, _ | .bool, _, _, h, _ => by
    cases h; exact Iff.rfl

theorem rel_ofSorted {t : Ty} {x : Term (L.sort t)} {h : t.termCoded = true} (v : t.den T) :
    Rel M L t v (Code.ofSorted t x h) ↔ RelV L t v (x.denote M) := by
  exact rel_ofSorted? Code.ofSorted?_some v

theorem rel_share : {t : Ty} → {v : t.den T} → {s : Code L t} → Rel M L t v s → Rel M L t v (Code.share t s)
  | .fn .., _, _, h => h
  | .list _, _, s, h | .tuple _, _, s, h | .adt .., _, s, h | .param _, _, s, h | .bag _, _, s, h
  | .table .., _, s, h | .id, _, s, h
  | .bool, _, s, h | .int, _, s, h | .point _, _, s, h | .span, _, s, h | .str, _, s, h => by
    simp only [Code.share, Rel, Term.denote_share] at h ⊢; exact h
  | .dsl k _, _, s, h => by
    cases k <;> first
      | exact h
      | (simp only [Code.share, Dsl.coding, DslCoding.share, Rel, DslRel] at h ⊢
         exact (Term.denote_share M s).symm ▸ h)

theorem rels_share : {ts : List Ty} → {vs : Ty.dens T ts} → {ss : Codes L ts} → Rels M L ts vs ss →
    Rels M L ts vs (Codes.share ts ss)
  | [], _, _, _ => trivial
  | _ :: _, _, _, ⟨h, hs⟩ => ⟨rel_share h, rels_share hs⟩

theorem rels_sorted : {ts : List Ty} → {ss : Codes L ts} → {xs : List (Σ s, Term s)} → Codes.sorted? ts ss = some xs →
    (vs : Ty.dens T ts) → Rels M L ts vs ss → RelVs L ts vs (xs.map (·.2.denote M))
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
        exact ⟨_, _, rfl, (rel_sorted? hx v).1 h1, rels_sorted hy vs h2⟩

theorem rels_ofItems : {ts : List Ty} → {xs : SlotItems (ts.map L.sort)} → {ss : Codes L ts} →
    Codes.ofItems? ts xs = some ss → (vs : Ty.dens T ts) → RelVs L ts vs (SlotItems.denotes M xs) → Rels M L ts vs ss
  | [], (), _, _, _, _ => trivial
  | t :: ts, (x, xs), ss, h, (v, vs), hr => by
    cases hx : Code.ofSorted? t x with
    | none => simp [Codes.ofItems?, hx] at h
    | some s =>
      cases hy : Codes.ofItems? (L := L) ts xs with
      | none => simp [Codes.ofItems?, hx, hy] at h
      | some ss' =>
        simp only [Codes.ofItems?, hx, hy, bind, Option.bind, pure] at h
        cases h
        obtain ⟨w, ws, e, h1, h2⟩ := hr
        simp only [SlotItems.denotes, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨(rel_ofSorted? hx v).2 h1, rels_ofItems hy vs h2⟩

theorem var_rel : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → (ρ : Ty.dens T Γ) → (σ : Codes L Γ) → Rels M L Γ ρ σ →
    Rel M L t (v.get ρ) (v.code σ)
  | _ :: _, _, .here, (_, _), (_, _), h => h.1
  | _ :: _, _, .there v, (_, _), (_, _), h => var_rel v _ _ h.2

theorem rels_append : {a b : List Ty} → (x : Ty.dens T a) → (y : Ty.dens T b) → (s : Codes L a) → (t : Codes L b) →
    Rels M L a x s → Rels M L b y t → Rels M L (a ++ b) (Dens.append x y) (Codes.append s t)
  | [], _, (), _, (), _, _, h => h
  | _ :: _, _, (_, _), _, (_, _), _, h1, h2 => ⟨h1.1, rels_append _ _ _ _ h1.2 h2⟩

theorem holds_and (a b : Term .bool) : Holds M (.and a b) ↔ Holds M a ∧ Holds M b := by
  simp [Holds, Term.denote, Val.toBool]

theorem holds_andT (a b : Term .bool) : Holds M (andT a b) ↔ Holds M a ∧ Holds M b := by
  unfold andT
  split <;> simp_all [Holds, Term.denote, Val.toBool]

theorem holds_tt : Holds M tt := rfl

theorem holds_ite (c a b : Term .bool) : Holds M (.ite c a b) ↔ if (c.denote M).toBool then Holds M a else Holds M b := by
  simp only [Holds, Term.denote]; split <;> simp

theorem denote_andT (a b : Term .bool) (x y : Bool) (ha : a.denote M = .bool x) (hb : b.denote M = .bool y) :
    (andT a b).denote M = .bool (x && y) := by
  unfold andT
  split <;> simp_all [Term.denote, Val.toBool]

theorem rel_ite? {t : Ty} {c : Term .bool} {a b r : Code L t} (h : Code.ite? t c a b = some r) (x : t.den T)
    (hx : Rel M L t x (if (c.denote M).toBool then a else b)) : Rel M L t x r := by
  unfold Code.ite? at h
  cases hta : Code.sorted? t a with
  | none => simp [hta] at h
  | some ta =>
    cases htb : Code.sorted? t b with
    | none => simp [hta, htb] at h
    | some tb =>
      simp only [hta, htb, bind, Option.bind] at h
      rw [rel_ofSorted? h]
      simp only [Term.denote]
      split
      · rename_i hc; simp only [hc, ite_true] at hx; exact (rel_sorted? hta x).1 hx
      · rename_i hc; simp only [hc] at hx; exact (rel_sorted? htb x).1 hx

end

section
variable {M : SolverModel}

theorem holds_ite_tt {c a : Term .bool} {b : Bool} (h : (c.denote M).toBool = b) : Holds M (.ite c a tt) ↔ (b = true → Holds M a) := by
  rw [holds_ite, h]; cases b <;> simp [holds_tt]

theorem holds_ite_hit {c a : Term .bool} : Holds M (.ite c a tt) ↔ (Holds M c → Holds M a) := by
  rw [holds_ite]; unfold Holds; cases (c.denote M).toBool <;> simp; rfl

theorem holds_ite_split {c a : Term .bool} {Q R : Prop} (h : Holds M c → (Holds M a ↔ Q) ∧ (Holds M a → R)) :
    (Holds M (.ite c a tt) ↔ (Holds M c → Q)) ∧ (Holds M (.ite c a tt) → Holds M c → R) := by
  rw [holds_ite_hit]
  exact ⟨imp_congr_right fun hc => (h hc).1, fun ha hc => (h hc).2 (ha hc)⟩

end

end Tazuna.Smt
