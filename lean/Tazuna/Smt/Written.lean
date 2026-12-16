import Tazuna.Smt.State

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

def andAll : List (Term .bool) → Term .bool
  | [] => tt
  | c :: cs => andT c (andAll cs)

def guardT (f c : Term .bool) : Term .bool :=
  match c with
  | .bool true => tt
  | _ => .or (.not f) c

def iteT (c a b : Term .bool) : Term .bool :=
  match a, b with
  | .bool true, .bool true => tt
  | _, _ => .ite c a b

def sizeLeT {ss : List SmtSort} (n : Option Nat) (k : Nat) (S : List (Slot ss)) : Term .bool :=
  match n with
  | some n => if n < k then .le (sizeT S) (.int n) else tt
  | none => tt

def asking (cs : List (Term .bool)) : List (Term .bool) := cs.filter fun c => match c with | .bool true => false | _ => true

def slotsCapT {ss : List SmtSort} (top : Option Nat) (k : Nat) (S : List (Slot ss)) (item : SlotItems ss → Term .bool) :
    Term .bool :=
  andT (sizeLeT top k S) (andAll (S.map fun sl => guardT sl.1 (item sl.2)))

section
variable (L : Layout)

/-- The bound of each field `j, j + 1, …` of constructor `k` of `x`, by `f`. -/
def capFieldsWith (d k : Nat) : (ts : List Ty) → ((t : Ty) → t ∈ ts → Term (L.sort t) → Term .bool) →
    Term (.dt d) → Nat → Term .bool
  | [], _, _, _ => tt
  | t :: ts, f, x, j => andT (f t List.mem_cons_self (.sel d k j x))
      (capFieldsWith d k ts (fun u h => f u (List.mem_cons_of_mem _ h)) x (j + 1))

/-- The bound of the fields of whichever constructor `k, k + 1, …` `x` is, by `f`. -/
def capAltsWith (d : Nat) : Nat → (vs : List (Alt Ty)) →
    ((a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Term (L.sort t) → Term .bool) → Term (.dt d) → Term .bool
  | _, [], _, _ => tt
  | k, a :: vs, f, x => iteT (Term.is d k x) (capFieldsWith L d k a.tys (f a List.mem_cons_self) x 0)
      (capAltsWith d (k + 1) vs (fun b h => f b (List.mem_cons_of_mem _ h)) x)

def capT (T : List TypeDecl) (n : Option Nat) : (t : Ty) → Term (L.sort t) → Term .bool
  | .list t, x => match L.coll? (.list t) [t] with
    | some (_, k, dt) => slotsCapT n k (slotsOf (L.dtOf (.list t)) dt k [L.sort t] x) fun xs => capT T n t xs.1
    | none => tt
  | .bag t, x => match L.coll? (.bag t) [t] with
    | some (_, k, dt) => slotsCapT n k (slotsOf (L.dtOf (.bag t)) dt k [L.sort t] x) fun xs => capT T n t xs.1
    | none => tt
  | .table k w, x => match L.coll? (.table k w) [k, w] with
    | some (_, m, dt) => slotsCapT n m (slotsOf (L.dtOf (.table k w)) dt m [L.sort k, L.sort w] x) fun xs =>
        andT (capT T n k xs.1) (capT T n w xs.2.1)
    | none => tt
  | .tuple ts, x => match L.find? (.tuple ts) with
    | some _ => capFieldsWith L (L.dtOf (.tuple ts)) 0 ts (fun t _ y => capT T n t y) x 0
    | none => tt
  | .adt i a, x => match L.find? (.adt i a) with
    | some _ => capAltsWith L (L.dtOf (.adt i a)) 0 (TypeDecl.altsAt T i a) (fun _ _ t _ y => capT T n t y) x
    | none => tt
  | _, _ => tt
termination_by t => t.size T

def namedT (T : List TypeDecl) (n : Option Nat) (m : Nat) : (t : Ty) → Term (L.sort t) → Term .bool
  | .list t, x => match L.coll? (.list t) [t] with
    | some (_, k, dt) => slotsCapT (some m) k (slotsOf (L.dtOf (.list t)) dt k [L.sort t] x) fun xs => capT L T n t xs.1
    | none => tt
  | .bag t, x => match L.coll? (.bag t) [t] with
    | some (_, k, dt) => slotsCapT (some m) k (slotsOf (L.dtOf (.bag t)) dt k [L.sort t] x) fun xs => capT L T n t xs.1
    | none => tt
  | .table k w, x => match L.coll? (.table k w) [k, w] with
    | some (_, m', dt) => slotsCapT (some m) m' (slotsOf (L.dtOf (.table k w)) dt m' [L.sort k, L.sort w] x) fun xs => andT (capT L T n k xs.1) (capT L T n w xs.2.1)
    | none => tt
  | t, x => capT L T n t x

def fieldBoundT (T : List TypeDecl) (w : Written) (j : Nat) (t : Ty) (x : Term (L.sort t)) : Term .bool :=
  match w.fields.lookup j with
  | some m => namedT L T w.maxItems m t x
  | none => capT L T w.maxItems t x

def fieldsRT (T : List TypeDecl) (w : Written) (d k : Nat) : List Ty → Term (.dt d) → Nat → Term .bool
  | [], _, _ => tt
  | t :: ts, x, j => andT (fieldBoundT L T w j t (.sel d k j x)) (fieldsRT T w d k ts x (j + 1))

def altsRT (T : List TypeDecl) (w : Written) (d : Nat) : Nat → List (Alt Ty) → Term (.dt d) → Term .bool
  | _, [], _ => tt
  | k, ⟨_, fs⟩ :: vs, x => iteT (Term.is d k x) (fieldsRT L T w d k (fs.map Field.ty) x 0) (altsRT T w d (k + 1) vs x)

def dataT (T : List TypeDecl) (w : Written) : (t : Ty) → Term (L.sort t) → Term .bool
  | .adt i a, x => match L.find? (.adt i a) with
    | some _ => altsRT L T w (L.dtOf (.adt i a)) 0 (TypeDecl.altsAt T i a) x
    | none => tt
  | t, x => capT L T w.maxItems t x

def instancesT (w : Written) {d e : Ty} : (ms : List (MachineV T d e)) → PerMachine (fun m => Term (L.sort m.table)) ms → Term .bool
  | [], .nil => tt
  | m :: ms, .cons x xs => andT (match L.coll? m.table [m.key, m.state] with
      | some (_, k, dt) => slotsCapT (w.machine m.name) k (slotsOf (L.dtOf m.table) dt k [L.sort m.key, L.sort m.state] x) fun ys =>
          andT (capT L T w.maxItems m.key ys.1) (capT L T w.maxItems m.state ys.2.1)
      | none => tt) (instancesT w ms xs)

def boundsT {v : ServiceV T} (data : Term (L.sort v.data)) (tables : PerMachine (fun m => Term (L.sort m.table)) v.machines) : Term .bool :=
  andT (dataT L T L.written v.data data) (instancesT L L.written v.machines tables)

def inputT {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} : SymInput L v lf n → Term .bool
  | .command i caller payload => andT (capT L T L.written.maxItems v.caller caller)
      (capT L T L.written.maxItems (v.commands.get i).payload payload)
  | .query i caller payload => andT (capT L T L.written.maxItems v.caller caller)
      (capT L T L.written.maxItems (v.queries.get i).payload payload)
  | .response k _ _ value => capT L T L.written.maxItems (responseTy lf.shapes[k].result lf.shapes[k].rejection) value
  | .unmatched t _ value => capT L T L.written.maxItems t value
  | .event i value => capT L T L.written.maxItems (v.subscriptions.get i).event value
  | .clock _ => tt
  | .timer j k => capT L T L.written.maxItems (v.machines.get j).key k

end

section
variable {M : SolverModel} {L : Layout}

theorem holds_guardT (f c : Term .bool) (b : Bool) (hf : f.denote M = .bool b) :
    Holds M (guardT f c) ↔ (b = true → Holds M c) := by
  unfold guardT
  split
  · exact iff_of_true rfl fun _ => rfl
  · cases b <;> simp [Holds, Term.denote, hf, Val.toBool]

theorem holds_iteT (c a b : Term .bool) : Holds M (iteT c a b) ↔ if (c.denote M).toBool then Holds M a else Holds M b := by
  unfold iteT
  split
  · split <;> exact iff_of_true rfl rfl
  · exact holds_ite c a b

theorem holds_sizeLeT {ss : List SmtSort} {S : List (Slot ss)} {sv : List (Bool × List Val)} (hS : SlotsDen M S sv)
    (n : Option Nat) (k : Nat) (hk : sv.length = k) :
    Holds M (sizeLeT n k S) ↔ Written.le n (occupied sv).length = true := by
  have hle : (occupied sv).length ≤ k := hk ▸ List.length_filterMap_le _ sv
  cases n with
  | none => simp [sizeLeT, Written.le, holds_tt]
  | some n =>
    simp only [sizeLeT, Written.le, decide_eq_true_eq]
    split
    · simp only [Holds, Term.denote, sizeT_den hS, Val.toBool, Val.toInt, decide_eq_true_eq]
      omega
    · simp only [holds_tt, true_iff]; omega

theorem holds_guards {α : Type} {ss : List SmtSort} {E : α → List Val → Prop} {item : SlotItems ss → Term .bool}
    {P : α → Prop} (hitem : ∀ (xs : SlotItems ss) y, E y (SlotItems.denotes M xs) → (Holds M (item xs) ↔ P y)) :
    (S : List (Slot ss)) → (sv : List (Bool × List Val)) → SlotsDen M S sv → (ys : List α) → Holds2 E ys sv →
    (Holds M (andAll (S.map fun sl => guardT sl.1 (item sl.2))) ↔ ∀ y ∈ ys, P y)
  | [], [], _, ys, hh => by
    cases ys with
    | nil => simp [andAll, holds_tt]
    | cons _ _ => simp [Holds2, occupied, Forall2] at hh
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hxs, hS⟩, ys, hh => by
    simp only [List.map_cons, andAll, holds_andT, holds_guardT f _ b hf]
    cases b with
    | false =>
      have hh' : Holds2 E ys sv := by simpa [Holds2, occupied] using hh
      simp only [Bool.false_eq_true, false_implies, true_and]
      exact holds_guards hitem S sv hS ys hh'
    | true =>
      cases ys with
      | nil => simp [Holds2, occupied, Forall2] at hh
      | cons y ys =>
        have hh0 : E y vs ∧ Holds2 E ys sv := by simpa [Holds2, occupied, Forall2] using hh
        rw [holds_guards hitem S sv hS ys hh0.2, hitem xs y (hxs ▸ hh0.1)]
        simp

theorem holds_slotsCapT {α : Type} {ss : List SmtSort} {E : α → List Val → Prop} {item : SlotItems ss → Term .bool}
    {P : α → Prop} (hitem : ∀ (xs : SlotItems ss) y, E y (SlotItems.denotes M xs) → (Holds M (item xs) ↔ P y))
    {S : List (Slot ss)} {sv : List (Bool × List Val)} (hS : SlotsDen M S sv) {ys : List α} (hh : Holds2 E ys sv)
    (top : Option Nat) (k : Nat) (hk : sv.length = k) :
    Holds M (slotsCapT top k S item) ↔ Written.le top ys.length = true ∧ ∀ y ∈ ys, P y := by
  rw [slotsCapT, holds_andT, holds_sizeLeT hS top k hk, holds_guards hitem S sv hS ys hh, holds2_length hh]

theorem one_term {s : SmtSort} {xs : SlotItems [s]} {z : Val} (h : SlotItems.denotes M xs = [z]) :
    xs.1.denote M = z := by
  obtain ⟨x, ⟨⟩⟩ := xs
  simpa [Term.denotes] using h

theorem two_terms {s1 s2 : SmtSort} {xs : SlotItems [s1, s2]} {zk zv : Val} (h : SlotItems.denotes M xs = [zk, zv]) :
    xs.1.denote M = zk ∧ xs.2.1.denote M = zv := by
  obtain ⟨a, b, ⟨⟩⟩ := xs
  simpa [Term.denotes] using h

theorem relDAlts_ctor (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (y : (Ty.semAltsWith Dsl.base T vs).1) → (v : Val) →
    RelStructureFreeAlts L d k vs y v → ∃ k' vals, k ≤ k' ∧ v = .ctor d k' vals
  | k, _ :: _, .inl _, _, ⟨vals, hv, _⟩ => ⟨k, vals, Nat.le_refl k, hv⟩
  | k, _ :: vs, .inr y, v, h => by
    obtain ⟨k', vals, hk, hv⟩ := relDAlts_ctor d (k + 1) vs y v h
    exact ⟨k', vals, by omega, hv⟩

theorem all_perm {α : Type} {P : α → Bool} {ys xs : List α} (h : ys.Perm xs) :
    (∀ y ∈ ys, P y = true) ↔ xs.all P = true := by
  rw [List.all_eq_true]
  exact ⟨fun hy x hx => hy x (h.mem_iff.2 hx), fun hx y hy => hx y (h.mem_iff.1 hy)⟩

theorem capFieldsWith_iff {P : (t : Ty) → t.den0 T → Bool} (d k : Nat) : (ts : List Ty) →
    (f : (t : Ty) → t ∈ ts → Term (L.sort t) → Term .bool) →
    (∀ t (h : t ∈ ts) (x : Term (L.sort t)) (y : t.den0 T), RelStructureFree L t y (x.denote M) →
      (Holds M (f t h x) ↔ P t y = true)) →
    (x : Term (.dt d)) → (vals : List Val) → x.denote M = .ctor d k vals → (j : Nat) →
    (y : (Ty.semsWith Dsl.base T ts).1) → RelStructureFrees L ts y (vals.drop j) →
    (Holds M (capFieldsWith L d k ts f x j) ↔ Dens.all ts y (fun t _ z => P t z) = true)
  | [], _, _, _, _, _, _, (), _ => by simp [capFieldsWith, Dens.all, holds_tt]
  | t :: ts, f, hf, x, vals, hx, j, (y, ys), ⟨w, ws, hd, hw, hws⟩ => by
    have hj : vals[j]? = some w := by
      have := List.getElem?_drop (xs := vals) (i := j) (j := 0); rw [hd] at this; simpa using this.symm
    have hj1 : vals.drop (j + 1) = ws := by rw [← List.drop_drop, hd]; rfl
    have hsel : (Term.sel (s := L.sort t) d k j x).denote M = w := by simp [sel_ctorT j hx, hj]
    simp only [capFieldsWith, Dens.all, holds_andT, Bool.and_eq_true]
    rw [hf t _ _ y (hsel ▸ hw), capFieldsWith_iff d k ts _ (fun u h => hf u (List.mem_cons_of_mem _ h)) x vals hx
      (j + 1) ys (hj1 ▸ hws)]

theorem capAltsWith_iff {P : (t : Ty) → t.den0 T → Bool} (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) →
    (f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Term (L.sort t) → Term .bool) →
    (∀ a (ha : a ∈ vs) t (h : t ∈ a.tys) (x : Term (L.sort t)) (y : t.den0 T), RelStructureFree L t y (x.denote M) →
      (Holds M (f a ha t h x) ↔ P t y = true)) →
    (x : Term (.dt d)) → (y : (Ty.semAltsWith Dsl.base T vs).1) → RelStructureFreeAlts L d k vs y (x.denote M) →
    (Holds M (capAltsWith L d k vs f x) ↔ Dens.all _ (Alts.view y).2 (fun t _ z => P t z) = true)
  | _, [], _, _, _, y, _ => nomatch y
  | k, a :: vs, f, hf, x, .inl y, ⟨vals, hv, hr⟩ => by
    have hc : (Term.is d k x).denote M = .bool true := by simp [Term.denote, hv]
    simp only [capAltsWith, holds_iteT, hc]
    exact capFieldsWith_iff d k a.tys _ (hf a List.mem_cons_self) x vals hv 0 y (by simpa using hr)
  | k, a :: vs, f, hf, x, .inr y, hr => by
    obtain ⟨k', vals, hk, hv⟩ := relDAlts_ctor d (k + 1) vs y _ hr
    have hc : (Term.is d k x).denote M = .bool false := by simp [Term.denote, hv]; omega
    simp only [capAltsWith, holds_iteT, hc]
    exact capAltsWith_iff d (k + 1) vs _ (fun b h => hf b (List.mem_cons_of_mem _ h)) x y hr

theorem capT_iff (n : Option Nat) : (t : Ty) → (x : Term (L.sort t)) → (y : t.den0 T) → RelStructureFree L t y (x.denote M) →
    (Holds M (capT L T n t x) ↔ Ty.maxItemsOk n t y = true)
  | .list t, x, xs, h => by
    obtain ⟨d, k, dt, sv, hc, hl, hv, hw, hh⟩ := (RelWith_list L).1 h
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hc).1
    subst e
    have hS := slotsOf_den _ dt [L.sort t] x sv hv hw
    rw [hl] at hS
    simp only [capT, hc, Ty.maxItemsOk, Bool.and_eq_true]
    rw [holds_slotsCapT (P := fun y => Ty.maxItemsOk n t y = true) (fun ys y ⟨z, hz, hyz⟩ =>
      capT_iff n t ys.1 y (by rw [one_term hz]; exact hyz)) hS hh n k hl]
    exact and_congr_right fun _ => all_perm (List.Perm.refl (show List (t.den0 T) from xs))
  | .bag t, x, xs, h => by
    obtain ⟨d, k, dt, sv, hc, hl, hv, hw, ys, hp, hh⟩ := (RelWith_bag L).1 h
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hc).1
    subst e
    have hS := slotsOf_den _ dt [L.sort t] x sv hv hw
    rw [hl] at hS
    simp only [capT, hc, Ty.maxItemsOk, Bool.and_eq_true]
    rw [holds_slotsCapT (P := fun y => Ty.maxItemsOk n t y = true) (fun ys y ⟨z, hz, hyz⟩ =>
      capT_iff n t ys.1 y (by rw [one_term hz]; exact hyz)) hS hh n k hl, all_perm hp, hp.length_eq]
  | .table k w, x, tb, h => by
    obtain ⟨d, m, dt, sv, hc, hl, hv, hw, ys, hp, hh⟩ := (RelWith_table L).1 h
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hc).1
    subst e
    have hS := slotsOf_den _ dt [L.sort k, L.sort w] x sv hv hw
    rw [hl] at hS
    simp only [capT, hc, Ty.maxItemsOk, Bool.and_eq_true]
    rw [holds_slotsCapT (P := fun e => (Ty.maxItemsOk n k e.1 && Ty.maxItemsOk n w e.2) = true)
      (fun xs e ⟨zk, zv, hz, hk, hv⟩ => by
        obtain ⟨h0, h1⟩ := two_terms hz
        rw [holds_andT, capT_iff n k xs.1 e.1 (h0 ▸ hk), capT_iff n w xs.2.1 e.2 (h1 ▸ hv), Bool.and_eq_true])
      hS hh n m hl, all_perm hp, hp.length_eq]
  | .tuple ts, x, y, h => by
    obtain ⟨d, k, vals, hf, hv, hr⟩ := (RelWith_tuple L).1 h
    simp only [capT, hf, Ty.maxItemsOk_tuple]
    have e := Layout.dtOf_eq hf
    subst e
    exact capFieldsWith_iff _ 0 ts _ (fun t _ x y h => capT_iff n t x y h) x vals hv 0 y (by simpa using hr)
  | .adt i a, x, y, h => by
    obtain ⟨d, k, hf, hr⟩ := (RelWith_adt L).1 h
    simp only [capT, hf, Ty.maxItemsOk_adt]
    have e := Layout.dtOf_eq hf
    subst e
    exact capAltsWith_iff _ 0 _ _ (fun _ _ t _ x y h => capT_iff n t x y h) x (Adt.toAlts y) hr
  | .int, _, _, _ | .str, _, _, _ | .point _, _, _, _ | .span, _, _, _ | .bool, _, _, _ | .id, _, _, _
  | .dsl .., _, _, _ | .fn .., _, _, _ | .param _, _, _, _ => by simp [capT, Ty.maxItemsOk, holds_tt]
termination_by t => t.size T

theorem namedT_iff (n : Option Nat) (m : Nat) : (t : Ty) → (x : Term (L.sort t)) → (y : t.den0 T) → RelStructureFree L t y (x.denote M) →
    (Holds M (namedT L T n m t x) ↔ Ty.named n m t y = true)
  | .list t, x, xs, h => by
    obtain ⟨d, k, dt, sv, hc, hl, hv, hw, hh⟩ := (RelWith_list L).1 h
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hc).1
    subst e
    have hS := slotsOf_den _ dt [L.sort t] x sv hv hw
    rw [hl] at hS
    simp only [namedT, hc, Ty.named, Bool.and_eq_true]
    rw [holds_slotsCapT (P := fun y => Ty.maxItemsOk n t y = true) (fun ys y ⟨z, hz, hyz⟩ =>
      capT_iff n t ys.1 y (by rw [one_term hz]; exact hyz)) hS hh (some m) k hl]
    exact and_congr_right fun _ => all_perm (List.Perm.refl (show List (t.den0 T) from xs))
  | .bag t, x, xs, h => by
    obtain ⟨d, k, dt, sv, hc, hl, hv, hw, ys, hp, hh⟩ := (RelWith_bag L).1 h
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hc).1
    subst e
    have hS := slotsOf_den _ dt [L.sort t] x sv hv hw
    rw [hl] at hS
    simp only [namedT, hc, Ty.named, Bool.and_eq_true]
    rw [holds_slotsCapT (P := fun y => Ty.maxItemsOk n t y = true) (fun ys y ⟨z, hz, hyz⟩ =>
      capT_iff n t ys.1 y (by rw [one_term hz]; exact hyz)) hS hh (some m) k hl, all_perm hp, hp.length_eq]
    rfl
  | .table k w, x, tb, h => by
    obtain ⟨d, m', dt, sv, hc, hl, hv, hw, ys, hp, hh⟩ := (RelWith_table L).1 h
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hc).1
    subst e
    have hS := slotsOf_den _ dt [L.sort k, L.sort w] x sv hv hw
    rw [hl] at hS
    simp only [namedT, hc, Ty.named, Bool.and_eq_true]
    rw [holds_slotsCapT (P := fun e => (Ty.maxItemsOk n k e.1 && Ty.maxItemsOk n w e.2) = true)
      (fun xs e ⟨zk, zv, hz, hk, hv⟩ => by
        obtain ⟨h0, h1⟩ := two_terms hz
        rw [holds_andT, capT_iff n k xs.1 e.1 (h0 ▸ hk), capT_iff n w xs.2.1 e.2 (h1 ▸ hv), Bool.and_eq_true])
      hS hh (some m) m' hl, all_perm hp, hp.length_eq]
    rfl
  | .tuple _, x, y, h | .adt .., x, y, h | .int, x, y, h | .str, x, y, h | .point _, x, y, h | .span, x, y, h
  | .bool, x, y, h | .id, x, y, h | .dsl .., x, y, h | .fn .., x, y, h | .param _, x, y, h => capT_iff n _ x y h

theorem fieldBoundT_iff (w : Written) (j : Nat) (t : Ty) (x : Term (L.sort t)) (y : t.den0 T) (h : RelStructureFree L t y (x.denote M)) :
    Holds M (fieldBoundT L T w j t x) ↔ w.field j t y = true := by
  unfold fieldBoundT Written.field
  cases w.fields.lookup j with
  | some m => exact namedT_iff w.maxItems m t x y h
  | none => exact capT_iff w.maxItems t x y h

theorem fieldsRT_iff (w : Written) (d k : Nat) : (ts : List Ty) → (x : Term (.dt d)) → (vals : List Val) →
    x.denote M = .ctor d k vals → (j : Nat) → (y : (Ty.semsWith Dsl.base T ts).1) → RelStructureFrees L ts y (vals.drop j) →
    (Holds M (fieldsRT L T w d k ts x j) ↔ w.fieldsFrom j ts y = true)
  | [], _, _, _, _, _, _ => by simp [fieldsRT, Written.fieldsFrom, holds_tt]
  | t :: ts, x, vals, hx, j, (y, ys), ⟨v, vs, hd, hv, hvs⟩ => by
    have hj : vals[j]? = some v := by
      have := List.getElem?_drop (xs := vals) (i := j) (j := 0); rw [hd] at this; simpa using this.symm
    have hj1 : vals.drop (j + 1) = vs := by rw [← List.drop_drop, hd]; rfl
    have hsel : (Term.sel (s := L.sort t) d k j x).denote M = v := by simp [sel_ctorT j hx, hj]
    simp only [fieldsRT, Written.fieldsFrom, holds_andT, Bool.and_eq_true]
    rw [fieldBoundT_iff w j t _ y (hsel ▸ hv), fieldsRT_iff w d k ts x vals hx (j + 1) ys (hj1 ▸ hvs)]

theorem altsRT_iff (w : Written) (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (x : Term (.dt d)) →
    (y : (Ty.semAltsWith Dsl.base T vs).1) → RelStructureFreeAlts L d k vs y (x.denote M) →
    (Holds M (altsRT L T w d k vs x) ↔ w.alts vs y = true)
  | _, [], _, y, _ => nomatch y
  | k, ⟨_, fs⟩ :: vs, x, .inl y, ⟨vals, hv, hr⟩ => by
    have hc : (Term.is d k x).denote M = .bool true := by simp [Term.denote, hv]
    simp only [altsRT, Written.alts, holds_iteT, hc]
    exact fieldsRT_iff w d k _ x vals hv 0 _ hr
  | k, ⟨_, fs⟩ :: vs, x, .inr y, hr => by
    obtain ⟨k', vals, hk, hv⟩ := relDAlts_ctor d (k + 1) vs y _ hr
    have hc : (Term.is d k x).denote M = .bool false := by simp [Term.denote, hv]; omega
    simp only [altsRT, Written.alts, holds_iteT, hc]
    exact altsRT_iff w d (k + 1) vs x y hr

theorem dataT_iff (w : Written) : (t : Ty) → (x : Term (L.sort t)) → (y : t.den0 T) → RelStructureFree L t y (x.denote M) →
    (Holds M (dataT L T w t x) ↔ w.data t y = true)
  | .adt i a, x, y, h => by
    obtain ⟨d, k, hf, hr⟩ := (RelWith_adt L).1 h
    simp only [dataT, hf, Written.data]
    have e := Layout.dtOf_eq hf
    subst e
    exact altsRT_iff w _ 0 _ x (Adt.toAlts y) hr
  | .tuple _, x, y, h | .list _, x, y, h | .bag _, x, y, h | .table .., x, y, h | .int, x, y, h | .str, x, y, h
  | .point _, x, y, h | .span, x, y, h | .bool, x, y, h | .id, x, y, h | .dsl .., x, y, h | .fn .., x, y, h
  | .param _, x, y, h => capT_iff w.maxItems _ x y h

theorem instancesOf_all {d e : Ty} (m : MachineV T d e) (tbl : m.table.den0 T)
    (Q : m.key.den0 T → m.state.den0 T → Bool) :
    (instancesOf m tbl).length = tbl.1.length ∧
      ((instancesOf m tbl).all (fun i => Q i.key i.state) = true ↔ ∀ e ∈ tbl.1, Q e.1 e.2 = true) := by
  have hp := List.mergeSort_perm (tbl.1.map fun (k, x) => instOf m k x) (keyLE m)
  refine ⟨by simp [instancesOf, hp.length_eq], ?_⟩
  rw [instancesOf, List.all_eq_true]
  constructor
  · intro h e he
    exact h (instOf m e.1 e.2) (hp.mem_iff.2 (List.mem_map.2 ⟨e, he, rfl⟩))
  · intro h i hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 hi)
    exact h e he

theorem instancesT_iff (w : Written) {v : ServiceV T} : (ms : List (MachineV T v.data v.event)) →
    (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (sms : Step.Machines ms) →
    MachinesRel M L ms xs sms →
    (Holds M (instancesT L w ms xs) ↔ w.instances ms sms = true)
  | [], .nil, .nil, _ => by simp [instancesT, Written.instances, holds_tt]
  | m :: ms, .cons x xs, .cons insts sms, ⟨⟨tbl, hrel, hi⟩, hrest⟩ => by
    subst hi
    have hD : RelStructureFree L (.table m.key m.state) tbl (x.denote M) := relV_up _ m.table_isStructureFree tbl _ hrel
    obtain ⟨d, k, dt, sv, hc, hl, hv, hw, ys, hp, hh⟩ := (RelWith_table L).1 hD
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hc).1
    subst e
    have hS := slotsOf_den (L.dtOf (.table m.key m.state)) dt [L.sort m.key, L.sort m.state] x sv hv hw
    rw [hl] at hS
    obtain ⟨hlen, hall⟩ := instancesOf_all m tbl fun a b => Ty.maxItemsOk w.maxItems m.key a && Ty.maxItemsOk w.maxItems m.state b
    simp only [instancesT]
    simp only [MachineV.table, hc, Written.instances, holds_andT, Bool.and_eq_true, instancesIn_val]
    rw [holds_slotsCapT (P := fun e => (Ty.maxItemsOk w.maxItems m.key e.1 && Ty.maxItemsOk w.maxItems m.state e.2) = true)
      (fun ys e ⟨zk, zv, hz, hk, hv⟩ => by
        obtain ⟨h0, h1⟩ := two_terms hz
        rw [holds_andT, capT_iff _ m.key ys.1 e.1 (h0 ▸ hk), capT_iff _ m.state ys.2.1 e.2 (h1 ▸ hv),
          Bool.and_eq_true])
      hS hh _ k hl, instancesT_iff w ms xs sms hrest, hlen, hp.length_eq, hall]
    exact and_congr_left fun _ => and_congr_right fun _ => ⟨fun h e he => h e (hp.mem_iff.2 he),
      fun h e he => h e (hp.mem_iff.1 he)⟩

theorem boundsT_iff {v : ServiceV T} {data : Term (L.sort v.data)} {tables : PerMachine (fun m => Term (L.sort m.table)) v.machines} {r : v.data.den0 T} {sms : Step.Machines v.machines}
    (hr : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree r) (data.denote M)) (hm : MachinesRel M L v.machines tables sms) :
    Holds M (boundsT L data tables) ↔ (L.written.data v.data r && L.written.instances v.machines sms) = true := by
  rw [boundsT, holds_andT, Bool.and_eq_true, dataT_iff _ _ _ _ (relV_up _ v.data_isStructureFree r _ hr),
    instancesT_iff _ _ _ _ hm]

theorem boundsT_state {v : ServiceV T} {lf : LayoutFacts v} {S : SymState L v} {s : State v} (hS : StateRel M L lf S s) :
    Holds M (boundsT L S.data S.machines) ↔ L.written.state s = true :=
  boundsT_iff hS.data hS.machines

theorem inputT_iff {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {hc : v.caller.isStructureFree T = true}
    {inp : SymInput L v lf n} {x : Input v} (h : inp.decode M L hc = some x) :
    Holds M (inputT L inp) ↔ L.written.input x = true := by
  cases inp with
  | command i sc si =>
    obtain ⟨c, y, rfl, h1, h2⟩ := decode_command h
    rw [inputT, holds_andT, capT_iff _ _ _ _ (relV_up _ _ _ _ h1), capT_iff _ _ _ _ (relV_up _ _ _ _ h2)]
    simp [Written.input]
  | query i sc si =>
    obtain ⟨c, y, rfl, h1, h2⟩ := decode_query h
    rw [inputT, holds_andT, capT_iff _ _ _ _ (relV_up _ _ _ _ h1), capT_iff _ _ _ _ (relV_up _ _ _ _ h2)]
    simp [Written.input]
  | response k j to value =>
    obtain ⟨ht, _, y, rfl, -, h1⟩ := decode_response h
    rw [inputT, capT_iff _ _ _ _ (relV_up _ ht _ _ h1)]
    rfl
  | unmatched t to value =>
    obtain ⟨ht, _, y, rfl, -, h1⟩ := decode_response h
    rw [inputT, capT_iff _ _ _ _ (relV_up _ ht _ _ h1)]
    rfl
  | event i sv =>
    obtain ⟨y, rfl, h1⟩ := decode_event h
    rw [inputT, capT_iff _ _ _ _ (relV_up _ _ _ _ h1)]
    rfl
  | clock a =>
    obtain ⟨_, rfl, -⟩ := decode_clock h
    exact iff_of_true holds_tt rfl
  | timer j k =>
    obtain ⟨t, rfl, ht⟩ := decode_timer h
    obtain ⟨rfl, h1⟩ := ht
    rw [inputT, capT_iff _ _ _ _ (relV_up _ _ _ _ h1)]
    rfl

end

end Tazuna.Smt
