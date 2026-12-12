import Tazuna.Smt.State

namespace Tazuna.Smt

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

mutual
def capT (n : Option Nat) : (t : Ty) → Term (L.sort t) → Term .bool
  | .list t, x => match L.coll? (.list t) [t] with
    | some (_, k, dt) => slotsCapT n k (slotsOf (L.dtOf (.list t)) dt k [L.sort t] x) fun xs => capT n t xs.1
    | none => tt
  | .bag t, x => match L.coll? (.bag t) [t] with
    | some (_, k, dt) => slotsCapT n k (slotsOf (L.dtOf (.bag t)) dt k [L.sort t] x) fun xs => capT n t xs.1
    | none => tt
  | .table k w, x => match L.coll? (.table k w) [k, w] with
    | some (_, m, dt) => slotsCapT n m (slotsOf (L.dtOf (.table k w)) dt m [L.sort k, L.sort w] x) fun xs => andT (capT n k xs.1) (capT n w xs.2.1)
    | none => tt
  | .tuple ts, x => match L.find? (.tuple ts) with
    | some _ => capFields n (L.dtOf (.tuple ts)) 0 ts x 0
    | none => tt
  | .adt i a vs, x => match L.find? (.adt i a vs) with
    | some _ => capAlts n (L.dtOf (.adt i a vs)) 0 vs x
    | none => tt
  | _, _ => tt
def capFields (n : Option Nat) (d k : Nat) : List Ty → Term (.dt d) → Nat → Term .bool
  | [], _, _ => tt
  | t :: ts, x, j => andT (capT n t (.sel d k j x)) (capFields n d k ts x (j + 1))
def capAlts (n : Option Nat) (d : Nat) : Nat → List (Alt Ty) → Term (.dt d) → Term .bool
  | _, [], _ => tt
  | k, ⟨_, fs⟩ :: vs, x => iteT (Term.is d k x) (capVariant n d k fs x 0) (capAlts n d (k + 1) vs x)
def capVariant (n : Option Nat) (d k : Nat) : List (Field Ty) → Term (.dt d) → Nat → Term .bool
  | [], _, _ => tt
  | ⟨_, t⟩ :: ts, x, j => andT (capT n t (.sel d k j x)) (capVariant n d k ts x (j + 1))
end

def namedT (n : Option Nat) (m : Nat) : (t : Ty) → Term (L.sort t) → Term .bool
  | .list t, x => match L.coll? (.list t) [t] with
    | some (_, k, dt) => slotsCapT (some m) k (slotsOf (L.dtOf (.list t)) dt k [L.sort t] x) fun xs => capT L n t xs.1
    | none => tt
  | .bag t, x => match L.coll? (.bag t) [t] with
    | some (_, k, dt) => slotsCapT (some m) k (slotsOf (L.dtOf (.bag t)) dt k [L.sort t] x) fun xs => capT L n t xs.1
    | none => tt
  | .table k w, x => match L.coll? (.table k w) [k, w] with
    | some (_, m', dt) => slotsCapT (some m) m' (slotsOf (L.dtOf (.table k w)) dt m' [L.sort k, L.sort w] x) fun xs => andT (capT L n k xs.1) (capT L n w xs.2.1)
    | none => tt
  | t, x => capT L n t x

def fieldBoundT (w : Written) (j : Nat) (t : Ty) (x : Term (L.sort t)) : Term .bool :=
  match w.fields.lookup j with
  | some m => namedT L w.maxItems m t x
  | none => capT L w.maxItems t x

def fieldsRT (w : Written) (d k : Nat) : List Ty → Term (.dt d) → Nat → Term .bool
  | [], _, _ => tt
  | t :: ts, x, j => andT (fieldBoundT L w j t (.sel d k j x)) (fieldsRT w d k ts x (j + 1))

def altsRT (w : Written) (d : Nat) : Nat → List (Alt Ty) → Term (.dt d) → Term .bool
  | _, [], _ => tt
  | k, ⟨_, fs⟩ :: vs, x => iteT (Term.is d k x) (fieldsRT L w d k (fs.map Field.ty) x 0) (altsRT w d (k + 1) vs x)

def recordsT (w : Written) : (t : Ty) → Term (L.sort t) → Term .bool
  | .adt i a vs, x => match L.find? (.adt i a vs) with
    | some _ => altsRT L w (L.dtOf (.adt i a vs)) 0 vs x
    | none => tt
  | t, x => capT L w.maxItems t x

def instancesT (w : Written) {r e : Ty} : (ms : List (MachineV r e)) → PerMachine (fun m => Term (L.sort m.table)) ms → Term .bool
  | [], .nil => tt
  | m :: ms, .cons x xs => andT (match L.coll? m.table [m.key, m.state] with
      | some (_, k, dt) => slotsCapT (w.machine m.name) k (slotsOf (L.dtOf m.table) dt k [L.sort m.key, L.sort m.state] x) fun ys =>
          andT (capT L w.maxItems m.key ys.1) (capT L w.maxItems m.state ys.2.1)
      | none => tt) (instancesT w ms xs)

def boundsT {v : ServiceV} (records : Term (L.sort v.records)) (tables : PerMachine (fun m => Term (L.sort m.table)) v.machines) : Term .bool :=
  andT (recordsT L L.written v.records records) (instancesT L L.written v.machines tables)

def inputT {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat} : SymInput L v shs n → Term .bool
  | .command i caller payload => andT (capT L L.written.maxItems v.caller caller)
      (capT L L.written.maxItems (v.commands.get i).payload payload)
  | .query i caller payload => andT (capT L L.written.maxItems v.caller caller)
      (capT L L.written.maxItems (v.queries.get i).payload payload)
  | .response k _ _ value => capT L L.written.maxItems (responseTy shs[k].result shs[k].rejection) value
  | .unmatched t _ value => capT L L.written.maxItems t value
  | .event i value => capT L L.written.maxItems (v.subscriptions.get i).event value
  | .clock _ => tt
  | .timer j k => capT L L.written.maxItems (v.machines.get j).key k

end

section
variable {M : Model} {L : Layout}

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

theorem relDAlts_ctor (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (y : (Ty.semAltsWith Dsl.base vs).1) → (v : Val) →
    RelStructureFreeAlts L d k vs y v → ∃ k' vals, k ≤ k' ∧ v = .ctor d k' vals
  | k, _ :: _, .inl _, _, ⟨vals, hv, _⟩ => ⟨k, vals, Nat.le_refl k, hv⟩
  | k, _ :: vs, .inr y, v, h => by
    obtain ⟨k', vals, hk, hv⟩ := relDAlts_ctor d (k + 1) vs y v h
    exact ⟨k', vals, by omega, hv⟩

theorem all_perm {α : Type} {P : α → Bool} {ys xs : List α} (h : ys.Perm xs) :
    (∀ y ∈ ys, P y = true) ↔ xs.all P = true := by
  rw [List.all_eq_true]
  exact ⟨fun hy x hx => hy x (h.mem_iff.2 hx), fun hx y hy => hx y (h.mem_iff.1 hy)⟩

mutual
theorem capT_iff (n : Option Nat) : (t : Ty) → (x : Term (L.sort t)) → (y : t.den0) → RelStructureFree L t y (x.denote M) →
    (Holds M (capT L n t x) ↔ Ty.maxItemsOk n t y = true)
  | .list t, x, xs, ⟨d, k, dt, sv, hc, hl, hv, hw, hh⟩ => by
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hc).1
    subst e
    have hS := slotsOf_den _ dt [L.sort t] x sv hv hw
    rw [hl] at hS
    simp only [capT, hc, Ty.maxItemsOk, Bool.and_eq_true]
    rw [holds_slotsCapT (P := fun y => Ty.maxItemsOk n t y = true) (fun ys y ⟨z, hz, hyz⟩ =>
      capT_iff n t ys.1 y (by rw [one_term hz]; exact hyz)) hS hh n k hl]
    exact and_congr_right fun _ => all_perm (List.Perm.refl (show List t.den0 from xs))
  | .bag t, x, xs, ⟨d, k, dt, sv, hc, hl, hv, hw, ys, hp, hh⟩ => by
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hc).1
    subst e
    have hS := slotsOf_den _ dt [L.sort t] x sv hv hw
    rw [hl] at hS
    simp only [capT, hc, Ty.maxItemsOk, Bool.and_eq_true]
    rw [holds_slotsCapT (P := fun y => Ty.maxItemsOk n t y = true) (fun ys y ⟨z, hz, hyz⟩ =>
      capT_iff n t ys.1 y (by rw [one_term hz]; exact hyz)) hS hh n k hl, all_perm hp, hp.length_eq]
  | .table k w, x, tb, ⟨d, m, dt, sv, hc, hl, hv, hw, ys, hp, hh⟩ => by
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
  | .tuple ts, x, y, ⟨d, k, vals, hf, hv, hr⟩ => by
    simp only [capT, hf, Ty.maxItemsOk]
    have e := Layout.dtOf_eq hf
    subst e
    exact capFields_iff n _ 0 ts x vals hv 0 y (by simpa using hr)
  | .adt i a vs, x, y, ⟨d, k, hf, hr⟩ => by
    simp only [capT, hf, Ty.maxItemsOk]
    have e := Layout.dtOf_eq hf
    subst e
    exact capAlts_iff n _ 0 vs x y hr
  | .int, _, _, _ | .str, _, _, _ | .point _, _, _, _ | .span, _, _, _ | .bool, _, _, _ | .id, _, _, _
  | .dsl .., _, _, _ | .fn .., _, _, _ | .param _, _, _, _ => by simp [capT, Ty.maxItemsOk, holds_tt]
theorem capFields_iff (n : Option Nat) (d k : Nat) : (ts : List Ty) → (x : Term (.dt d)) → (vals : List Val) →
    x.denote M = .ctor d k vals → (j : Nat) → (y : (Ty.semsWith Dsl.base ts).1) → RelStructureFrees L ts y (vals.drop j) →
    (Holds M (capFields L n d k ts x j) ↔ Ty.maxItemsOks n ts y = true)
  | [], _, _, _, _, _, _ => by simp [capFields, Ty.maxItemsOks, holds_tt]
  | t :: ts, x, vals, hx, j, (y, ys), ⟨w, ws, hd, hw, hws⟩ => by
    have hj : vals[j]? = some w := by
      have := List.getElem?_drop (xs := vals) (i := j) (j := 0); rw [hd] at this; simpa using this.symm
    have hj1 : vals.drop (j + 1) = ws := by rw [← List.drop_drop, hd]; rfl
    have hsel : (Term.sel (s := L.sort t) d k j x).denote M = w := by simp [sel_ctorT j hx, hj]
    simp only [capFields, Ty.maxItemsOks, holds_andT, Bool.and_eq_true]
    rw [capT_iff n t _ y (hsel ▸ hw), capFields_iff n d k ts x vals hx (j + 1) ys (hj1 ▸ hws)]
theorem capAlts_iff (n : Option Nat) (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (x : Term (.dt d)) →
    (y : (Ty.semAltsWith Dsl.base vs).1) → RelStructureFreeAlts L d k vs y (x.denote M) →
    (Holds M (capAlts L n d k vs x) ↔ Ty.maxItemsOkAlts n vs y = true)
  | _, [], _, y, _ => nomatch y
  | k, ⟨_, fs⟩ :: vs, x, .inl y, ⟨vals, hv, hr⟩ => by
    have hc : (Term.is d k x).denote M = .bool true := by simp [Term.denote, hv]
    simp only [capAlts, Ty.maxItemsOkAlts, holds_iteT, hc]
    exact capVariant_iff n d k fs x vals hv 0 y (by simpa using hr)
  | k, ⟨_, fs⟩ :: vs, x, .inr y, hr => by
    obtain ⟨k', vals, hk, hv⟩ := relDAlts_ctor d (k + 1) vs y _ hr
    have hc : (Term.is d k x).denote M = .bool false := by simp [Term.denote, hv]; omega
    simp only [capAlts, Ty.maxItemsOkAlts, holds_iteT, hc]
    exact capAlts_iff n d (k + 1) vs x y hr
theorem capVariant_iff (n : Option Nat) (d k : Nat) : (ts : List (Field Ty)) → (x : Term (.dt d)) → (vals : List Val) →
    x.denote M = .ctor d k vals → (j : Nat) → (y : (Ty.semFieldsWith Dsl.base ts).1) → RelStructureFreeFields L ts y (vals.drop j) →
    (Holds M (capVariant L n d k ts x j) ↔ Ty.maxItemsOkFields n ts y = true)
  | [], _, _, _, _, _, _ => by simp [capVariant, Ty.maxItemsOkFields, holds_tt]
  | ⟨_, t⟩ :: ts, x, vals, hx, j, (y, ys), ⟨w, ws, hd, hw, hws⟩ => by
    have hj : vals[j]? = some w := by
      have := List.getElem?_drop (xs := vals) (i := j) (j := 0); rw [hd] at this; simpa using this.symm
    have hj1 : vals.drop (j + 1) = ws := by rw [← List.drop_drop, hd]; rfl
    have hsel : (Term.sel (s := L.sort t) d k j x).denote M = w := by simp [sel_ctorT j hx, hj]
    simp only [capVariant, Ty.maxItemsOkFields, holds_andT, Bool.and_eq_true]
    rw [capT_iff n t _ y (hsel ▸ hw), capVariant_iff n d k ts x vals hx (j + 1) ys (hj1 ▸ hws)]
end

theorem namedT_iff (n : Option Nat) (m : Nat) : (t : Ty) → (x : Term (L.sort t)) → (y : t.den0) → RelStructureFree L t y (x.denote M) →
    (Holds M (namedT L n m t x) ↔ Ty.named n m t y = true)
  | .list t, x, xs, ⟨d, k, dt, sv, hc, hl, hv, hw, hh⟩ => by
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hc).1
    subst e
    have hS := slotsOf_den _ dt [L.sort t] x sv hv hw
    rw [hl] at hS
    simp only [namedT, hc, Ty.named, Bool.and_eq_true]
    rw [holds_slotsCapT (P := fun y => Ty.maxItemsOk n t y = true) (fun ys y ⟨z, hz, hyz⟩ =>
      capT_iff n t ys.1 y (by rw [one_term hz]; exact hyz)) hS hh (some m) k hl]
    exact and_congr_right fun _ => all_perm (List.Perm.refl (show List t.den0 from xs))
  | .bag t, x, xs, ⟨d, k, dt, sv, hc, hl, hv, hw, ys, hp, hh⟩ => by
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hc).1
    subst e
    have hS := slotsOf_den _ dt [L.sort t] x sv hv hw
    rw [hl] at hS
    simp only [namedT, hc, Ty.named, Bool.and_eq_true]
    rw [holds_slotsCapT (P := fun y => Ty.maxItemsOk n t y = true) (fun ys y ⟨z, hz, hyz⟩ =>
      capT_iff n t ys.1 y (by rw [one_term hz]; exact hyz)) hS hh (some m) k hl, all_perm hp, hp.length_eq]
    rfl
  | .table k w, x, tb, ⟨d, m', dt, sv, hc, hl, hv, hw, ys, hp, hh⟩ => by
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

theorem fieldBoundT_iff (w : Written) (j : Nat) (t : Ty) (x : Term (L.sort t)) (y : t.den0) (h : RelStructureFree L t y (x.denote M)) :
    Holds M (fieldBoundT L w j t x) ↔ w.field j t y = true := by
  unfold fieldBoundT Written.field
  cases w.fields.lookup j with
  | some m => exact namedT_iff w.maxItems m t x y h
  | none => exact capT_iff w.maxItems t x y h

theorem fieldsRT_iff (w : Written) (d k : Nat) : (ts : List Ty) → (x : Term (.dt d)) → (vals : List Val) →
    x.denote M = .ctor d k vals → (j : Nat) → (y : (Ty.semsWith Dsl.base ts).1) → RelStructureFrees L ts y (vals.drop j) →
    (Holds M (fieldsRT L w d k ts x j) ↔ w.fieldsFrom j ts y = true)
  | [], _, _, _, _, _, _ => by simp [fieldsRT, Written.fieldsFrom, holds_tt]
  | t :: ts, x, vals, hx, j, (y, ys), ⟨v, vs, hd, hv, hvs⟩ => by
    have hj : vals[j]? = some v := by
      have := List.getElem?_drop (xs := vals) (i := j) (j := 0); rw [hd] at this; simpa using this.symm
    have hj1 : vals.drop (j + 1) = vs := by rw [← List.drop_drop, hd]; rfl
    have hsel : (Term.sel (s := L.sort t) d k j x).denote M = v := by simp [sel_ctorT j hx, hj]
    simp only [fieldsRT, Written.fieldsFrom, holds_andT, Bool.and_eq_true]
    rw [fieldBoundT_iff w j t _ y (hsel ▸ hv), fieldsRT_iff w d k ts x vals hx (j + 1) ys (hj1 ▸ hvs)]

theorem altsRT_iff (w : Written) (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (x : Term (.dt d)) →
    (y : (Ty.semAltsWith Dsl.base vs).1) → RelStructureFreeAlts L d k vs y (x.denote M) →
    (Holds M (altsRT L w d k vs x) ↔ w.alts vs y = true)
  | _, [], _, y, _ => nomatch y
  | k, ⟨_, fs⟩ :: vs, x, .inl y, ⟨vals, hv, hr⟩ => by
    have hc : (Term.is d k x).denote M = .bool true := by simp [Term.denote, hv]
    simp only [altsRT, Written.alts, holds_iteT, hc]
    exact fieldsRT_iff w d k _ x vals hv 0 _ (by simpa using (RelWithFields_iff _ _ _ _ _ _).1 hr)
  | k, ⟨_, fs⟩ :: vs, x, .inr y, hr => by
    obtain ⟨k', vals, hk, hv⟩ := relDAlts_ctor d (k + 1) vs y _ hr
    have hc : (Term.is d k x).denote M = .bool false := by simp [Term.denote, hv]; omega
    simp only [altsRT, Written.alts, holds_iteT, hc]
    exact altsRT_iff w d (k + 1) vs x y hr

theorem recordsT_iff (w : Written) : (t : Ty) → (x : Term (L.sort t)) → (y : t.den0) → RelStructureFree L t y (x.denote M) →
    (Holds M (recordsT L w t x) ↔ w.records t y = true)
  | .adt i a vs, x, y, ⟨d, k, hf, hr⟩ => by
    simp only [recordsT, hf, Written.records]
    have e := Layout.dtOf_eq hf
    subst e
    exact altsRT_iff w _ 0 vs x y hr
  | .tuple _, x, y, h | .list _, x, y, h | .bag _, x, y, h | .table .., x, y, h | .int, x, y, h | .str, x, y, h
  | .point _, x, y, h | .span, x, y, h | .bool, x, y, h | .id, x, y, h | .dsl .., x, y, h | .fn .., x, y, h
  | .param _, x, y, h => capT_iff w.maxItems _ x y h

theorem instancesOf_all {r e : Ty} (m : MachineV r e) (tbl : m.table.den0)
    (Q : m.key.den0 → m.state.den0 → Bool) :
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

theorem instancesT_iff (w : Written) {v : ServiceV} : (ms : List (MachineV v.records v.event)) →
    (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (sms : Step.Machines ms) →
    MachinesRel M L ms xs sms →
    (Holds M (instancesT L w ms xs) ↔ w.instances ms sms = true)
  | [], .nil, .nil, _ => by simp [instancesT, Written.instances, holds_tt]
  | m :: ms, .cons x xs, .cons insts sms, ⟨⟨tbl, hrel, hi⟩, hrest⟩ => by
    subst hi
    have hD : RelStructureFree L (.table m.key m.state) tbl (x.denote M) := relV_up _ m.table_isStructureFree tbl _ hrel
    obtain ⟨d, k, dt, sv, hc, hl, hv, hw, ys, hp, hh⟩ := hD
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

theorem boundsT_iff {v : ServiceV} {records : Term (L.sort v.records)} {tables : PerMachine (fun m => Term (L.sort m.table)) v.machines} {r : v.records.den0} {sms : Step.Machines v.machines}
    (hr : RelV L v.records (Ty.up _ v.records_isStructureFree r) (records.denote M)) (hm : MachinesRel M L v.machines tables sms) :
    Holds M (boundsT L records tables) ↔ (L.written.records v.records r && L.written.instances v.machines sms) = true := by
  rw [boundsT, holds_andT, Bool.and_eq_true, recordsT_iff _ _ _ _ (relV_up _ v.records_isStructureFree r _ hr),
    instancesT_iff _ _ _ _ hm]

theorem boundsT_state {v : ServiceV} {shs : List (PendingShape v.event)} {S : SymState L v shs} {s : State v} (hS : StateRel M L shs S s) :
    Holds M (boundsT L S.records S.machines) ↔ L.written.state s = true :=
  boundsT_iff hS.records hS.machines

theorem inputT_iff {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat} {hc : v.caller.isStructureFree = true}
    {inp : SymInput L v shs n} {x : Input v} (h : inp.decode M L hc = some x) :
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
