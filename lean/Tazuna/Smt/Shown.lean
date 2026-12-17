import Tazuna.Smt.Names
import Tazuna.Smt.Unsat

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

def guardIds {L : Layout} (g : Term .bool) (ps : List (Term .bool × Term (L.sort .id))) : List (Term .bool × Term (L.sort .id)) := ps.map fun p => (andT g p.1, p.2)

section
variable (L : Layout)

/-- The ids `f` finds in the fields from position `j` of constructor `k` of datatype `d`, read through the branches
and constructors `x` builds; `f` gets each field's membership. -/
def idsFieldsMem (d k : Nat) : (ts : List Ty) → Term (.dt d) → Nat →
    ((t : Ty) → t ∈ ts → Term (L.sort t) → List (Term .bool × Term (L.sort .id))) → List (Term .bool × Term (L.sort .id))
  | [], _, _, _ => []
  | t :: ts, x, j, f => f t List.mem_cons_self (Term.caseK d k j x).2 ++
      idsFieldsMem d k ts x (j + 1) fun u h => f u (List.mem_cons_of_mem _ h)

/-- The ids `f` finds in whichever variant from constructor `k` on the value `x` of datatype `d` holds, each under
its variant's tester. -/
def idsAltsMem (d : Nat) : Nat → (vs : List (Alt Ty)) → Term (.dt d) →
    ((a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Term (L.sort t) → List (Term .bool × Term (L.sort .id))) →
    List (Term .bool × Term (L.sort .id))
  | _, [], _, _ => []
  | k, a :: vs, x, f => guardIds (Term.testK d k x) (idsFieldsMem L d k a.tys x 0 (f a List.mem_cons_self)) ++
      idsAltsMem d (k + 1) vs x fun b h => f b (List.mem_cons_of_mem _ h)

def idsT (T : TypeTable) : (t : Ty) → Term (L.sort t) → List (Term .bool × Term (L.sort .id))
  | .id, x => [(tt, x)]
  | .adt i a, x => match L.find? (.adt i a) with
    | some _ => idsAltsMem L (L.dtOf (.adt i a)) 0 (TypeDecl.altsAt T i a) x fun _ _ t _ y => idsT T t y
    | none => []
  | .tuple ts, x => match L.find? (.tuple ts) with
    | some _ => idsFieldsMem L (L.dtOf (.tuple ts)) 0 ts x 0 fun t _ y => idsT T t y
    | none => []
  | .bag t, x => match L.coll? (.bag t) [t] with
    | some (_, m, dt) => (slotsOf (L.dtOf (.bag t)) dt m [L.sort t] x).flatMap fun sl => guardIds sl.1 (idsT T t sl.2.1)
    | none => []
  | .list t, x => match L.coll? (.list t) [t] with
    | some (_, m, dt) => (slotsOf (L.dtOf (.list t)) dt m [L.sort t] x).flatMap fun sl => guardIds sl.1 (idsT T t sl.2.1)
    | none => []
  | .table k w, x => match L.coll? (.table k w) [k, w] with
    | some (_, m, dt) =>
      (slotsOf (L.dtOf (.table k w)) dt m [L.sort k, L.sort w] x).flatMap fun sl =>
        guardIds sl.1 (idsT T k sl.2.1 ++ idsT T w sl.2.2.1)
    | none => []
  | _, _ => []
termination_by t => t.size T

def knownT (T : TypeTable) (shown : List (Term .bool × Term (L.sort .id))) (t : Ty) (x : Term (L.sort t)) : Term .bool :=
  match L.find? .id with
  | some (_, _) => allT ((idsT L T t x).map fun p =>
      .or (.not p.1) (.or (.not (.is (L.dtOf .id) 0 p.2)) (anyT (shown.map fun q => andT q.1 (.eq q.2 p.2)))))
  | none => tt

end

/-- The ids `f` finds in a tuple's items; `f` gets each item's membership. -/
def idsVsMem : (ts : List Ty) → Ty.dens T ts → ((t : Ty) → t ∈ ts → t.den T → List IdV) → List IdV
  | [], _, _ => []
  | t :: ts, (x, xs), f => f t List.mem_cons_self x ++ idsVsMem ts xs fun u h => f u (List.mem_cons_of_mem _ h)

/-- The ids `f` finds in the fields of a variants' value. -/
def idsAltsVMem : (vs : List (Alt Ty)) → Ty.alts T vs →
    ((a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → t.den T → List IdV) → List IdV
  | [], x, _ => nomatch x
  | a :: _, .inl x, f => idsVsMem a.tys x (f a List.mem_cons_self)
  | _ :: vs, .inr y, f => idsAltsVMem vs y fun b h => f b (List.mem_cons_of_mem _ h)

def idsV : (t : Ty) → t.den T → List IdV
  | .id, x => [x]
  | .list t, xs => xs.flatMap fun y => idsV t y
  | .bag t, xs => xs.flatMap fun y => idsV t y
  | .table k w, x => x.1.flatMap fun e => idsV k e.1 ++ idsV w e.2
  | .tuple ts, x => idsVsMem ts x fun t _ y => idsV t y
  | .adt i a, x => idsAltsVMem (TypeDecl.altsAt T i a) (Adt.toAlts x) fun _ _ t _ y => idsV t y
  | .int, _ | .str, _ | .point _, _ | .fn .., _ | .param _, _ | .dsl .., _ | .span, _ | .bool, _ => []
termination_by t => t.size T

def IdsExact (M : SolverModel) (L : Layout) (ps : List (Term .bool × Term (L.sort .id))) (l : List IdV) : Prop :=
  (∀ p ∈ ps, Holds M p.1 → ∃ i ∈ l, RelV (T := T) L .id i (p.2.denote M)) ∧
    ∀ i ∈ l, ∃ p ∈ ps, Holds M p.1 ∧ RelV (T := T) L .id i (p.2.denote M)

section
variable {M : SolverModel} {L : Layout}

theorem IdsExact.nil : IdsExact (T := T) M L [] [] := ⟨nofun, nofun⟩

theorem IdsExact.append {ps qs : List (Term .bool × Term (L.sort .id))} {l m : List IdV} (h : IdsExact (T := T) M L ps l) (h' : IdsExact (T := T) M L qs m) :
    IdsExact (T := T) M L (ps ++ qs) (l ++ m) := by
  refine ⟨fun p hp hc => ?_, fun i hi => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨i, hi, e⟩ := h.1 p hp hc; exact ⟨i, List.mem_append_left _ hi, e⟩
    · obtain ⟨i, hi, e⟩ := h'.1 p hp hc; exact ⟨i, List.mem_append_right _ hi, e⟩
  · rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨p, hp, e⟩ := h.2 i hi; exact ⟨p, List.mem_append_left _ hp, e⟩
    · obtain ⟨p, hp, e⟩ := h'.2 i hi; exact ⟨p, List.mem_append_right _ hp, e⟩

theorem IdsExact.congr {ps : List (Term .bool × Term (L.sort .id))} {l m : List IdV} (h : IdsExact (T := T) M L ps l) (e : ∀ i, i ∈ l ↔ i ∈ m) :
    IdsExact (T := T) M L ps m :=
  ⟨fun p hp hc => let ⟨i, hi, h1⟩ := h.1 p hp hc; ⟨i, (e i).1 hi, h1⟩, fun i hi => h.2 i ((e i).2 hi)⟩

theorem IdsExact.guard {g : Term .bool} {ps : List (Term .bool × Term (L.sort .id))} {l : List IdV} (hg : Holds M g) (h : IdsExact (T := T) M L ps l) :
    IdsExact (T := T) M L (guardIds g ps) l := by
  refine ⟨fun p hp hc => ?_, fun i hi => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact h.1 q hq ((holds_andT _ _).1 hc).2
  · obtain ⟨q, hq, hc, e⟩ := h.2 i hi
    exact ⟨_, List.mem_map_of_mem hq, (holds_andT _ _).2 ⟨hg, hc⟩, e⟩

theorem IdsExact.guard_neg {g : Term .bool} (hg : ¬ Holds M g) (ps : List (Term .bool × Term (L.sort .id))) :
    IdsExact (T := T) M L (guardIds g ps) [] := by
  refine ⟨fun p hp hc => ?_, nofun⟩
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
  exact absurd ((holds_andT _ _).1 hc).1 hg

theorem relV_id_inj {i j : IdV} {w : Val} (h : RelV (T := T) L .id i w) (h' : RelV (T := T) L .id j w) : i = j := by
  obtain ⟨d, n, hf, e⟩ := (RelWith_id L).1 h
  obtain ⟨d', n', hf', e'⟩ := (RelWith_id L).1 h'
  obtain ⟨rfl, -⟩ : d = d' ∧ n = n' := by simpa using hf.symm.trans hf'
  exact idVal_inj (e.symm.trans e')

theorem IdsExact.held {ps : List (Term .bool × Term (L.sort .id))} {l : List IdV} (h : IdsExact (T := T) M L ps l) (i : IdV) :
    (∃ p ∈ ps, Holds M p.1 ∧ RelV (T := T) L .id i (p.2.denote M)) ↔ i ∈ l :=
  ⟨fun ⟨p, hp, hc, e⟩ => let ⟨_, hj, e'⟩ := h.1 p hp hc; relV_id_inj e e' ▸ hj, h.2 i⟩

theorem slots_ids {α : Type} {ss : List SmtSort} {g : SlotItems ss → List (Term .bool × Term (L.sort .id))} {E : α → List Val → Prop}
    {f : α → List IdV} (hg : ∀ (xs : SlotItems ss) y, E y (SlotItems.denotes M xs) → IdsExact (T := T) M L (g xs) (f y)) :
    (S : List (Slot ss)) → (sv : List (Bool × List Val)) → SlotsDen M S sv → (ys : List α) → Holds2 E ys sv →
    IdsExact (T := T) M L (S.flatMap fun sl => guardIds sl.1 (g sl.2)) (ys.flatMap f)
  | [], [], _, ys, hy => by
    cases ys with
    | nil => exact .nil
    | cons => exact hy.elim
  | (fl, xs) :: S, (b, vs) :: sv, ⟨hf, hxs, hS⟩, ys, hy => by
    simp only [List.flatMap_cons]
    cases b with
    | false =>
      have h := (IdsExact.guard_neg (M := M) (L := L) (g := fl) (by simp [Holds, hf, Val.toBool]) (g xs)).append
        (slots_ids hg S sv hS ys (by simpa [Holds2, occupied] using hy))
      simpa using h
    | true =>
      match ys, hy with
      | y :: ys, ⟨hy1, hy2⟩ =>
        simp only [List.flatMap_cons]
        exact (IdsExact.guard (by simp [Holds, hf, Val.toBool]) (hg xs y (hxs ▸ hy1))).append
          (slots_ids hg S sv hS ys hy2)
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

theorem idsAlts_none {d' j : Nat} {x : Term (.dt d')} {vals : List Val} (hx : x.denote M = .ctor d' j vals) :
    (k : Nat) → j < k → (vs : List (Alt Ty)) →
    (f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Term (L.sort t) → List (Term .bool × Term (L.sort .id))) →
    IdsExact (T := T) M L (idsAltsMem L d' k vs x f) []
  | _, _, [], _ => .nil
  | k, hk, a :: vs, f => by
    have h := (IdsExact.guard_neg (M := M) (L := L) (g := Term.testK d' k x)
      (by simp [Holds, Term.denote, hx, Val.toBool, show j ≠ k by omega]) (idsFieldsMem L d' k a.tys x 0 (f a List.mem_cons_self))).append
      (idsAlts_none hx (k + 1) (by omega) vs fun b h => f b (List.mem_cons_of_mem _ h))
    simpa [idsAltsMem] using h

theorem mem_flatMap_perm {α β : Type} {f : α → List β} {l l' : List α} (hp : l.Perm l') (b : β) :
    b ∈ l.flatMap f ↔ b ∈ l'.flatMap f := by
  simp only [List.mem_flatMap, hp.mem_iff]

theorem mem_flatMap_map {α β γ : Type} {g : α → List γ} {h : β → List γ} {c : γ} (f : α → β)
    (e : ∀ a, c ∈ g a ↔ c ∈ h (f a)) (l : List α) : c ∈ l.flatMap g ↔ c ∈ (l.map f).flatMap h := by
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨a, ha, hc⟩ => ⟨f a, ⟨a, ha, rfl⟩, (e a).1 hc⟩, fun ⟨_, ⟨a, ha, rfl⟩, hc⟩ => ⟨a, ha, (e a).2 hc⟩⟩

theorem idsFields_exact (d' k : Nat) : (ts : List Ty) → (x : Term (.dt d')) →
    (vs : List Val) → x.denote M = .ctor d' k vs →
    (f : (t : Ty) → t ∈ ts → Term (L.sort t) → List (Term .bool × Term (L.sort .id))) →
    (g : (t : Ty) → t ∈ ts → t.den T → List IdV) →
    (∀ t (h : t ∈ ts) (y : Term (L.sort t)) (v : t.den T), RelV L t v (y.denote M) → IdsExact (T := T) M L (f t h y) (g t h v)) →
    (j : Nat) → (v : Ty.dens T ts) → RelVs L ts v (vs.drop j) →
    IdsExact (T := T) M L (idsFieldsMem L d' k ts x j f) (idsVsMem ts v g)
  | [], _, _, _, _, _, _, _, _, _ => by simpa [idsFieldsMem, idsVsMem] using IdsExact.nil
  | t :: ts, x, vs, hx, f, g, hfg, j, (v, vr), ⟨w, ws, hdr, hw, hws⟩ => by
    have hj : vs[j]? = some w := by
      have := List.getElem?_drop (xs := vs) (i := j) (j := 0); rw [hdr] at this; simpa using this.symm
    have hj1 : vs.drop (j + 1) = ws := by rw [← List.drop_drop, hdr]; rfl
    have hsel : (Term.caseK (s := L.sort t) d' k j x).2.denote M = w := by
      rw [Term.caseK_snd (by simp [Term.denote, hx])]; simp [sel_ctorT j hx, hj]
    simp only [idsFieldsMem, idsVsMem]
    exact (hfg t _ _ v (hsel ▸ hw)).append
      (idsFields_exact d' k ts x vs hx _ _ (fun u h => hfg u (List.mem_cons_of_mem _ h)) (j + 1) vr (hj1 ▸ hws))

theorem idsAlts_exact (d' : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (x : Term (.dt d')) →
    (f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Term (L.sort t) → List (Term .bool × Term (L.sort .id))) →
    (g : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → t.den T → List IdV) →
    (∀ a (ha : a ∈ vs) t (h : t ∈ a.tys) (y : Term (L.sort t)) (v : t.den T), RelV L t v (y.denote M) →
      IdsExact (T := T) M L (f a ha t h y) (g a ha t h v)) →
    (v : Ty.alts T vs) → RelAlts L d' k vs v (x.denote M) → IdsExact (T := T) M L (idsAltsMem L d' k vs x f) (idsAltsVMem vs v g)
  | k, a :: vs, x, f, g, hfg, .inl v, ⟨vals, hx, hvs⟩ => by
    have h := (IdsExact.guard (g := Term.testK d' k x) (by simp [Holds, Term.denote, hx, Val.toBool])
      (idsFields_exact d' k a.tys x vals hx _ _ (hfg a List.mem_cons_self) 0 v (by simpa using hvs))).append
      (idsAlts_none (L := L) hx (k + 1) (by omega) vs fun b h => f b (List.mem_cons_of_mem _ h))
    simpa [idsAltsMem, idsAltsVMem] using h
  | k, a :: vs, x, f, g, hfg, .inr v, hv => by
    obtain ⟨j, _, hx, hj⟩ := relAlts_index d' (k + 1) vs v _ hv
    have h := (IdsExact.guard_neg (M := M) (L := L) (g := Term.testK d' k x)
      (by simp [Holds, Term.denote, hx, Val.toBool, show j ≠ k by omega])
      (idsFieldsMem L d' k a.tys x 0 (f a List.mem_cons_self))).append
      (idsAlts_exact d' (k + 1) vs x _ _ (fun b hb => hfg b (List.mem_cons_of_mem _ hb)) v hv)
    simpa [idsAltsMem, idsAltsVMem] using h

theorem ids_exact : (t : Ty) → (x : Term (L.sort t)) → {v : t.den T} → RelV L t v (x.denote M) →
    IdsExact (T := T) M L (idsT L T t x) (idsV t v)
  | .id, x, v, hx => by
    rw [idsT, idsV]
    refine ⟨fun p hp _ => ?_, fun i hi => ?_⟩
    · simp only [List.mem_singleton] at hp; subst hp
      exact ⟨v, List.Mem.head _, hx⟩
    · rcases hi with _ | ⟨_, ⟨⟩⟩
      exact ⟨_, List.Mem.head _, holds_tt, hx⟩
  | .int, _, _, _ | .str, _, _, _ | .point _, _, _, _ | .span, _, _, _ | .bool, _, _, _ => by
    simpa [idsT, idsV] using IdsExact.nil
  | .dsl k _, _, _, _ => by simpa [idsT, idsV] using IdsExact.nil
  | .adt i a, x, v, hx => by
    obtain ⟨d', _, hf, hx⟩ := (RelWith_adt L).1 hx
    rw [idsT, idsV]; simp only [hf]
    have e := Layout.dtOf_eq hf
    subst e
    exact idsAlts_exact _ 0 _ x _ _ (fun _ _ t _ y w h => ids_exact t y h) (Adt.toAlts v) hx
  | .tuple ts, x, v, hx => by
    obtain ⟨d', _, vals, hf, hx, hvs⟩ := (RelWith_tuple L).1 hx
    rw [idsT, idsV]; simp only [hf]
    have e := Layout.dtOf_eq hf
    subst e
    exact idsFields_exact _ 0 ts x vals hx _ _ (fun t _ y w h => ids_exact t y h) 0 v (by simpa using hvs)
  | .bag t, x, v, hx => by
    obtain ⟨d', m, dt, sv, hco, hm, hx, hw, ys, hp, hh⟩ := (RelWith_bag L).1 hx
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hco).1
    subst e
    rw [idsT, idsV]; simp only [hco]
    subst hm
    refine (slots_ids (g := fun xs : SlotItems [L.sort t] => idsT L T t xs.1) (f := fun y => idsV t y) (fun xs y ⟨z, hz, hyz⟩ => by
        obtain ⟨x0, rfl, hx0⟩ := singleton_terms hz
        exact ids_exact t x0 (hx0 ▸ hyz)) _ sv (slotsOf_den _ dt [L.sort t] x sv hx hw) ys hh).congr fun i => mem_flatMap_perm hp i
  | .list t, x, v, hx => by
    obtain ⟨d', m, dt, sv, hco, hm, hx, hw, hh⟩ := (RelWith_list L).1 hx
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hco).1
    subst e
    rw [idsT, idsV]; simp only [hco]
    subst hm
    exact slots_ids (g := fun xs : SlotItems [L.sort t] => idsT L T t xs.1) (f := fun y => idsV t y) (fun xs y ⟨z, hz, hyz⟩ => by
        obtain ⟨x0, rfl, hx0⟩ := singleton_terms hz
        exact ids_exact t x0 (hx0 ▸ hyz)) _ sv (slotsOf_den _ dt [L.sort t] x sv hx hw) v hh
  | .table k w, x, v, hx => by
    obtain ⟨d', m, dt, sv, hco, hm, hx, hw, ys, hp, hh⟩ := (RelWith_table L).1 hx
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hco).1
    subst e
    rw [idsT, idsV]; simp only [hco]
    subst hm
    refine (slots_ids (g := fun xs : SlotItems [L.sort k, L.sort w] => idsT L T k xs.1 ++ idsT L T w xs.2.1)
      (f := fun e => idsV k e.1 ++ idsV w e.2) (fun xs e ⟨zk, zv, hz, hk, hv⟩ => by
        obtain ⟨x0, x1, rfl, hx0, hx1⟩ := pair_terms hz
        exact (ids_exact k x0 (hx0 ▸ hk)).append (ids_exact w x1 (hx1 ▸ hv))) _ sv
      (slotsOf_den _ dt [L.sort k, L.sort w] x sv hx hw) ys hh).congr fun i => mem_flatMap_perm hp i
  | .fn .., _, _, hx => ((RelWith_fn L).1 hx).elim
  | .param _, _, _, hx => ((RelWith_param L).1 hx).elim
termination_by t => t.size T

end

section

theorem idsOfVs_up : (ts : List Ty) → (h : (Ty.tuple ts).isStructureFree T = true) → (x : (Ty.tuple ts).den0 T) →
    (f : (t : Ty) → t ∈ ts → t.den0 T → List IdV) → (g : (t : Ty) → t ∈ ts → t.den T → List IdV) →
    (∀ t (m : t ∈ ts) (ht : t.isStructureFree T = true) y i, i ∈ f t m y ↔ i ∈ g t m (Ty.up t ht y)) →
    ∀ i, (i ∈ (Dens.mapMem ts x f).flatten ↔ i ∈ idsVsMem ts (Ty.up (.tuple ts) h x) g)
  | [], _, (), _, _, _, _ => by simp [Dens.mapMem_nil, idsVsMem]
  | t :: ts, h, x, f, g, hfg, i => by
    have ht : t.isStructureFree T = true := (Bool.and_eq_true _ _ ▸ h).1
    have hts : (Ty.tuple ts).isStructureFree T = true := (Bool.and_eq_true _ _ ▸ h).2
    rw [Ty.up_tuple t ts h ht hts x]
    obtain ⟨a, b⟩ := x
    simp only [Dens.mapMem_cons, List.flatten_cons, idsVsMem, List.mem_append]
    exact or_congr (hfg t List.mem_cons_self ht a i)
      (idsOfVs_up ts hts b _ _ (fun u m => hfg u (List.mem_cons_of_mem _ m)) i)

theorem idsOfAlts_up : (vs : List (Alt Ty)) → (h : Ty.isStructureFreess T vs = true) → (y : (Ty.semAltsWith Dsl.base T vs).1) →
    (hfg : ∀ a ∈ vs, ∀ t ∈ a.tys, ∀ (ht : t.isStructureFree T = true) (z : t.den0 T) i,
      i ∈ Ir.idsOf t z ↔ i ∈ idsV (T := T) t (Ty.up t ht z)) →
    ∀ i, (i ∈ (Dens.mapMem _ (Alts.view y).2 fun t _ z => Ir.idsOf t z).flatten ↔
      i ∈ idsAltsVMem vs (Ty.upAlts vs h y) fun _ _ t _ z => idsV t z)
  | [], _, y, _, _ => nomatch y
  | a :: vs, h, .inl x, hfg, i => by
    have ha : (Ty.tuple a.tys).isStructureFree T = true := by simp_all
    rw [Ty.upAlts_inl a vs h ha x]
    exact idsOfVs_up a.tys ha x _ _ (fun t m ht z i => hfg a List.mem_cons_self t m ht z i) i
  | a :: vs, h, .inr y, hfg, i => by
    have hvs : Ty.isStructureFreess T vs = true := by simp_all
    rw [Ty.upAlts_inr a vs h hvs y]
    exact idsOfAlts_up vs hvs y (fun b hb => hfg b (List.mem_cons_of_mem _ hb)) i

theorem idsOf_up : (t : Ty) → (h : t.isStructureFree T = true) → (x : t.den0 T) → ∀ i, (i ∈ Ir.idsOf t x ↔ i ∈ idsV (T := T) t (Ty.up t h x))
  | .int, _, _, _ | .str, _, _, _ | .point _, _, _, _ | .param _, _, _, _ | .span, _, _, _ | .bool, _, _, _ => by
    rw [Ir.idsOf, idsV]
  | .id, _, _, _ => by rw [Ir.idsOf, idsV]; rfl
  | .list t, h, xs, i => by
    have ht : t.isStructureFree T = true := h
    rw [Ir.idsOf, idsV, Ty.up_list t h ht]
    exact mem_flatMap_map (Ty.up t ht) (fun y => idsOf_up t ht y i) xs
  | .bag t, h, xs, i => by
    have ht : t.isStructureFree T = true := h
    rw [Ir.idsOf, idsV, Ty.up_bag t h ht]
    exact (mem_flatMap_perm (List.mergeSort_perm _ _) i).trans
      (mem_flatMap_map (Ty.up t ht) (fun y => idsOf_up t ht y i) xs)
  | .table k w, h, x, i => by
    have hk : k.isStructureFree T = true := (Bool.and_eq_true _ _ ▸ h).1
    have hw : w.isStructureFree T = true := (Bool.and_eq_true _ _ ▸ h).2
    rw [Ir.idsOf, idsV, Ty.up_table k w h hk hw]
    exact (mem_flatMap_perm (List.mergeSort_perm _ _) i).trans (mem_flatMap_map _ (fun e => by
      simp only [List.mem_append]; exact or_congr (idsOf_up k hk e.1 i) (idsOf_up w hw e.2 i)) x.1)
  | .tuple ts, h, x, i => by
    rw [Ir.idsOf, idsV]
    exact idsOfVs_up ts h x _ _ (fun t _ ht y i => idsOf_up t ht y i) i
  | .adt k a, h, x, i => by
    rw [Ir.idsOf, idsV, Ty.up_adt k a h x, Adt.toAlts_ofAlts]
    exact idsOfAlts_up _ _ _ (fun _ _ t _ ht z i => idsOf_up t ht z i) i
  | .fn .., _, _, _ | .dsl .., _, _, _ => by rw [Ir.idsOf, idsV]
termination_by t => t.size T

theorem idsOf_down {t : Ty} (h : t.isStructureFree T = true) (x : t.den T) (i : IdV) :
    i ∈ Ir.idsOf t (Ty.down t h x) ↔ i ∈ idsV t x := by
  rw [idsOf_up t h, Ty.up_down]

end

section
variable {M : SolverModel} {L : Layout}

theorem knownT_iff {shown : List (Term .bool × Term (L.sort .id))} {seen : List IdV} (hs : IdsExact (T := T) M L shown seen) {t : Ty}
    {x : Term (L.sort t)} {v : t.den T} (hv : RelV L t v (x.denote M)) : Holds M (knownT L T shown t x) ↔ ∀ i ∈ idsV t v, i.Known seen := by
  have hx := ids_exact t x hv
  unfold knownT
  split
  · rename_i d nd hd
    have hid : ∀ i w, RelV (T := T) L .id i w → w = idVal d i := fun i w h => by
      obtain ⟨d', n', hf, e⟩ := (RelWith_id L).1 h
      obtain ⟨rfl, -⟩ : d = d' ∧ nd = n' := by simpa using hd.symm.trans hf
      exact e
    have his : ∀ i : IdV, ∀ y : Term (L.sort .id), RelV (T := T) L .id i (y.denote M) → (Holds M (.is (L.dtOf .id) 0 y) ↔ ∃ c n, i = .fresh c n) :=
      fun i y hy => by cases i <;> simp [Holds, Term.denote, hid _ _ hy, idVal, Val.toBool, Layout.dtOf_eq hd]
    have hany : ∀ y : Term (L.sort .id), Holds M (anyT (shown.map fun q => andT q.1 (.eq q.2 y))) ↔
        ∃ q ∈ shown, Holds M q.1 ∧ q.2.denote M = y.denote M := fun y => by
      rw [holds_anyT]
      constructor
      · rintro ⟨_, hm, hh⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
        obtain ⟨h1, h2⟩ := (holds_andT _ _).1 hh
        exact ⟨q, hq, h1, Val.eq_of_beq _ _ (by simp only [Holds, Term.denote, Val.toBool] at h2; exact h2)⟩
      · rintro ⟨q, hq, h1, h2⟩
        refine ⟨_, List.mem_map_of_mem hq, (holds_andT _ _).2 ⟨h1, ?_⟩⟩
        show Val.beq _ _ = true; rw [h2]; exact Val.beq_refl _
    simp only [holds_allT, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, holds_or, holds_not]
    constructor
    · intro h i hi
      obtain ⟨p, hp, hc, e⟩ := hx.2 i hi
      rcases h p hp with h | h | h
      · exact absurd hc h
      · cases i with
        | named _ => trivial
        | fresh c n => exact absurd ((his _ _ e).2 ⟨c, n, rfl⟩) h
      · cases i with
        | named _ => trivial
        | fresh c n =>
          obtain ⟨q, hq, hq1, hq2⟩ := (hany _).1 h
          exact (hs.held _).1 ⟨q, hq, hq1, hq2 ▸ e⟩
    · intro h p hp
      by_cases hc : Holds M p.1
      · obtain ⟨i, hi, e⟩ := hx.1 p hp hc
        cases i with
        | named s => exact .inr (.inl fun h' => by obtain ⟨_, _, h''⟩ := (his _ _ e).1 h'; cases h'')
        | fresh c n =>
          obtain ⟨q, hq, hq1, hq2⟩ := hs.2 _ (h _ hi)
          exact .inr (.inr ((hany _).2 ⟨q, hq, hq1, (hid _ _ hq2).trans (hid _ _ e).symm⟩))
      · exact .inl hc
  · rename_i hd
    refine iff_of_true holds_tt fun i hi => ?_
    obtain ⟨p, -, -, hr⟩ := hx.2 i hi
    obtain ⟨d', n', hf, -⟩ := (RelWith_id L).1 hr
    exact absurd (hd.symm.trans hf) (by simp)

end

end Tazuna.Smt
