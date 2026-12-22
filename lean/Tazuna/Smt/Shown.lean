import Tazuna.Smt.Names
import Tazuna.Smt.Unsat

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

namespace Read

variable {t : TermTable}

/-- Field `j` of the value, which its reader needs only where it is built by constructor `k`. -/
@[inline] def field {s : SmtSort} {d : Nat} (x : Read t (.dt d)) (k j : Nat) : Read t s :=
  ⟨fun h => (x.build h).bind fun _ y => (G.caseK d k j y).bind fun _ r => .pure r.2⟩

@[inline] def test {d : Nat} (x : Read t (.dt d)) (k : Nat) : Read t .bool :=
  ⟨fun h => (x.build h).bind fun _ y => G.testK d k y⟩

theorem When.field {s : SmtSort} {d : Nat} {x : Read t (.dt d)} {E : SolverModel → Prop} {w : SolverModel → Val}
    (hx : x.When E w) (k j : Nat) :
    (x.field k j : Read t s).When (fun M => E M ∧ (w M).is d k = true) fun M => M.sel d k j (w M) := fun h => by
  dsimp only [Read.field]
  refine Grown.Keeps.bind (hx h) fun _ y hy => ?_
  refine Grown.Keeps.bind (G.caseK_keeps _) fun h2 r hr X hX M hE => ?_
  have hc := hr X hX M
  have hyv : X.den M y.tm.id = w M := hy X (h2.trans hX) M hE.1
  exact (hc.2 (by rw [hc.1, hyv, hE.2])).trans (by rw [hyv])

theorem When.test {d : Nat} {x : Read t (.dt d)} {E : SolverModel → Prop} {w : SolverModel → Val} (hx : x.When E w)
    (k : Nat) {u : TermTable} (h : t.Le u) :
    ((x.test k).build h).Keeps fun X c => ∀ M, E M → (X.Holds M c.tm ↔ (w M).is d k = true) := by
  dsimp only [Read.test]
  refine Grown.Keeps.bind (hx h) fun _ y hy => ?_
  refine (G.testK_keeps _).mono fun X hX hc M hE => ?_
  simp only [TermTable.Holds, TmIn.tm]
  rw [hc M, hy X ((Grown.le _).trans hX) M hE]
  rfl

end Read

section
variable {L : Layout}

/-- The flags and ids of `ps` are built in `X`. -/
def PairsValid (X : TermTable) (ps : List (Tm .bool × Tm (L.sort .id))) : Prop :=
  ∀ p ∈ ps, p.1.Valid X ∧ p.2.Valid X

theorem PairsValid.append {X : TermTable} {ps qs : List (Tm .bool × Tm (L.sort .id))} (h : PairsValid X ps)
    (h' : PairsValid X qs) : PairsValid X (ps ++ qs) := fun p hp => (List.mem_append.1 hp).elim (h p) (h' p)

theorem PairsValid.flatten {X : TermTable} {yss : List (List (Tm .bool × Tm (L.sort .id)))}
    (h : ∀ ys ∈ yss, PairsValid X ys) : PairsValid X yss.flatten := fun p hp => by
  obtain ⟨ys, hys, hp⟩ := List.mem_flatten.1 hp
  exact h ys hys p hp

theorem PairsValid.le {X Y : TermTable} {ps : List (Tm .bool × Tm (L.sort .id))} (h : PairsValid X ps)
    (hle : X.Le Y) : PairsValid Y ps := fun p hp => ⟨(h p hp).1.le hle, (h p hp).2.le hle⟩

variable (L) in
/-- Flags and ids in `t`: the plain pairs with one proof. -/
structure PairsIn (t : TermTable) where
  val : List (Tm .bool × Tm (L.sort .id))
  valid : PairsValid t val

namespace PairsIn
variable {t t' : TermTable}

@[inline] def nil : PairsIn L t := ⟨[], nofun⟩

@[inline] def lift (ps : PairsIn L t) (h : t.Le t') : PairsIn L t' := ⟨ps.val, ps.valid.le h⟩

@[inline] def append (ps qs : PairsIn L t) : PairsIn L t := ⟨ps.val ++ qs.val, ps.valid.append qs.valid⟩

end PairsIn

/-- Each pair of `ps` under the guard `g`, built only when there is one. -/
def guardIds {t : TermTable} (g : Read t .bool) (ps : PairsIn L t) : Grown t (PairsIn L) :=
  match ps.val, ps.valid with
  | [], _ => .pure .nil
  | p :: qs, hv => (g.build (.refl t)).bind fun h1 c =>
    (G.mapT (V := fun u (q : Tm .bool × Tm (L.sort .id)) => q.1.Valid u ∧ q.2.Valid u)
      (F := fun u => {q : Tm .bool × Tm (L.sort .id) // q.1.Valid u ∧ q.2.Valid u}) (fun q => q)
      (fun h hle => ⟨h.1.le hle, h.2.le hle⟩) (p :: qs) fun hle q hq =>
        (G.andT (c.lift hle) ⟨q.1.id, (hv q hq).1.le (h1.trans hle)⟩).bind fun h2 a =>
        .pure ⟨(a.tm, q.2), a.valid, (hv q hq).2.le (by le_chain)⟩).bind fun _ rs =>
    .pure ⟨rs.ids, rs.valid⟩

/-- The ids `f` finds in each slot of `S`, each under the slot's flag. -/
def slotsIds {ss : List SmtSort} {t : TermTable} (S : SlotsIn t ss)
    (f : {u : TermTable} → ItemsIn u ss → Grown u (PairsIn L)) : Grown t (PairsIn L) :=
  (G.mapT (V := PairsValid) (F := PairsIn L) (fun ps => ⟨ps.val, ps.valid⟩) PairsValid.le S.val fun hle sl hsl =>
    (f ⟨sl.2, (S.valid sl hsl).2.le hle⟩).bind fun h1 ps =>
    guardIds (.of ⟨sl.1.id, (S.valid sl hsl).1.le (hle.trans h1)⟩) ps).bind fun _ r =>
  .pure ⟨r.ids.flatten, PairsValid.flatten r.valid⟩

end

section
variable (L : Layout)

/-- The ids `f` finds in the fields from position `j` of constructor `k` of datatype `d`, read through the branches
and constructors `x` builds; `f` gets each field's membership, and reads the field only where it needs it. -/
def idsFieldsMem (d k : Nat) : (ts : List Ty) → {t : TermTable} → Read t (.dt d) → Nat →
    ((s : Ty) → s ∈ ts → {u : TermTable} → Read u (L.sort s) → Grown u (PairsIn L)) → Grown t (PairsIn L)
  | [], _, _, _, _ => .pure .nil
  | s :: ts, _, x, j, f =>
    (f s List.mem_cons_self (x.field k j)).bind fun h1 ps =>
    (idsFieldsMem d k ts (x.lift h1) (j + 1) fun u h => f u (List.mem_cons_of_mem _ h)).bind fun h2 qs =>
    .pure ((ps.lift h2).append qs)

/-- The ids `f` finds in whichever variant from constructor `k` on the value `x` of datatype `d` holds, each under
its variant's tester. -/
def idsAltsMem (d : Nat) : Nat → (vs : List (Alt Ty)) → {t : TermTable} → Read t (.dt d) →
    ((a : Alt Ty) → a ∈ vs → (s : Ty) → s ∈ a.tys → {u : TermTable} → Read u (L.sort s) → Grown u (PairsIn L)) →
    Grown t (PairsIn L)
  | _, [], _, _, _ => .pure .nil
  | k, a :: vs, _, x, f =>
    (idsFieldsMem L d k a.tys x 0 (f a List.mem_cons_self)).bind fun h1 ps =>
    (guardIds ((x.lift h1).test k) ps).bind fun h2 qs =>
    (idsAltsMem d (k + 1) vs (x.lift (h1.trans h2)) fun b h => f b (List.mem_cons_of_mem _ h)).bind fun h3 rs =>
    .pure ((qs.lift h3).append rs)

def idsT (T : TypeTable) : (s : Ty) → {t : TermTable} → Read t (L.sort s) → Grown t (PairsIn L)
  | .id, _, x =>
    (G.lit true).bind fun h1 c =>
    (x.build h1).bind fun h2 y =>
    .pure ⟨[(c.tm, y.tm)], List.forall_mem_singleton.2 ⟨c.valid.le h2, y.valid⟩⟩
  | .adt i a, _, x => match L.find? (.adt i a) with
    | some _ => idsAltsMem L (L.dtOf (.adt i a)) 0 (TypeDecl.altsAt T i a) x fun _ _ s _ _ y => idsT T s y
    | none => .pure .nil
  | .tuple ts, _, x => match L.find? (.tuple ts) with
    | some _ => idsFieldsMem L (L.dtOf (.tuple ts)) 0 ts x 0 fun s _ _ y => idsT T s y
    | none => .pure .nil
  | .bag s, t, x => match L.coll? (.bag s) [s] with
    | some (_, m, dt) =>
      (x.build (.refl t)).bind fun _ y =>
      (G.slotsOf (L.dtOf (.bag s)) dt m [L.sort s] y).bind fun _ S =>
      slotsIds S fun xs => idsT T s (.of xs.fst)
    | none => .pure .nil
  | .list s, t, x => match L.coll? (.list s) [s] with
    | some (_, m, dt) =>
      (x.build (.refl t)).bind fun _ y =>
      (G.slotsOf (L.dtOf (.list s)) dt m [L.sort s] y).bind fun _ S =>
      slotsIds S fun xs => idsT T s (.of xs.fst)
    | none => .pure .nil
  | .table k w, t, x => match L.coll? (.table k w) [k, w] with
    | some (_, m, dt) =>
      (x.build (.refl t)).bind fun _ y =>
      (G.slotsOf (L.dtOf (.table k w)) dt m [L.sort k, L.sort w] y).bind fun _ S =>
      slotsIds S fun xs =>
        (idsT T k (.of xs.fst)).bind fun h1 ps =>
        (idsT T w (.of (xs.snd.lift h1))).bind fun h2 qs =>
        .pure ((ps.lift h2).append qs)
    | none => .pure .nil
  | _, _, _ => .pure .nil
termination_by s => s.size T

/-- One pair of `knownT`: its flag fails, its id is a named one, or a shown pair holds that id. -/
def knownPairT {t : TermTable} (shown : PairsIn L t) (c : TmIn t .bool) (i : TmIn t (L.sort .id)) :
    Grown t (TmIn · .bool) :=
  (G.anyMap shown.val fun hle q hq =>
    (G.eq ⟨q.2.id, (shown.valid q hq).2.le hle⟩ (i.lift hle)).bind fun h1 e =>
    G.andT ⟨q.1.id, (shown.valid q hq).1.le (hle.trans h1)⟩ e).bind fun h1 seen =>
  (G.not (c.lift h1)).bind fun h2 nc =>
  (G.is (L.dtOf .id) 0 (i.lift (h1.trans h2))).bind fun _ fresh =>
  (G.not fresh).bind fun h4 named =>
  (G.or named (seen.lift (by le_chain))).bind fun h5 r =>
  G.or (nc.lift (by le_chain)) r

def knownT (T : TypeTable) {t : TermTable} (shown : PairsIn L t) (s : Ty) (x : TmIn t (L.sort s)) :
    Grown t (TmIn · .bool) :=
  match L.find? .id with
  | some _ =>
    (idsT L T s (.of x)).bind fun h1 ps =>
    G.allMap ps.val fun hle p hp => knownPairT L (shown.lift (h1.trans hle)) ⟨p.1.id, (ps.valid p hp).1.le hle⟩
      ⟨p.2.id, (ps.valid p hp).2.le hle⟩
  | none => G.lit true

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

def IdsExact (X : TermTable) (M : SolverModel) (L : Layout) (ps : List (Tm .bool × Tm (L.sort .id))) (l : List IdV) : Prop :=
  (∀ p ∈ ps, X.Holds M p.1 → ∃ i ∈ l, RelV (T := T) L .id i (X.den M p.2.id)) ∧
    ∀ i ∈ l, ∃ p ∈ ps, X.Holds M p.1 ∧ RelV (T := T) L .id i (X.den M p.2.id)

section
variable {M : SolverModel} {L : Layout}

theorem IdsExact.nil {X : TermTable} : IdsExact (T := T) X M L [] [] := ⟨nofun, nofun⟩

theorem IdsExact.append {X : TermTable} {ps qs : List (Tm .bool × Tm (L.sort .id))} {l m : List IdV}
    (h : IdsExact (T := T) X M L ps l) (h' : IdsExact (T := T) X M L qs m) :
    IdsExact (T := T) X M L (ps ++ qs) (l ++ m) := by
  refine ⟨fun p hp hc => ?_, fun i hi => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨i, hi, e⟩ := h.1 p hp hc; exact ⟨i, List.mem_append_left _ hi, e⟩
    · obtain ⟨i, hi, e⟩ := h'.1 p hp hc; exact ⟨i, List.mem_append_right _ hi, e⟩
  · rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨p, hp, e⟩ := h.2 i hi; exact ⟨p, List.mem_append_left _ hp, e⟩
    · obtain ⟨p, hp, e⟩ := h'.2 i hi; exact ⟨p, List.mem_append_right _ hp, e⟩

theorem IdsExact.congr {X : TermTable} {ps : List (Tm .bool × Tm (L.sort .id))} {l m : List IdV}
    (h : IdsExact (T := T) X M L ps l) (e : ∀ i, i ∈ l ↔ i ∈ m) : IdsExact (T := T) X M L ps m :=
  ⟨fun p hp hc => let ⟨i, hi, h1⟩ := h.1 p hp hc; ⟨i, (e i).1 hi, h1⟩, fun i hi => h.2 i ((e i).2 hi)⟩

theorem relV_id_inj {i j : IdV} {w : Val} (h : RelV (T := T) L .id i w) (h' : RelV (T := T) L .id j w) : i = j := by
  obtain ⟨d, n, hf, e⟩ := (RelWith_id L).1 h
  obtain ⟨d', n', hf', e'⟩ := (RelWith_id L).1 h'
  obtain ⟨rfl, -⟩ : d = d' ∧ n = n' := by simpa using hf.symm.trans hf'
  exact idVal_inj (e.symm.trans e')

theorem IdsExact.held {X : TermTable} {ps : List (Tm .bool × Tm (L.sort .id))} {l : List IdV}
    (h : IdsExact (T := T) X M L ps l) (i : IdV) :
    (∃ p ∈ ps, X.Holds M p.1 ∧ RelV (T := T) L .id i (X.den M p.2.id)) ↔ i ∈ l :=
  ⟨fun ⟨p, hp, hc, e⟩ => let ⟨_, hj, e'⟩ := h.1 p hp hc; relV_id_inj e e' ▸ hj, h.2 i⟩

theorem mem_flatMap_perm {α β : Type} {f : α → List β} {l l' : List α} (hp : l.Perm l') (b : β) :
    b ∈ l.flatMap f ↔ b ∈ l'.flatMap f := by
  simp only [List.mem_flatMap, hp.mem_iff]

theorem mem_flatMap_map {α β γ : Type} {g : α → List γ} {h : β → List γ} {c : γ} (f : α → β)
    (e : ∀ a, c ∈ g a ↔ c ∈ h (f a)) (l : List α) : c ∈ l.flatMap g ↔ c ∈ (l.map f).flatMap h := by
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨a, ha, hc⟩ => ⟨f a, ⟨a, ha, rfl⟩, (e a).1 hc⟩, fun ⟨_, ⟨a, ha, rfl⟩, hc⟩ => ⟨a, ha, (e a).2 hc⟩⟩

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
variable {L : Layout}
open TermTable

/-- What an ids builder claims at `X` of the pairs `ps` it gives for a term of value `w`: in every model where `E`
holds the pairs whose flags hold are the ids `g` finds in each value of type `t` related to `w`. -/
def IdsClaim (t : Ty) (g : t.den T → List IdV) (E : SolverModel → Prop) (w : SolverModel → Val) (X : TermTable)
    (ps : List (Tm .bool × Tm (L.sort .id))) : Prop :=
  ∀ M, E M → ∀ v, RelV (T := T) L t v (w M) → IdsExact (T := T) X M L ps (g v)

/-- Guarding pairs by a condition that means `C`: where `C` holds the guarded pairs find what the pairs find, elsewhere
nothing. -/
theorem guardIds_keeps {t : TermTable} (g : Read t .bool) (ps : PairsIn L t) {E : SolverModel → Prop}
    {C : TermTable → SolverModel → Prop}
    (hg : (g.build (.refl t)).Keeps fun X c => ∀ M, E M → (X.Holds M c.tm ↔ C X M)) :
    (guardIds g ps).Keeps fun X qs => ∀ M, E M → (¬ C X M → IdsExact (T := T) X M L qs.val []) ∧
      ∀ l, C X M → IdsExact (T := T) X M L ps.val l → IdsExact (T := T) X M L qs.val l := by
  obtain ⟨ps, hps⟩ := ps
  cases ps with
  | nil => exact fun _ _ _ _ => ⟨fun _ => .nil, fun _ _ h => h⟩
  | cons p ps =>
    unfold guardIds
    refine Grown.Keeps.bind hg fun h1 c hc => ?_
    refine Grown.Keeps.bind (G.mapT_keeps (hV := fun h l => ⟨h.1.le l, h.2.le l⟩)
      (R := fun (p : Tm .bool × Tm (L.sort .id)) X q => q.2 = p.2 ∧
      ∀ M, (X.Holds M q.1 ↔ X.Holds M c.tm ∧ X.Holds M p.1)) _ _ fun p _ _ hle => ?_) fun h2 qs hqs X hX M hE => ?_
    · refine Grown.Keeps.bind (G.andT_holds _ _) fun h2 a ha X hX => ⟨rfl, ha X hX⟩
    have hcX := hc X (by le_chain) M hE
    have hqs := hqs X hX
    refine ⟨fun hC => ⟨fun q hq hq1 => ?_, nofun⟩, fun l hC h => ⟨fun q hq hq1 => ?_, fun i hi => ?_⟩⟩
    · obtain ⟨p', -, hr⟩ := forall2_mem_right hqs q hq
      exact absurd (hcX.1 ((hr.2 M).1 hq1).1) hC
    · obtain ⟨p', hp', hr⟩ := forall2_mem_right hqs q hq
      obtain ⟨i, hi, e⟩ := h.1 p' hp' ((hr.2 M).1 hq1).2
      exact ⟨i, hi, hr.1 ▸ e⟩
    · obtain ⟨p', hp', hh, e⟩ := h.2 i hi
      obtain ⟨q, hq, hr⟩ := forall2_mem_left hqs p' hp'
      exact ⟨q, hq, (hr.2 M).2 ⟨hcX.2 hC, hh⟩, hr.1 ▸ e⟩

theorem slots_ids {α : Type} {ss : List SmtSort} {X : TermTable} {M : SolverModel} {E : α → List Val → Prop}
    {f : α → List IdV} : (S : List (Slot ss)) → (yss : List (List (Tm .bool × Tm (L.sort .id)))) →
    Forall2 (fun sl qs => (¬ X.Holds M sl.1 → IdsExact (T := T) X M L qs []) ∧
      (X.Holds M sl.1 → ∀ a, E a (sl.2.dens X M) → IdsExact (T := T) X M L qs (f a))) S yss →
    (sv : List (Bool × List Val)) → SlotsDen X M S sv → (ys : List α) → Holds2 E ys sv →
    IdsExact (T := T) X M L yss.flatten (ys.flatMap f)
  | [], [], _, [], _, ys, hy => by
    cases ys with
    | nil => exact .nil
    | cons => exact hy.elim
  | (fl, xs) :: S, qs :: yss, ⟨hq, hS⟩, (b, vs) :: sv, ⟨hf, hxs, hd⟩, ys, hy => by
    simp only [List.flatten_cons]
    cases b with
    | false =>
      have h := (hq.1 (by simp [TermTable.Holds, hf, Val.toBool])).append
        (slots_ids S yss hS sv hd ys (by simpa [Holds2, occupied] using hy))
      simpa using h
    | true =>
      match ys, hy with
      | y :: ys, ⟨hy1, hy2⟩ =>
        simp only [List.flatMap_cons]
        exact (hq.2 (by simp [TermTable.Holds, hf, Val.toBool]) y (hxs ▸ hy1)).append (slots_ids S yss hS sv hd ys hy2)
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => h.elim
  | [], [], _, _ :: _, h, _, _ | _ :: _, _ :: _, _, [], h, _, _ => h.elim

/-- The guarded ids of slots, given what the ids builder of their items finds in each value `E` relates to them. -/
theorem slotsIds_keeps {α : Type} {ss : List SmtSort} {E : α → List Val → Prop} {g : α → List IdV} {t : TermTable}
    (S : SlotsIn t ss) (f : {u : TermTable} → ItemsIn u ss → Grown u (PairsIn L))
    (hf : ∀ {u : TermTable} (xs : ItemsIn u ss), (f xs).Keeps fun X ps =>
      ∀ M a, E a (xs.items.dens X M) → IdsExact (T := T) X M L ps.val (g a)) :
    (slotsIds S f).Keeps fun X qs => ∀ M sv ys, SlotsDen X M S.val sv → Holds2 E ys sv →
      IdsExact (T := T) X M L qs.val (ys.flatMap g) := by
  unfold slotsIds
  refine Grown.Keeps.bind (G.mapT_keeps (R := fun (sl : Slot ss) X qs => ∀ M,
      (¬ X.Holds M sl.1 → IdsExact (T := T) X M L qs []) ∧
      (X.Holds M sl.1 → ∀ a, E a (sl.2.dens X M) → IdsExact (T := T) X M L qs (g a))) _ _ fun sl hsl _ hle => ?_)
    fun _ r hr X hX M sv ys hS hh => slots_ids S.val r.ids (forall2_imp (fun _ _ h => h M) (hr X hX)) sv hS ys hh
  refine Grown.Keeps.bind (hf _) fun h1 ps hps => ?_
  refine (guardIds_keeps (T := T) _ _ (E := fun _ => True) (C := fun X M => X.Holds M sl.1)
    fun X hX M _ => Iff.rfl).mono fun X hX h M => ⟨(h M trivial).1, fun hc a ha =>
      (h M trivial).2 _ hc (hps X ((guardIds _ _).le.trans hX) M a ha)⟩

theorem idsFields_keeps (d k : Nat) : (ts : List Ty) → {t : TermTable} → {x : Read t (.dt d)} → (j : Nat) →
    {f : (s : Ty) → s ∈ ts → {u : TermTable} → Read u (L.sort s) → Grown u (PairsIn L)} →
    {g : (s : Ty) → s ∈ ts → s.den T → List IdV} → {E : SolverModel → Prop} → {w : SolverModel → Val} →
    (∀ s (hs : s ∈ ts) {u : TermTable} (y : Read u (L.sort s)) E' w', y.When E' w' →
      (f s hs y).Keeps fun X ps => IdsClaim (T := T) (L := L) s (g s hs) E' w' X ps.val) → x.When E w →
    (idsFieldsMem L d k ts x j f).Keeps fun X ps => ∀ M, E M → ∀ vs, w M = .ctor d k vs →
      ∀ v : Ty.dens T ts, RelVs (T := T) L ts v (vs.drop j) → IdsExact (T := T) X M L ps.val (idsVsMem ts v g)
  | [], _, _, _, _, _, _, _, _, _ => fun _ _ _ _ _ _ _ _ => .nil
  | s :: ts, _, x, j, f, g, E, w, hf, hx => by
    unfold idsFieldsMem
    refine Grown.Keeps.bind (hf s List.mem_cons_self _ _ _ (hx.field k j)) fun h1 ps hps => ?_
    refine Grown.Keeps.bind (idsFields_keeps d k ts (j + 1) (fun u hu => hf u (List.mem_cons_of_mem _ hu)) (hx.lift h1))
      fun h2 qs hqs X hX M hE vs hw v hv => ?_
    obtain ⟨v1, vr⟩ := v
    obtain ⟨w1, ws, hdr, hw1, hws⟩ := hv
    have hj : vs[j]? = some w1 := by
      have := List.getElem?_drop (xs := vs) (i := j) (j := 0); rw [hdr] at this; simpa using this.symm
    have hj1 : vs.drop (j + 1) = ws := by rw [← List.drop_drop, hdr]; rfl
    have hsel : M.sel d k j (w M) = w1 := by rw [hw]; simp [hj]
    exact (hps X (h2.trans hX) M ⟨hE, by simp [hw, Val.is]⟩ v1
      (by show RelV _ _ _ (M.sel d k j (w M)); rw [hsel]; exact hw1)).append (hqs X hX M hE vs hw vr (hj1 ▸ hws))

theorem idsAlts_keeps (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → {t : TermTable} → {x : Read t (.dt d)} →
    {f : (a : Alt Ty) → a ∈ vs → (s : Ty) → s ∈ a.tys → {u : TermTable} → Read u (L.sort s) → Grown u (PairsIn L)} →
    {g : (a : Alt Ty) → a ∈ vs → (s : Ty) → s ∈ a.tys → s.den T → List IdV} → {E : SolverModel → Prop} →
    {w : SolverModel → Val} →
    (∀ a (ha : a ∈ vs) s (hs : s ∈ a.tys) {u : TermTable} (y : Read u (L.sort s)) E' w', y.When E' w' →
      (f a ha s hs y).Keeps fun X ps => IdsClaim (T := T) (L := L) s (g a ha s hs) E' w' X ps.val) → x.When E w →
    (idsAltsMem L d k vs x f).Keeps fun X ps => ∀ M, E M →
      (∀ j vals, w M = .ctor d j vals → j < k → IdsExact (T := T) X M L ps.val []) ∧
      ∀ v : Ty.alts T vs, RelAlts (T := T) L d k vs v (w M) → IdsExact (T := T) X M L ps.val (idsAltsVMem vs v g)
  | _, [], _, _, _, _, _, _, _, _ => fun _ _ _ _ => ⟨fun _ _ _ _ => .nil, fun v => nomatch v⟩
  | k, a :: vs, _, x, f, g, E, w, hf, hx => by
    unfold idsAltsMem
    refine Grown.Keeps.bind (idsFields_keeps d k a.tys 0 (hf a List.mem_cons_self) hx) fun h1 ps hps => ?_
    refine Grown.Keeps.bind (guardIds_keeps (T := T) _ _ (C := fun _ M => (w M).is d k = true)
      (Read.When.test (Read.When.lift hx h1) k (.refl _))) fun h2 qs hqs => ?_
    refine Grown.Keeps.bind (idsAlts_keeps d (k + 1) vs (fun b hb => hf b (List.mem_cons_of_mem _ hb))
      (hx.lift (h1.trans h2))) fun h3 rs hrs X hX M hE => ?_
    have hqs := hqs X (h3.trans hX) M hE
    have hrs := hrs X hX M hE
    refine ⟨fun j vals hw hj => ?_, fun v hv => ?_⟩
    · exact (hqs.1 (by simp [hw, Val.is]; omega)).append (hrs.1 j vals hw (by omega))
    · cases v with
      | inl v =>
        obtain ⟨vals, hw, hvs⟩ := hv
        show IdsExact X M L (qs.val ++ rs.val) _
        simpa [idsAltsVMem] using (hqs.2 _ (by simp [hw, Val.is])
          (hps X (h2.trans (h3.trans hX)) M hE vals hw v (by simpa using hvs))).append (hrs.1 k vals hw (by omega))
      | inr v =>
        obtain ⟨j, vals, hw, hj⟩ := relAlts_index d (k + 1) vs v _ hv
        exact (hqs.1 (by simp [hw, Val.is]; omega)).append (hrs.2 v hv)

theorem idsClaim_nil {s : Ty} {g : s.den T → List IdV} {E : SolverModel → Prop} {w : SolverModel → Val}
    {t : TermTable} (h : ∀ M, E M → ∀ v, RelV (T := T) L s v (w M) → g v = []) :
    (Grown.pure (t := t) (F := PairsIn L) .nil).Keeps fun X ps => IdsClaim (T := T) (L := L) s g E w X ps.val :=
  fun _ _ M hE v hv => by rw [h M hE v hv]; exact .nil

/-- The ids of a single-item collection's slots, given those of its item type. -/
theorem idsSlots1_keeps {s : Ty} {t : TermTable} (S : SlotsIn t [L.sort s])
    (hrec : ∀ {u : TermTable} {y : Read u (L.sort s)} {E w}, y.When E w →
      (idsT L T s y).Keeps fun X ps => IdsClaim (T := T) (L := L) s (idsV s) E w X ps.val) :
    (slotsIds S fun xs => idsT L T s (.of xs.fst)).Keeps fun X qs => ∀ M sv ys, SlotsDen X M S.val sv →
      Holds2 (EBag (T := T) L s) ys sv → IdsExact (T := T) X M L qs.val (ys.flatMap (idsV s)) :=
  slotsIds_keeps S _ fun xs => (hrec (Read.when_of xs.fst fun _ => True)).mono fun X hX h M a ⟨z, hz, hr⟩ =>
    h M trivial a (by
      simp only [SlotItems.dens, List.cons.injEq, and_true] at hz
      rw [← TmIn.den_at xs.fst ((Grown.le _).trans hX), show X.den M xs.fst.id = z from hz]; exact hr)

theorem ids_keeps : (s : Ty) → {t : TermTable} → {x : Read t (L.sort s)} → {E : SolverModel → Prop} →
    {w : SolverModel → Val} → x.When E w →
    (idsT L T s x).Keeps fun X ps => IdsClaim (T := T) (L := L) s (idsV s) E w X ps.val
  | .id, t, x, E, w, hx => by
    rw [idsT]
    refine Grown.Keeps.bind (G.lit_holds _) fun h1 c hc => ?_
    refine Grown.Keeps.bind (hx h1) fun h2 y hy X hX M hE v hv => ⟨fun p hp _ => ?_, fun i hi => ?_⟩
    · simp only [Grown.pure, List.mem_singleton] at hp; subst hp
      exact ⟨v, by rw [idsV]; exact List.mem_singleton_self _, (congrArg (RelV (T := T) L .id v) (hy X hX M hE)).mpr hv⟩
    · have hi' : i = v := by rw [idsV] at hi; exact List.mem_singleton.1 hi
      subst hi'
      exact ⟨_, List.mem_singleton_self _, (hc X (h2.trans hX) M).2 rfl,
        (congrArg (RelV (T := T) L .id i) (hy X hX M hE)).mpr hv⟩
  | .int, _, _, _, _, _ | .str, _, _, _, _, _ | .point _, _, _, _, _, _ | .span, _, _, _, _, _
  | .bool, _, _, _, _, _ | .dsl .., _, _, _, _, _ => by
    rw [idsT.eq_def]; exact idsClaim_nil fun _ _ _ _ => by rw [idsV]
  | .fn .., _, _, _, _, _ => by
    rw [idsT.eq_def]; exact idsClaim_nil fun _ _ _ hv => ((RelWith_fn L).1 hv).elim
  | .param _, _, _, _, _, _ => by
    rw [idsT.eq_def]; exact idsClaim_nil fun _ _ _ hv => ((RelWith_param L).1 hv).elim
  | .adt i a, t, x, E, w, hx => by
    rw [idsT]
    rcases hf : L.find? (.adt i a) with _ | dn
    · exact idsClaim_nil fun _ _ _ hv => by obtain ⟨_, _, hf', -⟩ := (RelWith_adt L).1 hv; simp_all
    · refine (idsAlts_keeps (L.dtOf (.adt i a)) 0 _ (fun _ _ s _ _ y E' w' hy => ids_keeps s hy) hx).mono
        fun X _ h M hE v hv => ?_
      obtain ⟨d', _, hf', hv⟩ := (RelWith_adt L).1 hv
      rw [idsV]
      exact (h M hE).2 _ (by rw [Layout.dtOf_eq hf']; exact hv)
  | .tuple ts, t, x, E, w, hx => by
    rw [idsT]
    rcases hf : L.find? (.tuple ts) with _ | dn
    · exact idsClaim_nil fun _ _ _ hv => by obtain ⟨_, _, _, hf', -⟩ := (RelWith_tuple L).1 hv; simp_all
    · refine (idsFields_keeps (L.dtOf (.tuple ts)) 0 ts 0 (fun s _ _ y E' w' hy => ids_keeps s hy) hx).mono
        fun X _ h M hE v hv => ?_
      obtain ⟨d', _, vals, hf', hw, hvs⟩ := (RelWith_tuple L).1 hv
      rw [idsV]
      exact h M hE vals (by rw [hw, Layout.dtOf_eq hf']) v (by simpa using hvs)
  | .bag s, t, x, E, w, hx => by
    rw [idsT]
    rcases hco : L.coll? (.bag s) [s] with _ | ⟨d, m, dt⟩
    · refine idsClaim_nil fun _ _ _ hv => ?_
      obtain ⟨_, _, _, _, hco', -⟩ := (RelWith_bag L).1 hv; simp_all
    · refine Grown.Keeps.bind (hx (.refl t)) fun h1 y hy => ?_
      refine Grown.Keeps.bind (G.slotsOf_keeps _) fun h2 S hS => ?_
      refine (idsSlots1_keeps S (ids_keeps s)).mono fun X hX h M hE v hv => ?_
      have l2 := (Grown.le _).trans hX
      obtain ⟨d', m', dt', sv, hco', hm', hw, hl, ys, hp, hh⟩ := (RelWith_bag L).1 hv
      rw [hco] at hco'; cases hco'
      rw [idsV]
      exact (h M sv ys ((hS X l2).2 M sv (by rw [hy X (h2.trans l2) M hE, hw,
        Layout.dtOf_eq (Layout.coll?_eq.1 hco).1]) hm' hl) hh).congr fun i => mem_flatMap_perm hp i
  | .list s, t, x, E, w, hx => by
    rw [idsT]
    rcases hco : L.coll? (.list s) [s] with _ | ⟨d, m, dt⟩
    · refine idsClaim_nil fun _ _ _ hv => ?_
      obtain ⟨_, _, _, _, hco', -⟩ := (RelWith_list L).1 hv; simp_all
    · refine Grown.Keeps.bind (hx (.refl t)) fun h1 y hy => ?_
      refine Grown.Keeps.bind (G.slotsOf_keeps _) fun h2 S hS => ?_
      refine (idsSlots1_keeps S (ids_keeps s)).mono fun X hX h M hE v hv => ?_
      have l2 := (Grown.le _).trans hX
      obtain ⟨d', m', dt', sv, hco', hm', hw, hl, hh⟩ := (RelWith_list L).1 hv
      rw [hco] at hco'; cases hco'
      rw [idsV]
      exact h M sv v ((hS X l2).2 M sv (by rw [hy X (h2.trans l2) M hE, hw,
        Layout.dtOf_eq (Layout.coll?_eq.1 hco).1]) hm' hl) hh
  | .table k u, t, x, E, w, hx => by
    rw [idsT]
    rcases hco : L.coll? (.table k u) [k, u] with _ | ⟨d, m, dt⟩
    · refine idsClaim_nil fun _ _ _ hv => ?_
      obtain ⟨_, _, _, _, hco', -⟩ := (RelWith_table L).1 hv; simp_all
    · refine Grown.Keeps.bind (hx (.refl t)) fun h1 y hy => ?_
      refine Grown.Keeps.bind (G.slotsOf_keeps _) fun h2 S hS => ?_
      refine (slotsIds_keeps (T := T) (E := ETab (T := T) L k u) (g := fun e => idsV k e.1 ++ idsV u e.2) S _ fun xs => ?_).mono
        fun X hX h M hE v hv => ?_
      · refine Grown.Keeps.bind (ids_keeps k (Read.when_of xs.fst fun _ => True)) fun l1 ps hps => ?_
        refine Grown.Keeps.bind (ids_keeps u (Read.when_of (xs.snd.lift l1) fun _ => True))
          fun l2 qs hqs X hX M a ⟨zk, zv, hz, hrk, hrv⟩ => ?_
        simp only [SlotItems.dens, List.cons.injEq, and_true] at hz
        exact (hps X (l2.trans hX) M trivial a.1 (by
          rw [← TmIn.den_at xs.fst (l1.trans (l2.trans hX)), show X.den M xs.fst.id = zk from hz.1]; exact hrk)).append
          (hqs X hX M trivial a.2 (by
            rw [← TmIn.den_at (xs.snd.lift l1) (l2.trans hX), show X.den M (xs.snd.lift l1).id = zv from hz.2]
            exact hrv))
      have l2 := (Grown.le _).trans hX
      obtain ⟨d', m', dt', sv, hco', hm', hw, hl, ys, hp, hh⟩ := (RelWith_table L).1 hv
      rw [hco] at hco'; cases hco'
      rw [idsV]
      exact (h M sv ys ((hS X l2).2 M sv (by rw [hy X (h2.trans l2) M hE, hw,
        Layout.dtOf_eq (Layout.coll?_eq.1 hco).1]) hm' hl) hh).congr fun i => mem_flatMap_perm hp i
termination_by s => s.size T

theorem knownPairT_holds {t : TermTable} (shown : PairsIn L t) (c : TmIn t .bool) (i : TmIn t (L.sort .id)) :
    (knownPairT L shown c i).Keeps fun X r => ∀ M, (X.Holds M r.tm ↔ ¬ X.Holds M c.tm ∨
      (X.den M i.id).is (L.dtOf .id) 0 = false ∨ ∃ q ∈ shown.val, X.Holds M q.1 ∧ X.den M q.2.id = X.den M i.id) := by
  unfold knownPairT
  refine Grown.Keeps.bind (G.anyMap_iff (fun (q : Tm .bool × Tm (L.sort .id)) X M =>
      X.Holds M q.1 ∧ X.den M q.2.id = X.den M i.id) _ _ fun q _ _ hle => ?_) fun h1 seen hseen => ?_
  · refine Grown.Keeps.bind (G.eq_keeps _ _) fun h1 e he => ?_
    refine (G.andT_holds _ _).mono fun X hX ha M => (ha M).trans (and_congr Iff.rfl ?_)
    rw [TermTable.Holds, show X.den M e.tm.id = _ from he X ((G.andT _ _).le.trans hX) M]
    exact ⟨fun h => Val.eq_of_beq _ _ h, fun h => by
      show Val.beq (X.den M q.2.id) (X.den M i.id) = true
      rw [h]; exact Val.beq_refl _⟩
  refine Grown.Keeps.bind (G.not_holds _) fun h2 nc hnc => ?_
  refine Grown.Keeps.bind (G.is_keeps _) fun h3 fresh hfresh => ?_
  refine Grown.Keeps.bind (G.not_holds _) fun h4 named hnamed => ?_
  refine Grown.Keeps.bind (G.or_holds _ _) fun h5 r hr => ?_
  refine (G.or_holds _ _).mono fun X hX ho M => ?_
  have x5 := (G.or _ _).le.trans hX
  have hi : X.Holds M fresh.tm ↔ (X.den M i.id).is (L.dtOf .id) 0 = true := by
    rw [TermTable.Holds, show X.den M fresh.tm.id = _ from hfresh X (by le_chain) M]; rfl
  rw [ho M, TmIn.lift_tm, hnc X (by le_chain) M, TmIn.lift_tm, hr X x5 M, hnamed X (by le_chain) M, hi, TmIn.lift_tm,
    hseen X (by le_chain) M, Bool.not_eq_true]

theorem knownT_holds {t : TermTable} (shown : PairsIn L t) (s : Ty) (x : TmIn t (L.sort s)) :
    (knownT L T shown s x).Keeps fun X r => ∀ M seen (v : s.den T),
      IdsExact (T := T) X M L shown.val seen → RelV (T := T) L s v (X.den M x.id) →
      (X.Holds M r.tm ↔ ∀ i ∈ idsV s v, i.Known seen) := by
  have hx := ids_keeps (T := T) s (Read.when_of x fun _ => True)
  unfold knownT
  rcases hd : L.find? .id with _ | ⟨d, nd⟩
  · refine (G.lit_holds true).mono fun X hX hr M seen v hsn hv => iff_of_true ((hr M).2 rfl) fun i hi => ?_
    obtain ⟨p, -, -, hr⟩ := (hx _ (.refl _) M trivial v (by
      rwa [← TmIn.den_at x ((Grown.le _).trans hX)])).2 i hi
    obtain ⟨d', n', hf, -⟩ := (RelWith_id L).1 hr
    exact absurd (hd.symm.trans hf) (by simp)
  refine Grown.Keeps.bind hx fun h1 ps hps => ?_
  refine (G.allMap_iff (fun (p : Tm .bool × Tm (L.sort .id)) X M => ¬ X.Holds M p.1 ∨
      (X.den M p.2.id).is (L.dtOf .id) 0 = false ∨ ∃ q ∈ shown.val, X.Holds M q.1 ∧ X.den M q.2.id = X.den M p.2.id)
    _ _ fun p _ _ _ => knownPairT_holds _ _ _).mono fun X hX hr M seen v hsn hv => ?_
  have l1 := (Grown.le _).trans hX
  have hx' := hps X l1 M trivial v (by rwa [← TmIn.den_at x (h1.trans l1)])
  rw [hr M]
  have hid : ∀ i w, RelV (T := T) L .id i w → w = idVal d i := fun i w h => by
    obtain ⟨d', n', hf, e⟩ := (RelWith_id L).1 h
    obtain ⟨rfl, -⟩ : d = d' ∧ nd = n' := by simpa using hd.symm.trans hf
    exact e
  have his : ∀ (i : IdV) (y : Tm (L.sort .id)), RelV (T := T) L .id i (X.den M y.id) →
      ((X.den M y.id).is (L.dtOf .id) 0 = true ↔ ∃ c n, i = .fresh c n) := fun i y hy => by
    cases i <;> simp [hid _ _ hy, idVal, Val.is, Layout.dtOf_eq hd]
  constructor
  · intro h i hi
    obtain ⟨p, hp, hc, e⟩ := hx'.2 i hi
    rcases h p hp with h | h | h
    · exact absurd hc h
    · cases i with
      | named _ => trivial
      | fresh c n => exact absurd ((his _ _ e).2 ⟨c, n, rfl⟩) (by simp [h])
    · cases i with
      | named _ => trivial
      | fresh c n =>
        obtain ⟨q, hq, hq1, hq2⟩ := h
        exact (hsn.held _).1 ⟨q, hq, hq1, hq2 ▸ e⟩
  · intro h p hp
    by_cases hc : X.Holds M p.1
    · obtain ⟨i, hi, e⟩ := hx'.1 p hp hc
      cases i with
      | named s => exact .inr (.inl (Bool.eq_false_iff.2 fun hh => by obtain ⟨_, _, h''⟩ := (his _ _ e).1 hh; cases h''))
      | fresh c n =>
        obtain ⟨q, hq, hq1, hq2⟩ := hsn.2 _ (h _ hi)
        exact .inr (.inr ⟨q, hq, hq1, (hid _ _ hq2).trans (hid _ _ e).symm⟩)
    · exact .inl hc

end

end Tazuna.Smt
