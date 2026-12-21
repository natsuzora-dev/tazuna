import Tazuna.Smt.Names
import Tazuna.Smt.Unsat

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- Each pair of `ps` under the guard `g`, built only when there is one. -/
def guardIds {L : Layout} (g : B (Tm .bool)) (ps : List (Tm .bool × Tm (L.sort .id))) :
    B (List (Tm .bool × Tm (L.sort .id))) :=
  match ps with
  | [] => pure []
  | _ => do let g ← g; ps.mapM fun p => do pure (← B.andT g p.1, p.2)

section
variable (L : Layout)

/-- The ids `f` finds in the fields from position `j` of constructor `k` of datatype `d`, read through the branches
and constructors `x` builds; `f` gets each field's membership, as a builder run only where `f` reads it. -/
def idsFieldsMem (d k : Nat) : (ts : List Ty) → B (Tm (.dt d)) → Nat →
    ((t : Ty) → t ∈ ts → B (Tm (L.sort t)) → B (List (Tm .bool × Tm (L.sort .id)))) →
    B (List (Tm .bool × Tm (L.sort .id)))
  | [], _, _, _ => pure []
  | t :: ts, x, j, f => do
    pure ((← f t List.mem_cons_self (do pure (← B.caseK d k j (← x)).2)) ++
      (← idsFieldsMem d k ts x (j + 1) fun u h => f u (List.mem_cons_of_mem _ h)))

/-- The ids `f` finds in whichever variant from constructor `k` on the value `x` of datatype `d` holds, each under
its variant's tester. -/
def idsAltsMem (d : Nat) : Nat → (vs : List (Alt Ty)) → B (Tm (.dt d)) →
    ((a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → B (Tm (L.sort t)) → B (List (Tm .bool × Tm (L.sort .id)))) →
    B (List (Tm .bool × Tm (L.sort .id)))
  | _, [], _, _ => pure []
  | k, a :: vs, x, f => do
    pure ((← guardIds (do B.testK d k (← x)) (← idsFieldsMem L d k a.tys x 0 (f a List.mem_cons_self))) ++
      (← idsAltsMem d (k + 1) vs x fun b h => f b (List.mem_cons_of_mem _ h)))

def idsT (T : TypeTable) : (t : Ty) → B (Tm (L.sort t)) → B (List (Tm .bool × Tm (L.sort .id)))
  | .id, x => do pure [(← tt, ← x)]
  | .adt i a, x => match L.find? (.adt i a) with
    | some _ => idsAltsMem L (L.dtOf (.adt i a)) 0 (TypeDecl.altsAt T i a) x fun _ _ t _ y => idsT T t y
    | none => pure []
  | .tuple ts, x => match L.find? (.tuple ts) with
    | some _ => idsFieldsMem L (L.dtOf (.tuple ts)) 0 ts x 0 fun t _ y => idsT T t y
    | none => pure []
  | .bag t, x => match L.coll? (.bag t) [t] with
    | some (_, m, dt) => do
      (← slotsOf (L.dtOf (.bag t)) dt m [L.sort t] (← x)).flatMapM fun sl => do
        guardIds (pure sl.1) (← idsT T t (pure sl.2.1))
    | none => pure []
  | .list t, x => match L.coll? (.list t) [t] with
    | some (_, m, dt) => do
      (← slotsOf (L.dtOf (.list t)) dt m [L.sort t] (← x)).flatMapM fun sl => do
        guardIds (pure sl.1) (← idsT T t (pure sl.2.1))
    | none => pure []
  | .table k w, x => match L.coll? (.table k w) [k, w] with
    | some (_, m, dt) => do
      (← slotsOf (L.dtOf (.table k w)) dt m [L.sort k, L.sort w] (← x)).flatMapM fun sl => do
        guardIds (pure sl.1) ((← idsT T k (pure sl.2.1)) ++ (← idsT T w (pure sl.2.2.1)))
    | none => pure []
  | _, _ => pure []
termination_by t => t.size T

def knownT (T : TypeTable) (shown : List (Tm .bool × Tm (L.sort .id))) (t : Ty) (x : Tm (L.sort t)) : B (Tm .bool) :=
  match L.find? .id with
  | some (_, _) => do
    B.allT (← (← idsT L T t (pure x)).mapM fun p => do
      let seen ← B.anyT (← shown.mapM fun q => do B.andT q.1 (← B.eq q.2 p.2))
      B.or (← B.not p.1) (← B.or (← B.not (← B.is (L.dtOf .id) 0 p.2)) seen))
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

@[inline] def PairsIn.lift {t t' : TermTable} (ps : PairsIn L t) (h : t.Le t') : PairsIn L t' := ⟨ps.val, ps.valid.le h⟩

/-- A builder that, run from any table after `st`'s, gives a term whose value is `w` in every model where `E`
holds. -/
def BuildsValWhen {s : SmtSort} (st : TermTable) (x : B (Tm s)) (E : SolverModel → Prop) (w : SolverModel → Val) :
    Prop :=
  ∀ st', st.Le st' → Made st' (x st') fun X y => y.Valid X ∧ ∀ M, E M → X.den M y.id = w M

theorem BuildsValWhen.le {s : SmtSort} {st st' : TermTable} {x : B (Tm s)} {E : SolverModel → Prop}
    {w : SolverModel → Val} (h : BuildsValWhen st x E w) (hle : st.Le st') : BuildsValWhen st' x E w :=
  fun st'' h' => h st'' (hle.trans h')

theorem BuildsVal.when {s : SmtSort} {st : TermTable} {x : B (Tm s)} {w : SolverModel → Val} (h : BuildsVal st x w)
    (E : SolverModel → Prop) : BuildsValWhen st x E w :=
  fun st' h' => (h st' h').mono fun _ _ _ hy => ⟨hy.1, fun M _ => hy.2 M⟩

theorem BuildsValWhen.caseSnd {s : SmtSort} {d k j : Nat} {x : B (Tm (.dt d))} {E : SolverModel → Prop}
    {w : SolverModel → Val} {st : TermTable} (hx : BuildsValWhen st x E w) :
    BuildsValWhen st (do pure (← B.caseK (s := s) d k j (← x)).2) (fun M => E M ∧ (w M).is d k = true)
      fun M => M.sel d k j (w M) := fun st' h' => by
  refine Made.bind' (hx st' h') fun y st1 h1 hy => ?_
  have hm := B.caseK_made (s := s) (k := k) (j := j) y (hy _ (Le.refl _)).1
  refine Made.bind' hm fun r st2 h2 hr => Made.pure' fun X hX => ⟨(hr X hX).1.2, fun M hE => ?_⟩
  have hc := (hr X hX).2 M
  have hyv := (hy X (h2.trans hX)).2 M hE.1
  rw [hc.2 (by rw [hc.1, hyv, hE.2]), hyv]

theorem BuildsValWhen.testK {d k : Nat} {x : B (Tm (.dt d))} {E : SolverModel → Prop} {w : SolverModel → Val}
    {st : TermTable} (hx : BuildsValWhen st x E w) :
    ∀ st', st.Le st' → Made st' ((do B.testK d k (← x)) st') fun X c =>
      c.Valid X ∧ ∀ M, E M → (X.Holds M c ↔ (w M).is d k = true) := fun st' h' => by
  refine Made.bind' (hx st' h') fun y st1 h1 hy => ?_
  have hm := B.testK_made (k := k) y (hy _ (Le.refl _)).1
  refine hm.mono fun X c hX hc => ⟨hc.1, fun M hE => ?_⟩
  rw [TermTable.Holds, hc.2 M, (hy X (hm.le.trans hX)).2 M hE]
  simp [Val.toBool]

/-- What an ids builder claims at `X` of the pairs `ps` it gives for a term of value `w`: built there, and in every
model where `E` holds the pairs whose flags hold are the ids `g` finds in each value of type `t` related to `w`. -/
def IdsClaim (t : Ty) (g : t.den T → List IdV) (E : SolverModel → Prop) (w : SolverModel → Val) (X : TermTable)
    (ps : List (Tm .bool × Tm (L.sort .id))) : Prop :=
  PairsValid X ps ∧ ∀ M, E M → ∀ v, RelV (T := T) L t v (w M) → IdsExact (T := T) X M L ps (g v)

/-- Guarding pairs by `g`: where `g` holds the guarded pairs find what the pairs find, elsewhere nothing. -/
theorem guardIds_made {g : B (Tm .bool)} {E G : SolverModel → Prop} {st : TermTable}
    (hg : ∀ st', st.Le st' → Made st' (g st') fun X c => c.Valid X ∧ ∀ M, E M → (X.Holds M c ↔ G M)) :
    {ps : List (Tm .bool × Tm (L.sort .id))} → PairsValid st ps →
    Made st (guardIds g ps st) fun X qs => PairsValid X qs ∧ ∀ M, E M →
      (¬ G M → IdsExact (T := T) X M L qs []) ∧ ∀ l, G M → IdsExact (T := T) X M L ps l → IdsExact (T := T) X M L qs l
  | [], _ => by
    simp only [guardIds]
    exact Made.pure' fun _ _ => ⟨fun _ h => (nomatch h), fun _ _ => ⟨fun _ => .nil, fun _ _ h => h⟩⟩
  | p :: ps, hps => by
    simp only [guardIds]
    refine Made.bind' (hg st (Le.refl _)) fun c st1 h1 hc => ?_
    have hm := Made.mapM (R := fun p X q => (q.1.Valid X ∧ q.2.Valid X) ∧ q.2 = p.2 ∧
      ∀ M, (X.Holds M q.1 ↔ X.Holds M c ∧ X.Holds M p.1)) (st := st1) (f := fun p => do pure (← B.andT c p.1, p.2))
      (p :: ps) fun q hq st' h' => Made.bind' (B.andT_holds ((hc _ (Le.refl _)).1.le h') ((hps q hq).1.le (h1.trans h')))
        fun a st2 h2 ha => Made.pure' fun X hX => ⟨⟨(ha X hX).1, (hps q hq).2.le (h1.trans (h'.trans (h2.trans hX)))⟩,
          rfl, (ha X hX).2⟩
    refine hm.mono fun X qs hX hqs => ?_
    have hcX := hc X (hm.le.trans hX)
    refine ⟨fun q hq => by obtain ⟨_, _, hr⟩ := forall2_mem_right hqs q hq; exact hr.1, fun M hE => ⟨fun hG => ⟨fun q hq hq1 => ?_, nofun⟩,
      fun l hG h => ⟨fun q hq hq1 => ?_, fun i hi => ?_⟩⟩⟩
    · obtain ⟨p', -, hr⟩ := forall2_mem_right hqs q hq
      exact absurd (((hcX.2 M hE).1 ((hr.2.2 M).1 hq1).1)) hG
    · obtain ⟨p', hp', hr⟩ := forall2_mem_right hqs q hq
      obtain ⟨i, hi, e⟩ := h.1 p' hp' ((hr.2.2 M).1 hq1).2
      exact ⟨i, hi, hr.2.1 ▸ e⟩
    · obtain ⟨p', hp', hh, e⟩ := h.2 i hi
      obtain ⟨q, hq, hr⟩ := forall2_mem_left hqs p' hp'
      exact ⟨q, hq, (hr.2.2 M).2 ⟨(hcX.2 M hE).2 hG, hh⟩, hr.2.1 ▸ e⟩


/-- The claim of a slot's guarded pairs: nothing where its flag fails, else the ids `f` finds in each value `E`
relates to its items. -/
abbrev SlotIds {α : Type} {ss : List SmtSort} (E : α → List Val → Prop) (f : α → List IdV) (sl : Slot ss)
    (X : TermTable) (qs : List (Tm .bool × Tm (L.sort .id))) : Prop :=
  PairsValid X qs ∧ ∀ M, (¬ X.Holds M sl.1 → IdsExact (T := T) X M L qs []) ∧
    (X.Holds M sl.1 → ∀ a, E a (sl.2.dens X M) → IdsExact (T := T) X M L qs (f a))

theorem guardSlot_made {α : Type} {ss : List SmtSort} {E : α → List Val → Prop} {f : α → List IdV} {sl : Slot ss}
    {st : TermTable} (hsl : sl.1.Valid st) {ps : List (Tm .bool × Tm (L.sort .id))} (hps : PairsValid st ps)
    (he : ∀ X, st.Le X → ∀ M a, E a (sl.2.dens X M) → IdsExact (T := T) X M L ps (f a)) :
    Made st (guardIds (pure sl.1) ps st) (SlotIds (T := T) E f sl) := by
  have hm := guardIds_made (T := T) (E := fun _ => True) (G := fun M => st.Holds M sl.1)
    (fun st' h' => Made.pure' fun X hX => ⟨hsl.le (h'.trans hX), fun M _ => Holds.le (h'.trans hX) hsl.1⟩) hps
  refine hm.mono fun X qs hX hq => ⟨hq.1, fun M => ⟨fun hn => (hq.2 M trivial).1 fun h =>
    hn ((Holds.le (hm.le.trans hX) hsl.1).2 h), fun hc a ha => (hq.2 M trivial).2 _
      ((Holds.le (hm.le.trans hX) hsl.1).1 hc) (he X (hm.le.trans hX) M a ha)⟩⟩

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

/-- The guarded pairs of every slot of a collection value. -/
theorem slotsIds_made {α : Type} {ss : List SmtSort} {E : α → List Val → Prop} {f : α → List IdV}
    {h : Slot ss → B (List (Tm .bool × Tm (L.sort .id)))} {d dt n : Nat} {y : Tm (.dt d)} {st : TermTable}
    (hy : y.Valid st)
    (hh : ∀ sl st', st.Le st' → sl.1.Valid st' → sl.2.Valid st' →
      Made st' (h sl st') (SlotIds (T := T) E f sl)) :
    Made st ((do (← slotsOf d dt n ss y).flatMapM h) st) fun X qs => PairsValid X qs ∧ ∀ M sv ys,
      X.den M y.id = slotsVal d dt sv → sv.length = n → (∀ p ∈ sv, p.2.length = ss.length) → Holds2 E ys sv →
      IdsExact (T := T) X M L qs (ys.flatMap f) := by
  refine Made.bind' (slotsOf_made hy) fun S st1 h1 hS => ?_
  have hm := Made.flatMapM (R := SlotIds (T := T) E f) S fun sl hsl st' h' =>
    hh sl st' (h1.trans h') (((hS _ (Le.refl _)).1 sl hsl).1.le h') (((hS _ (Le.refl _)).1 sl hsl).2.le h')
  refine hm.mono fun X qs hX ⟨yss, hf, he⟩ => ?_
  subst he
  refine ⟨PairsValid.flatten fun qs hqs => ?_, fun M sv ys hw hl hp hh2 => slots_ids S yss
    (Ir.forall2_imp (fun _ _ h => h.2 M) hf) sv ((hS X (hm.le.trans hX)).2.2 M sv hw hl hp) ys hh2⟩
  obtain ⟨sl, -, hr⟩ := forall2_mem_right hf qs hqs
  exact hr.1

theorem idsFields_exact (d k : Nat) : (ts : List Ty) → {x : B (Tm (.dt d))} → (j : Nat) →
    {f : (t : Ty) → t ∈ ts → B (Tm (L.sort t)) → B (List (Tm .bool × Tm (L.sort .id)))} →
    {g : (t : Ty) → t ∈ ts → t.den T → List IdV} → {E : SolverModel → Prop} → {w : SolverModel → Val} →
    {st : TermTable} →
    (∀ t (ht : t ∈ ts) (y : B (Tm (L.sort t))) E' w' st', st.Le st' → BuildsValWhen st' y E' w' →
      Made st' (f t ht y st') (IdsClaim (T := T) (L := L) t (g t ht) E' w')) → BuildsValWhen st x E w →
    Made st (idsFieldsMem L d k ts x j f st) fun X ps => PairsValid X ps ∧ ∀ M, E M → ∀ vs, w M = .ctor d k vs →
      ∀ v : Ty.dens T ts, RelVs (T := T) L ts v (vs.drop j) → IdsExact (T := T) X M L ps (idsVsMem ts v g)
  | [], x, j, f, g, E, w, st, _, _ => by
    simp only [idsFieldsMem]
    exact Made.pure' fun _ _ => ⟨fun _ h => (nomatch h), fun _ _ _ _ _ _ => by simpa [idsVsMem] using IdsExact.nil⟩
  | t :: ts, x, j, f, g, E, w, st, hf, hx => by
    simp only [idsFieldsMem]
    refine Made.bind' (hf t List.mem_cons_self _ _ _ st (Le.refl _) (hx.caseSnd (k := k) (j := j))) fun ps st1 h1 hps => ?_
    refine Made.bind' (idsFields_exact d k ts (j + 1) (fun u hu y E' w' st' h' hy =>
      hf u (List.mem_cons_of_mem _ hu) y E' w' st' (h1.trans h') hy) (hx.le h1)) fun qs st2 h2 hqs => ?_
    refine Made.pure' fun X hX => ⟨(hps X (h2.trans hX)).1.append (hqs X hX).1, fun M hE vs hw v hv => ?_⟩
    obtain ⟨v1, vr⟩ := v
    obtain ⟨w1, ws, hdr, hw1, hws⟩ := hv
    have hj : vs[j]? = some w1 := by
      have := List.getElem?_drop (xs := vs) (i := j) (j := 0); rw [hdr] at this; simpa using this.symm
    have hj1 : vs.drop (j + 1) = ws := by rw [← List.drop_drop, hdr]; rfl
    have hsel : M.sel d k j (w M) = w1 := by rw [hw]; simp [hj]
    simp only [idsVsMem]
    exact ((hps X (h2.trans hX)).2 M ⟨hE, by simp [hw, Val.is]⟩ v1 (by show RelV _ _ _ (M.sel d k j (w M)); rw [hsel]; exact hw1)).append
      ((hqs X hX).2 M hE vs hw vr (hj1 ▸ hws))

theorem idsAlts_exact (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → {x : B (Tm (.dt d))} →
    {f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → B (Tm (L.sort t)) → B (List (Tm .bool × Tm (L.sort .id)))} →
    {g : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → t.den T → List IdV} → {E : SolverModel → Prop} →
    {w : SolverModel → Val} → {st : TermTable} →
    (∀ a (ha : a ∈ vs) t (ht : t ∈ a.tys) (y : B (Tm (L.sort t))) E' w' st', st.Le st' →
      BuildsValWhen st' y E' w' → Made st' (f a ha t ht y st') (IdsClaim (T := T) (L := L) t (g a ha t ht) E' w')) →
    BuildsValWhen st x E w →
    Made st (idsAltsMem L d k vs x f st) fun X ps => PairsValid X ps ∧ ∀ M, E M →
      (∀ j vals, w M = .ctor d j vals → j < k → IdsExact (T := T) X M L ps []) ∧
      ∀ v : Ty.alts T vs, RelAlts (T := T) L d k vs v (w M) → IdsExact (T := T) X M L ps (idsAltsVMem vs v g)
  | _, [], x, f, g, E, w, st, _, _ => by
    simp only [idsAltsMem]
    exact Made.pure' fun _ _ => ⟨fun _ h => (nomatch h), fun _ _ => ⟨fun _ _ _ _ => .nil, fun v => nomatch v⟩⟩
  | k, a :: vs, x, f, g, E, w, st, hf, hx => by
    simp only [idsAltsMem]
    refine Made.bind' (idsFields_exact d k a.tys 0 (hf a List.mem_cons_self) hx) fun ps st1 h1 hps => ?_
    refine Made.bind' (guardIds_made (T := T) (E := E) (G := fun M => (w M).is d k = true) ((hx.le h1).testK (k := k))
      (hps _ (Le.refl _)).1) fun qs st2 h2 hqs => ?_
    refine Made.bind' (idsAlts_exact d (k + 1) vs (g := fun b hb => g b (List.mem_cons_of_mem _ hb))
      (fun b hb t ht y E' w' st' h' hy => hf b (List.mem_cons_of_mem _ hb) t ht y E' w' st' ((h1.trans h2).trans h') hy)
      (hx.le (h1.trans h2))) fun rs st3 h3 hrs => ?_
    refine Made.pure' fun X hX => ⟨(hqs X (h3.trans hX)).1.append (hrs X hX).1, fun M hE => ⟨fun j vals hw hj => ?_,
      fun v hv => ?_⟩⟩
    · simpa using (((hqs X (h3.trans hX)).2 M hE).1 (by simp [hw, Val.is]; omega)).append
        (((hrs X hX).2 M hE).1 j vals hw (by omega))
    · cases v with
      | inl v =>
        obtain ⟨vals, hw, hvs⟩ := hv
        simpa [idsAltsVMem] using (((hqs X (h3.trans hX)).2 M hE).2 _ (by simp [hw, Val.is])
          ((hps X (h2.trans (h3.trans hX))).2 M hE vals hw v (by simpa using hvs))).append
          (((hrs X hX).2 M hE).1 k vals hw (by omega))
      | inr v =>
        obtain ⟨j, vals, hw, hj⟩ := relAlts_index d (k + 1) vs v _ hv
        simpa [idsAltsVMem] using (((hqs X (h3.trans hX)).2 M hE).1 (by simp [hw, Val.is]; omega)).append
          (((hrs X hX).2 M hE).2 v hv)

theorem idsClaim_nil {t : Ty} {g : t.den T → List IdV} {E : SolverModel → Prop} {w : SolverModel → Val}
    {st : TermTable} (h : ∀ M, E M → ∀ v, RelV (T := T) L t v (w M) → g v = []) :
    Made st ((pure [] : B (List (Tm .bool × Tm (L.sort .id)))) st) (IdsClaim (T := T) (L := L) t g E w) :=
  Made.pure' fun _ _ => ⟨fun _ h => (nomatch h), fun M hE v hv => by rw [h M hE v hv]; exact .nil⟩

/-- The guarded ids of one slot of a single-item collection, given the ids builder of its item type. -/
theorem idsSlot1_made {t : Ty} (sl : Slot [L.sort t]) {st : TermTable} (v1 : sl.1.Valid st)
    (v2 : sl.2.Valid st) (hrec : ∀ {y : B (Tm (L.sort t))} {E w} {st' : TermTable}, BuildsValWhen st' y E w →
      Made st' (idsT L T t y st') (IdsClaim (T := T) (L := L) t (idsV t) E w)) :
    Made st ((do guardIds (pure sl.1) (← idsT L T t (pure sl.2.1))) st) (SlotIds (T := T) (EBag (T := T) L t) (idsV t) sl) :=
  Made.bind' (hrec ((buildsVal_pure v2.1).when fun _ => True)) fun ps st2 h2 hps =>
    guardSlot_made (v1.le h2) (hps _ (Le.refl _)).1 fun X hX M a ⟨z, hz, hr⟩ => (hps X hX).2 M trivial a (by
      simp only [SlotItems.dens, List.cons.injEq, and_true] at hz
      show RelV (T := T) L t a (st.den M sl.2.1.id)
      rw [← den_le (h2.trans hX) M v2.1.1, hz]; exact hr)

theorem ids_exact : (t : Ty) → {x : B (Tm (L.sort t))} → {E : SolverModel → Prop} → {w : SolverModel → Val} →
    {st : TermTable} → BuildsValWhen st x E w → Made st (idsT L T t x st) (IdsClaim (T := T) (L := L) t (idsV t) E w)
  | .id, x, E, w, st, hx => by
    rw [idsT]
    refine Made.bind' tt_made fun c st1 h1 hc => Made.bind' (hx st1 h1) fun y st2 h2 hy => Made.pure' fun X hX => ?_
    have hcX := hc X (h2.trans hX)
    have hyX := hy X hX
    refine ⟨fun p hp => ?_, fun M hE v hv => ⟨fun p hp _ => ?_, fun i hi => ?_⟩⟩
    · simp only [List.mem_singleton] at hp; subst hp; exact ⟨hcX.1, hyX.1⟩
    · simp only [List.mem_singleton] at hp; subst hp
      exact ⟨v, by rw [idsV]; exact List.mem_singleton_self _, by rw [hyX.2 M hE]; exact hv⟩
    · have hi' : i = v := by rw [idsV] at hi; exact List.mem_singleton.1 hi
      subst hi'
      exact ⟨_, List.mem_singleton_self _, by simp [TermTable.Holds, hcX.2 M, Val.toBool], by rw [hyX.2 M hE]; exact hv⟩
  | .int, _, _, _, _, _ | .str, _, _, _, _, _ | .point _, _, _, _, _, _ | .span, _, _, _, _, _
  | .bool, _, _, _, _, _ | .dsl .., _, _, _, _, _ => by
    rw [idsT.eq_def]; exact idsClaim_nil fun _ _ _ _ => by rw [idsV]
  | .fn .., _, _, _, _, _ => by
    rw [idsT.eq_def]; exact idsClaim_nil fun _ _ _ hv => ((RelWith_fn L).1 hv).elim
  | .param _, _, _, _, _, _ => by
    rw [idsT.eq_def]; exact idsClaim_nil fun _ _ _ hv => ((RelWith_param L).1 hv).elim
  | .adt i a, x, E, w, st, hx => by
    rw [idsT]
    rcases hf : L.find? (.adt i a) with _ | dn
    · exact idsClaim_nil fun _ _ _ hv => by obtain ⟨_, _, hf', -⟩ := (RelWith_adt L).1 hv; simp_all
    · refine (idsAlts_exact (L.dtOf (.adt i a)) 0 _ (fun _ _ t _ y E' w' st' _ hy => ids_exact t hy) hx).mono
        fun X ps _ h => ⟨h.1, fun M hE v hv => ?_⟩
      obtain ⟨d', _, hf', hv⟩ := (RelWith_adt L).1 hv
      rw [idsV]
      exact ((h.2 M hE).2 _ (by rw [Layout.dtOf_eq hf']; exact hv))
  | .tuple ts, x, E, w, st, hx => by
    rw [idsT]
    rcases hf : L.find? (.tuple ts) with _ | dn
    · exact idsClaim_nil fun _ _ _ hv => by obtain ⟨_, _, _, hf', -⟩ := (RelWith_tuple L).1 hv; simp_all
    · refine (idsFields_exact (L.dtOf (.tuple ts)) 0 ts 0 (fun t _ y E' w' st' _ hy => ids_exact t hy) hx).mono
        fun X ps _ h => ⟨h.1, fun M hE v hv => ?_⟩
      obtain ⟨d', _, vals, hf', hw, hvs⟩ := (RelWith_tuple L).1 hv
      rw [idsV]
      exact h.2 M hE vals (by rw [hw, Layout.dtOf_eq hf']) v (by simpa using hvs)
  | .bag t, x, E, w, st, hx => by
    rw [idsT]
    rcases hco : L.coll? (.bag t) [t] with _ | ⟨d, m, dt⟩
    · refine idsClaim_nil fun _ _ _ hv => ?_
      obtain ⟨_, _, _, _, hco', -⟩ := (RelWith_bag L).1 hv; simp_all
    · refine Made.bind' (hx st (Le.refl _)) fun y st1 h1 hy => ?_
      have hm := slotsIds_made (n := m) (dt := dt) (d := L.dtOf (.bag t)) (hy _ (Le.refl _)).1 fun sl st' _ v1 v2 =>
        idsSlot1_made sl v1 v2 fun hy => ids_exact t hy
      refine hm.mono fun X ps hX h => ⟨h.1, fun M hE v hv => ?_⟩
      obtain ⟨d', m', dt', sv, hco', hm', hw, hl, ys, hp, hh⟩ := (RelWith_bag L).1 hv
      rw [hco] at hco'; cases hco'
      rw [idsV]
      exact (h.2 M sv ys (by rw [(hy X (hm.le.trans hX)).2 M hE, hw, Layout.dtOf_eq (Layout.coll?_eq.1 hco).1])
        hm' hl hh).congr fun i => mem_flatMap_perm hp i
  | .list t, x, E, w, st, hx => by
    rw [idsT]
    rcases hco : L.coll? (.list t) [t] with _ | ⟨d, m, dt⟩
    · refine idsClaim_nil fun _ _ _ hv => ?_
      obtain ⟨_, _, _, _, hco', -⟩ := (RelWith_list L).1 hv; simp_all
    · refine Made.bind' (hx st (Le.refl _)) fun y st1 h1 hy => ?_
      have hm := slotsIds_made (n := m) (dt := dt) (d := L.dtOf (.list t)) (hy _ (Le.refl _)).1 fun sl st' _ v1 v2 =>
        idsSlot1_made sl v1 v2 fun hy => ids_exact t hy
      refine hm.mono fun X ps hX h => ⟨h.1, fun M hE v hv => ?_⟩
      obtain ⟨d', m', dt', sv, hco', hm', hw, hl, hh⟩ := (RelWith_list L).1 hv
      rw [hco] at hco'; cases hco'
      rw [idsV]
      exact h.2 M sv v (by rw [(hy X (hm.le.trans hX)).2 M hE, hw, Layout.dtOf_eq (Layout.coll?_eq.1 hco).1]) hm' hl hh
  | .table k u, x, E, w, st, hx => by
    rw [idsT]
    rcases hco : L.coll? (.table k u) [k, u] with _ | ⟨d, m, dt⟩
    · refine idsClaim_nil fun _ _ _ hv => ?_
      obtain ⟨_, _, _, _, hco', -⟩ := (RelWith_table L).1 hv; simp_all
    · have hslot : ∀ (sl : Slot [L.sort k, L.sort u]) st', st.Le st' → sl.1.Valid st' →
          sl.2.Valid st' →
          Made st' ((do guardIds (pure sl.1) ((← idsT L T k (pure sl.2.1)) ++ (← idsT L T u (pure sl.2.2.1)))) st')
            (SlotIds (T := T) (ETab (T := T) L k u) (fun e => idsV k e.1 ++ idsV u e.2) sl) :=
        fun sl st' _ v1 v2 => Made.bind' (ids_exact k ((buildsVal_pure v2.1).when fun _ => True)) fun ps st2 h2 hps =>
          Made.bind' (ids_exact u ((buildsVal_pure (v2.2.1.le h2)).when fun _ => True)) fun qs st3 h3 hqs =>
          guardSlot_made (v1.le (h2.trans h3)) ((hps _ h3).1.append (hqs _ (Le.refl _)).1)
            fun X hX M a ⟨zk, zv, hz, hrk, hrv⟩ => by
              simp only [SlotItems.dens, List.cons.injEq, and_true] at hz
              exact ((hps X (h3.trans hX)).2 M trivial a.1 (by
                show RelV (T := T) L k a.1 (st'.den M sl.2.1.id)
                rw [← den_le (h2.trans (h3.trans hX)) M v2.1.1, hz.1]; exact hrk)).append
                ((hqs X hX).2 M trivial a.2 (by
                  show RelV (T := T) L u a.2 (st2.den M sl.2.2.1.id)
                  rw [← den_le (h3.trans hX) M (v2.2.1.le h2).1, hz.2]; exact hrv))
      refine Made.bind' (hx st (Le.refl _)) fun y st1 h1 hy => ?_
      have hm := slotsIds_made (n := m) (dt := dt) (d := L.dtOf (.table k u)) (hy _ (Le.refl _)).1 fun sl st' h' =>
        hslot sl st' (h1.trans h')
      refine hm.mono fun X ps hX h => ⟨h.1, fun M hE v hv => ?_⟩
      obtain ⟨d', m', dt', sv, hco', hm', hw, hl, ys, hp, hh⟩ := (RelWith_table L).1 hv
      rw [hco] at hco'; cases hco'
      rw [idsV]
      exact (h.2 M sv ys (by rw [(hy X (hm.le.trans hX)).2 M hE, hw, Layout.dtOf_eq (Layout.coll?_eq.1 hco).1])
        hm' hl hh).congr fun i => mem_flatMap_perm hp i
termination_by t => t.size T


/-- One pair of `knownT`: its flag fails, its id is a named one, or a shown pair holds that id. -/
theorem knownPair_made {shown : List (Tm .bool × Tm (L.sort .id))} {p : Tm .bool × Tm (L.sort .id)} {st : TermTable}
    (hs : PairsValid st shown) (hp : p.1.Valid st ∧ p.2.Valid st) :
    Made st ((do
      let seen ← B.anyT (← shown.mapM fun q => do B.andT q.1 (← B.eq q.2 p.2))
      B.or (← B.not p.1) (← B.or (← B.not (← B.is (L.dtOf .id) 0 p.2)) seen) : B (Tm .bool)) st) fun X r => r.Valid X ∧ ∀ M,
      (X.Holds M r ↔ ¬ X.Holds M p.1 ∨ (X.den M p.2.id).is (L.dtOf .id) 0 = false ∨
        ∃ q ∈ shown, X.Holds M q.1 ∧ X.den M q.2.id = X.den M p.2.id) := by
  refine Made.bind' (Made.mapM (R := fun (q : Tm .bool × Tm (L.sort .id)) X (a : Tm .bool) => a.Valid X ∧ ∀ M, (X.Holds M a ↔ X.Holds M q.1 ∧
    X.den M q.2.id = X.den M p.2.id)) shown fun q hq st' h' => ?_) fun as st1 h1 has => ?_
  · refine Made.bind' (B.eq_made ((hs q hq).2.le h') (hp.2.le h')) fun e st2 h2 he => ?_
    have hm := B.andT_holds ((hs q hq).1.le (h'.trans h2)) (he _ (Le.refl _)).1
    refine hm.mono fun X a hX ha => ⟨ha.1, fun M => ?_⟩
    rw [ha.2 M]
    refine and_congr Iff.rfl ?_
    rw [TermTable.Holds, (he X (hm.le.trans hX)).2 M]
    refine ⟨fun h => Val.eq_of_beq _ _ (by simp only [Val.toBool] at h; exact h), fun h => ?_⟩
    show Val.beq _ _ = true
    rw [h]; exact Val.beq_refl _
  have hav : ∀ a ∈ as, a.Valid st1 := fun a ha => by
    obtain ⟨_, _, h⟩ := forall2_mem_right (has _ (Le.refl _)) a ha; exact h.1
  refine Made.bind' (B.anyT_made hav) fun sn st2 h2 hsn => ?_
  refine Made.bind' (B.not_made (hp.1.le (h1.trans h2))) fun n1 st3 h3 hn1 => ?_
  refine Made.bind' (B.is_made (d := L.dtOf .id) (k := 0) (hp.2.le (h1.trans (h2.trans h3)))) fun i1 st4 h4 hi1 => ?_
  refine Made.bind' (B.not_made (hi1 _ (Le.refl _)).1) fun n2 st5 h5 hn2 => ?_
  refine Made.bind' (B.or_made (hn2 _ (Le.refl _)).1 ((hsn _ (Le.refl _)).1.le (h3.trans (h4.trans h5))))
    fun o1 st6 h6 ho1 => ?_
  have hm := B.or_made ((hn1 _ (Le.refl _)).1.le (h4.trans (h5.trans h6))) (ho1 _ (Le.refl _)).1
  refine hm.mono fun X r hX hr => ⟨hr.1, fun M => ?_⟩
  have l6 := hm.le.trans hX
  have hany : (as.any fun a => (X.den M a.id).toBool) = true ↔
      ∃ q ∈ shown, X.Holds M q.1 ∧ X.den M q.2.id = X.den M p.2.id := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨a, ha, hh⟩
      obtain ⟨q, hq, hr⟩ := forall2_mem_right (has X (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans l6)))))) a ha
      exact ⟨q, hq, (hr.2 M).1 hh⟩
    · rintro ⟨q, hq, hh⟩
      obtain ⟨a, ha, hr⟩ := forall2_mem_left (has X (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans l6)))))) q hq
      exact ⟨a, ha, (hr.2 M).2 hh⟩
  rw [TermTable.Holds, hr.2 M, (hn1 X (h4.trans (h5.trans (h6.trans l6)))).2 M, (ho1 X l6).2 M,
    (hn2 X (h6.trans l6)).2 M, (hi1 X (h5.trans (h6.trans l6))).2 M,
    (hsn X (h3.trans (h4.trans (h5.trans (h6.trans l6))))).2 M, ← hany]
  simp [TermTable.Holds, Val.toBool]

theorem knownT_iff {shown : List (Tm .bool × Tm (L.sort .id))} {t : Ty} {x : Tm (L.sort t)} {st : TermTable}
    (hs : PairsValid st shown) (hx : x.Valid st) :
    Made st (knownT L T shown t x st) fun X r => r.Valid X ∧ ∀ M seen (v : t.den T),
      IdsExact (T := T) X M L shown seen → RelV (T := T) L t v (X.den M x.id) →
      (X.Holds M r ↔ ∀ i ∈ idsV t v, i.Known seen) := by
  unfold knownT
  rcases hd : L.find? .id with _ | ⟨d, nd⟩
  · refine (tt_made (st := st)).mono fun X r hX hr => ⟨hr.1, fun M seen v hsn hv => iff_of_true
      (by simp [TermTable.Holds, hr.2 M, Val.toBool]) fun i hi => ?_⟩
    have hm := ids_exact (L := L) (T := T) (st := st) t ((buildsVal_pure hx).when fun _ => True)
    obtain ⟨p, -, -, hr⟩ := ((hm.here).2 M trivial v (by
      show RelV _ _ _ (st.den M x.id); rwa [← den_le ((Made.le (tt_made (st := st))).trans hX) M hx.1])).2 i hi
    obtain ⟨d', n', hf, -⟩ := (RelWith_id L).1 hr
    exact absurd (hd.symm.trans hf) (by simp)
  refine Made.bind' (ids_exact t ((buildsVal_pure hx).when fun _ => True)) fun ps st1 h1 hps => ?_
  have hpv := (hps _ (Le.refl _)).1
  refine Made.bind' (Made.mapM (R := fun (p : Tm .bool × Tm (L.sort .id)) X (r : Tm .bool) => r.Valid X ∧ ∀ M,
    (X.Holds M r ↔ ¬ X.Holds M p.1 ∨ (X.den M p.2.id).is (L.dtOf .id) 0 = false ∨
      ∃ q ∈ shown, X.Holds M q.1 ∧ X.den M q.2.id = X.den M p.2.id)) ps fun p hp st' h' =>
    knownPair_made (hs.le (h1.trans h')) ⟨(hpv p hp).1.le h', (hpv p hp).2.le h'⟩) fun rs st2 h2 hrs => ?_
  have ha := B.allT_made (st := st2) (as := rs) fun r hr => by
    obtain ⟨_, _, h⟩ := forall2_mem_right (hrs _ (Le.refl _)) r hr; exact h.1
  refine ha.mono fun X r hX hr => ⟨hr.1, fun M seen v hsn hv => ?_⟩
  have l2 := ha.le.trans hX
  have hx' := (hps X (h2.trans l2)).2 M trivial v (by
    show RelV _ _ _ (st.den M x.id); rwa [← den_le (h1.trans (h2.trans l2)) M hx.1])
  rw [(hr.2 M)]
  have hall : (∀ a ∈ rs, X.Holds M a) ↔ ∀ p ∈ ps, ¬ X.Holds M p.1 ∨ (X.den M p.2.id).is (L.dtOf .id) 0 = false ∨
      ∃ q ∈ shown, X.Holds M q.1 ∧ X.den M q.2.id = X.den M p.2.id := by
    constructor
    · intro h p hp; obtain ⟨a, ha, hR⟩ := forall2_mem_left (hrs X l2) p hp; exact (hR.2 M).1 (h a ha)
    · intro h a ha; obtain ⟨p, hp, hR⟩ := forall2_mem_right (hrs X l2) a ha; exact (hR.2 M).2 (h p hp)
  rw [hall]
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
