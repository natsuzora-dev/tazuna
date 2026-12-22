import Tazuna.Smt.State

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

def andAll {t : TermTable} : (cs : List (Tm .bool)) → (∀ c ∈ cs, c.Valid t) → Grown t (TmIn · .bool)
  | [], _ => G.lit true
  | c :: cs, h => (andAll cs fun x hx => h x (.tail _ hx)).bind fun h1 r => G.andT ⟨c.id, (h c (.head _)).le h1⟩ r

/-- `c` where `f` holds; nothing new where `c` is `true`. -/
def guardT {t : TermTable} (f c : TmIn t .bool) : Grown t (TmIn · .bool) :=
  if c.node.lit? = some (.bool true) then G.lit true else (G.not f).bind fun h n => G.or n (c.lift h)

/-- `ite c a b`, or `true` when both branches are; the condition is built only when it is read. -/
def iteT {t : TermTable} (c : Read t .bool) (a b : TmIn t .bool) : Grown t (TmIn · .bool) :=
  if a.node.lit? = some (.bool true) ∧ b.node.lit? = some (.bool true) then G.lit true
  else (c.build (.refl t)).bind fun h i => G.ite i (a.lift h) (b.lift h)

/-- That at most `n` of the slots are occupied, asked only where there are more slots than that. The count is the
expression encoder's, untyped until it is. -/
def sizeLeT {ss : List SmtSort} (n : Option Nat) (k : Nat) {t : TermTable} (S : SlotsIn t ss) : Grown t (TmIn · .bool) :=
  match n with
  | some n => if n < k then
      (B.grown _ (sizeT_made S.valid)).bind fun _ s =>
      (G.int n).bind fun h2 m =>
      G.le ⟨s.val.id, (s.holds _ h2).1⟩ m
    else G.lit true
  | none => G.lit true

/-- The checks that are not `true` already. -/
def asking {t : TermTable} (cs : List (TmIn t .bool)) : List (TmIn t .bool) :=
  cs.filter fun c => c.node.lit? != some (.bool true)

/-- That at most `top` of the slots `S` are occupied, and that `item` holds of each occupied one's items. -/
def slotsCapT {ss : List SmtSort} (top : Option Nat) (k : Nat) {t : TermTable} (S : SlotsIn t ss)
    (item : {u : TermTable} → ItemsIn u ss → Grown u (TmIn · .bool)) : Grown t (TmIn · .bool) :=
  (sizeLeT top k S).bind fun h1 sz =>
  (G.mapT TmIn.plain Tm.Valid.le S.val fun hle sl hsl =>
    (item ⟨sl.2, (S.valid sl hsl).2.le (h1.trans hle)⟩).bind fun h3 c =>
    guardT ⟨sl.1.id, (S.valid sl hsl).1.le (h1.trans (hle.trans h3))⟩ c).bind fun h2 cs =>
  (andAll cs.ids cs.valid).bind fun h3 r =>
  G.andT (sz.lift (h2.trans h3)) r

/-- `slotsCapT` of the `n` slots of the collection `x`. -/
def collCapT {ss : List SmtSort} (top : Option Nat) (d dt n : Nat) {t : TermTable} (x : Read t (.dt d))
    (item : {u : TermTable} → ItemsIn u ss → Grown u (TmIn · .bool)) : Grown t (TmIn · .bool) :=
  (x.build (.refl t)).bind fun _ y =>
  (G.slotsOf d dt n ss y).bind fun _ S =>
  slotsCapT top n S item

/-- The checks `f` and `g` of the two items of a slot. -/
def bothItems {s1 s2 : SmtSort} (f : {u : TermTable} → Read u s1 → Grown u (TmIn · .bool))
    (g : {u : TermTable} → Read u s2 → Grown u (TmIn · .bool)) {u : TermTable} (xs : ItemsIn u [s1, s2]) :
    Grown u (TmIn · .bool) :=
  (f (.of xs.fst)).bind fun h1 a =>
  (g (.of (xs.snd.lift h1))).bind fun h2 b =>
  G.andT (a.lift h2) b

section
variable (L : Layout)

/-- The bound of each field `j, j + 1, …` of constructor `k` of `x`, by `f`; a field's selector is built only when its
bound reads it. -/
def capFieldsWith (d k : Nat) : (ts : List Ty) →
    ((t : Ty) → t ∈ ts → {u : TermTable} → Read u (L.sort t) → Grown u (TmIn · .bool)) →
    {u : TermTable} → Read u (.dt d) → Nat → Grown u (TmIn · .bool)
  | [], _, _, _, _ => G.lit true
  | t :: ts, f, _, x, j =>
    (f t List.mem_cons_self (x.sel k j)).bind fun h1 c =>
    (capFieldsWith d k ts (fun u h => f u (List.mem_cons_of_mem _ h)) (x.lift h1) (j + 1)).bind fun h2 r =>
    G.andT (c.lift h2) r

/-- The bound of the fields of whichever constructor `k, k + 1, …` `x` is, by `f`. -/
def capAltsWith (d : Nat) : Nat → (vs : List (Alt Ty)) →
    ((a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → {u : TermTable} → Read u (L.sort t) → Grown u (TmIn · .bool)) →
    {u : TermTable} → Read u (.dt d) → Grown u (TmIn · .bool)
  | _, [], _, _, _ => G.lit true
  | k, a :: vs, f, _, x =>
    (capFieldsWith L d k a.tys (f a List.mem_cons_self) x 0).bind fun h1 c =>
    (capAltsWith d (k + 1) vs (fun b h => f b (List.mem_cons_of_mem _ h)) (x.lift h1)).bind fun h2 r =>
    iteT ((x.lift (h1.trans h2)).is k) (c.lift h2) r

def capT (T : TypeTable) (n : Option Nat) : (t : Ty) → {u : TermTable} → Read u (L.sort t) → Grown u (TmIn · .bool)
  | .list t, _, x => match L.coll? (.list t) [t] with
    | some (_, k, dt) => collCapT n (L.dtOf (.list t)) dt k x fun xs : ItemsIn _ [L.sort t] => capT T n t (.of xs.fst)
    | none => G.lit true
  | .bag t, _, x => match L.coll? (.bag t) [t] with
    | some (_, k, dt) => collCapT n (L.dtOf (.bag t)) dt k x fun xs : ItemsIn _ [L.sort t] => capT T n t (.of xs.fst)
    | none => G.lit true
  | .table k w, _, x => match L.coll? (.table k w) [k, w] with
    | some (_, m, dt) => collCapT n (L.dtOf (.table k w)) dt m x (bothItems (capT T n k) (capT T n w))
    | none => G.lit true
  | .tuple ts, _, x => match L.find? (.tuple ts) with
    | some _ => capFieldsWith L (L.dtOf (.tuple ts)) 0 ts (fun t _ => capT T n t) x 0
    | none => G.lit true
  | .adt i a, _, x => match L.find? (.adt i a) with
    | some _ => capAltsWith L (L.dtOf (.adt i a)) 0 (TypeDecl.altsAt T i a) (fun _ _ t _ => capT T n t) x
    | none => G.lit true
  | _, _, _ => G.lit true
termination_by t => t.size T

def namedT (T : TypeTable) (n : Option Nat) (m : Nat) : (t : Ty) → {u : TermTable} → Read u (L.sort t) →
    Grown u (TmIn · .bool)
  | .list t, _, x => match L.coll? (.list t) [t] with
    | some (_, k, dt) =>
      collCapT (some m) (L.dtOf (.list t)) dt k x fun xs : ItemsIn _ [L.sort t] => capT L T n t (.of xs.fst)
    | none => G.lit true
  | .bag t, _, x => match L.coll? (.bag t) [t] with
    | some (_, k, dt) =>
      collCapT (some m) (L.dtOf (.bag t)) dt k x fun xs : ItemsIn _ [L.sort t] => capT L T n t (.of xs.fst)
    | none => G.lit true
  | .table k w, _, x => match L.coll? (.table k w) [k, w] with
    | some (_, m', dt) => collCapT (some m) (L.dtOf (.table k w)) dt m' x (bothItems (capT L T n k) (capT L T n w))
    | none => G.lit true
  | t, _, x => capT L T n t x

def fieldBoundT (T : TypeTable) (w : Written) (j : Nat) (t : Ty) {u : TermTable} (x : Read u (L.sort t)) :
    Grown u (TmIn · .bool) :=
  match w.fields.lookup j with
  | some m => namedT L T w.maxItems m t x
  | none => capT L T w.maxItems t x

def fieldsRT (T : TypeTable) (w : Written) (d k : Nat) : List Ty → {u : TermTable} → Read u (.dt d) → Nat →
    Grown u (TmIn · .bool)
  | [], _, _, _ => G.lit true
  | t :: ts, _, x, j =>
    (fieldBoundT L T w j t (x.sel k j)).bind fun h1 c =>
    (fieldsRT T w d k ts (x.lift h1) (j + 1)).bind fun h2 r =>
    G.andT (c.lift h2) r

def altsRT (T : TypeTable) (w : Written) (d : Nat) : Nat → List (Alt Ty) → {u : TermTable} → Read u (.dt d) →
    Grown u (TmIn · .bool)
  | _, [], _, _ => G.lit true
  | k, ⟨_, fs⟩ :: vs, _, x =>
    (fieldsRT L T w d k (fs.map Field.ty) x 0).bind fun h1 c =>
    (altsRT T w d (k + 1) vs (x.lift h1)).bind fun h2 r =>
    iteT ((x.lift (h1.trans h2)).is k) (c.lift h2) r

def dataT (T : TypeTable) (w : Written) : (t : Ty) → {u : TermTable} → Read u (L.sort t) → Grown u (TmIn · .bool)
  | .adt i a, _, x => match L.find? (.adt i a) with
    | some _ => altsRT L T w (L.dtOf (.adt i a)) 0 (TypeDecl.altsAt T i a) x
    | none => G.lit true
  | t, _, x => capT L T w.maxItems t x

/-- Whether a machine's table stays within the written bounds. -/
def tableBoundT (w : Written) {d e : Ty} (m : MachineV T d e) {u : TermTable} (x : TmIn u (L.sort m.table)) :
    Grown u (TmIn · .bool) :=
  match L.coll? m.table [m.key, m.state] with
  | some (_, k, dt) => collCapT (w.machine m.name) (L.dtOf m.table) dt k (.of x)
    (bothItems (capT L T w.maxItems m.key) (capT L T w.maxItems m.state))
  | none => G.lit true

def instancesT (w : Written) {d e : Ty} : (ms : List (MachineV T d e)) → {u : TermTable} → TablesIn L ms u →
    Grown u (TmIn · .bool)
  | [], _, _ => G.lit true
  | m :: ms, _, xs =>
    (tableBoundT L w m xs.uncons.1).bind fun h1 c =>
    (instancesT w ms (xs.uncons.2.lift h1)).bind fun h2 r =>
    G.andT (c.lift h2) r

def inputT {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {u : TermTable} : SymInput L v lf n → Grown u (TmIn · .bool)
  | .command i caller payload => both v.caller (v.commands.get i).payload caller payload
  | .query i caller payload => both v.caller (v.queries.get i).payload caller payload
  | .response k _ _ value => capT L T L.written.maxItems (responseTy lf.shapes[k].result lf.shapes[k].rejection) (.var _ value)
  | .event i value => capT L T L.written.maxItems (v.subscriptions.get i).event (.var _ value)
  | .clock _ => G.lit true
  | .timer j k => capT L T L.written.maxItems (v.machines.get j).key (.var _ k)
where
  both {u : TermTable} (t₁ t₂ : Ty) (k₁ k₂ : Nat) : Grown u (TmIn · .bool) :=
    (capT L T L.written.maxItems t₁ (.var _ k₁)).bind fun _ a =>
    (capT L T L.written.maxItems t₂ (.var _ k₂)).bind fun h2 b =>
    G.andT (a.lift h2) b

end

section
variable {M : SolverModel} {L : Layout}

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

theorem andAll_holds {t : TermTable} : (cs : List (Tm .bool)) → (h : ∀ c ∈ cs, c.Valid t) →
    (andAll cs h).Keeps fun X r => ∀ M, (X.Holds M r.tm ↔ ∀ c ∈ cs, X.Holds M c)
  | [], _ => (G.lit_holds true).mono fun _ _ h M => iff_of_true ((h M).2 rfl) (by simp)
  | c :: cs, h => by
    unfold andAll
    refine Grown.Keeps.bind (andAll_holds cs _) fun _ r hr => (G.andT_holds _ _).mono fun X hX hc M => ?_
    rw [hc M, hr X ((Grown.le _).trans hX) M]
    simp [TmIn.tm]

theorem guardT_holds {t : TermTable} (f c : TmIn t .bool) :
    (guardT f c).Keeps fun X r => ∀ M, (X.Holds M r.tm ↔ (X.Holds M f.tm → X.Holds M c.tm)) := by
  unfold guardT
  split
  · rename_i h
    exact (G.lit_holds true).mono fun X hX hr M =>
      iff_of_true ((hr M).2 rfl) fun _ => c.holds_of_lit h ((Grown.le _).trans hX) M
  · refine Grown.Keeps.bind (G.not_holds _) fun _ n hn => (G.or_holds _ _).mono fun X hX hr M => ?_
    rw [hr M, hn X ((Grown.le _).trans hX) M, TmIn.lift_tm]
    exact Classical.or_iff_not_imp_left.trans (imp_congr_left Classical.not_not)

/-- `iteT` on a condition read as `w`. -/
theorem iteT_holds {t : TermTable} {c : Read t .bool} (a b : TmIn t .bool) {w : SolverModel → Val} (hc : c.Gives w) :
    (iteT c a b).Keeps fun X r => ∀ M, (X.Holds M r.tm ↔ if (w M).toBool then X.Holds M a.tm else X.Holds M b.tm) := by
  unfold iteT
  split
  · rename_i h
    refine (G.lit_holds true).mono fun X hX hr M => iff_of_true ((hr M).2 rfl) ?_
    have l := (Grown.le _).trans hX
    split
    · exact a.holds_of_lit h.1 l M
    · exact b.holds_of_lit h.2 l M
  · refine Grown.Keeps.bind (hc _) fun _ y hy => (G.ite_keeps _ _ _).mono fun X hX hr M => ?_
    simp only [TermTable.Holds, TmIn.tm, hr M, TmIn.lift_id, hy X ((Grown.le _).trans hX) M trivial]
    split <;> rfl

theorem sizeLeT_holds {ss : List SmtSort} (n : Option Nat) (k : Nat) {t : TermTable} (S : SlotsIn t ss) :
    (sizeLeT n k S).Keeps fun X r => ∀ M sv, SlotsDen X M S.val sv → sv.length = k →
      (X.Holds M r.tm ↔ Written.le n (occupied sv).length = true) := by
  cases n with
  | none => exact (G.lit_holds true).mono fun X _ h M _ _ _ => iff_of_true ((h M).2 rfl) rfl
  | some n =>
    unfold sizeLeT
    dsimp only
    split
    · refine Grown.Keeps.bind (B.grown_keeps _ _) fun h1 s hs => ?_
      refine Grown.Keeps.bind (G.int_keeps _) fun h2 m hm => (G.le_keeps _ _).mono fun X hX hr M sv hSD _ => ?_
      have l2 := (Grown.le _).trans hX
      simp only [TermTable.Holds, TmIn.tm, hr M, (hs X (h2.trans l2)).2 M sv hSD, hm X l2 M, Val.toBool, Val.toInt,
        Written.le, decide_eq_true_eq]
      omega
    · exact (G.lit_holds true).mono fun X _ h M sv _ hk => by
        have hle : (occupied sv).length ≤ k := hk ▸ List.length_filterMap_le _ sv
        simp only [(h M).2 rfl, true_iff, Written.le, decide_eq_true_eq]; omega

theorem slotsCapT_keeps {α : Type} {ss : List SmtSort} {E : α → List Val → Prop} {P : α → Prop} (top : Option Nat)
    (k : Nat) {t : TermTable} (S : SlotsIn t ss) {item : {u : TermTable} → ItemsIn u ss → Grown u (TmIn · .bool)}
    (hitem : ∀ {u : TermTable} (xs : ItemsIn u ss), (item xs).Keeps fun X c =>
      ∀ M y, E y (xs.items.dens X M) → (X.Holds M c.tm ↔ P y)) :
    (slotsCapT top k S item).Keeps fun X r => ∀ M sv ys, SlotsDen X M S.val sv → sv.length = k →
      Holds2 E ys sv → (X.Holds M r.tm ↔ Written.le top ys.length = true ∧ ∀ y ∈ ys, P y) := by
  unfold slotsCapT
  refine Grown.Keeps.bind (sizeLeT_holds top k S) fun h1 sz hsz => ?_
  refine Grown.Keeps.bind (G.mapT_keeps (R := fun (sl : Slot ss) X c => ∀ M, (¬ X.Holds M sl.1 → X.Holds M c) ∧
      (X.Holds M sl.1 → ∀ y, E y (sl.2.dens X M) → (X.Holds M c ↔ P y))) S.val _
    fun sl hsl _ hle => ?_) fun h2 cs hcs => ?_
  · refine Grown.Keeps.bind (hitem _) fun h3 ic hic => (guardT_holds _ _).mono fun X hX hr M =>
      ⟨fun hf => (hr M).2 fun h => absurd h hf, fun hf y hy => ?_⟩
    exact (hr M).trans ((forall_prop_of_true hf).trans (hic X ((Grown.le _).trans hX) M y hy))
  refine Grown.Keeps.bind (andAll_holds _ _) fun h3 al hal => (G.andT_holds _ _).mono fun X hX hr M sv ys hSD hk hh => ?_
  have l3 := (Grown.le _).trans hX
  rw [hr M, TmIn.lift_tm, hsz X (h2.trans (h3.trans l3)) M sv hSD hk, hal X l3 M,
    slots_rel S.val sv hSD ys hh cs.ids (forall2_imp (fun _ _ h => h M) (hcs X (h3.trans l3))), holds2_length hh]

/-- A bound check over the slots of a collection value: exact for its items' bound given each item's. -/
theorem collCapT_keeps {ss : List SmtSort} {α : Type} {E : α → List Val → Prop} {P : α → Prop} {d dt n : Nat}
    (top : Option Nat) {t : TermTable} {x : Read t (.dt d)} {w : SolverModel → Val} (hx : x.Gives w)
    {item : {u : TermTable} → ItemsIn u ss → Grown u (TmIn · .bool)}
    (hitem : ∀ {u : TermTable} (xs : ItemsIn u ss), (item xs).Keeps fun X c =>
      ∀ M y, E y (xs.items.dens X M) → (X.Holds M c.tm ↔ P y)) :
    (collCapT top d dt n x item).Keeps fun X c => ∀ M sv es, w M = slotsVal d dt sv → sv.length = n →
      (∀ p ∈ sv, p.2.length = ss.length) → Holds2 E es sv →
      (X.Holds M c.tm ↔ Written.le top es.length = true ∧ ∀ e ∈ es, P e) := by
  unfold collCapT
  refine Grown.Keeps.bind (hx _) fun h1 y hy => ?_
  refine Grown.Keeps.bind (G.slotsOf_keeps _) fun h2 S hS => ?_
  refine (slotsCapT_keeps top n S hitem).mono fun X hX hc M sv es hv hl hw hh => ?_
  have l := (Grown.le _).trans hX
  exact hc M sv es ((hS X l).2 M sv ((hy X (h2.trans l) M trivial).trans hv) hl hw) hl hh

variable (L) in
/-- What a bound check `c` of a value of type `t` claims at `X`: in every model where the value `w` is that of a
structure-free `y`, `c` holds exactly where `P t y` does. -/
def CapClaim (P : (t : Ty) → t.den0 T → Bool) (t : Ty) (w : SolverModel → Val) (X : TermTable) (c : Tm .bool) : Prop :=
  ∀ M (y : t.den0 T), RelStructureFree L t y (w M) → (X.Holds M c ↔ P t y = true)

variable (L) in
/-- `f` checks `P` of the values it reads. -/
def Caps (P : (t : Ty) → t.den0 T → Bool) (t : Ty) (f : {u : TermTable} → Read u (L.sort t) → Grown u (TmIn · .bool)) :
    Prop :=
  ∀ ⦃u : TermTable⦄ ⦃x : Read u (L.sort t)⦄ ⦃w : SolverModel → Val⦄, x.Gives w →
    (f x).Keeps fun X c => CapClaim L P t w X c.tm

theorem caps_true {P : (t : Ty) → t.den0 T → Bool} {t : Ty} {u : TermTable} {w : SolverModel → Val}
    (h : ∀ M (y : t.den0 T), RelStructureFree L t y (w M) → P t y = true) :
    (G.lit (t := u) true).Keeps fun X c => CapClaim L P t w X c.tm :=
  (G.lit_holds true).mono fun _ _ hc M y hy => iff_of_true ((hc M).2 rfl) (h M y hy)

/-- Field `j` of a constructor whose fields from `j` on relate to `y`: what its selector reads, and the rest. -/
theorem field_at {d k j : Nat} {t : Ty} {ts : List Ty} {w : Val} {vals : List Val} (hw : w = .ctor d k vals)
    {y : (Ty.semsWith Dsl.base T (t :: ts)).1} (hy : RelStructureFrees L (t :: ts) y (vals.drop j)) :
    ∃ v, M.sel d k j w = v ∧ RelStructureFree L t y.1 v ∧ RelStructureFrees L ts y.2 (vals.drop (j + 1)) := by
  obtain ⟨v, vs, hd, hv, hvs⟩ := hy
  have hj : vals[j]? = some v := by
    have := List.getElem?_drop (xs := vals) (i := j) (j := 0); rw [hd] at this; simpa using this.symm
  have hj1 : vals.drop (j + 1) = vs := by rw [← List.drop_drop, hd]; rfl
  exact ⟨v, by rw [hw]; simp [hj], hv, hj1 ▸ hvs⟩

theorem capFieldsWith_keeps {P : (t : Ty) → t.den0 T → Bool} (d k : Nat) : (ts : List Ty) →
    {f : (t : Ty) → t ∈ ts → {u : TermTable} → Read u (L.sort t) → Grown u (TmIn · .bool)} →
    (∀ t (h : t ∈ ts), Caps L P t (f t h)) → {u : TermTable} → {x : Read u (.dt d)} → {w : SolverModel → Val} →
    x.Gives w → (j : Nat) → (capFieldsWith L d k ts f x j).Keeps fun X c => ∀ M vals, w M = .ctor d k vals →
      ∀ y : (Ty.semsWith Dsl.base T ts).1, RelStructureFrees L ts y (vals.drop j) →
      (X.Holds M c.tm ↔ Dens.all ts y (fun t _ z => P t z) = true)
  | [], _, _, _, _, _, _, _ => (G.lit_holds true).mono fun _ _ h M _ _ _ _ => iff_of_true ((h M).2 rfl) rfl
  | t :: ts, f, hf, _, x, w, hx, j => by
    unfold capFieldsWith
    refine Grown.Keeps.bind (hf t List.mem_cons_self (Read.When.sel hx k j)) fun h1 c hc => ?_
    refine Grown.Keeps.bind (capFieldsWith_keeps d k ts (fun u h => hf u (List.mem_cons_of_mem _ h))
      (Read.When.lift hx h1) (j + 1)) fun h2 r hr => (G.andT_holds _ _).mono fun X hX ha M vals hw y hy => ?_
    have l2 := (Grown.le _).trans hX
    obtain ⟨y0, ys⟩ := y
    obtain ⟨v, hsel, hv, hvs⟩ := field_at (M := M) hw hy
    rw [ha M, TmIn.lift_tm, hc X (h2.trans l2) M y0 (by simp only [hsel]; exact hv), hr X l2 M vals hw ys hvs]
    simp only [Dens.all, Bool.and_eq_true]

/-- The two arms of a variant's check: `c` where `w` is constructor `k`, `r` where it is a later one. -/
theorem alts_arms {d k : Nat} {a : Alt Ty} {vs : List (Alt Ty)} {w : Val} {A B C : Prop}
    {y : (Ty.semAltsWith Dsl.base T (a :: vs)).1} (hy : RelStructureFreeAlts L d k (a :: vs) y w)
    (hl : ∀ vals z, w = .ctor d k vals → RelStructureFrees L a.tys z vals → y = .inl z → (A ↔ C))
    (hr : ∀ z, RelStructureFreeAlts L d (k + 1) vs z w → y = .inr z → (B ↔ C)) :
    (if (Val.bool (w.is d k)).toBool then A else B) ↔ C := by
  cases y with
  | inl y =>
    obtain ⟨vals, hv, h⟩ := hy
    simpa [hv, Val.is] using hl vals y hv h rfl
  | inr y =>
    obtain ⟨k', vals, hk, hv⟩ := relDAlts_ctor d (k + 1) vs y w hy
    have hne : w.is d k = false := by simp [hv, Val.is]; omega
    simpa only [hne, toBool_bool, Bool.false_eq_true, ite_false] using hr y hy rfl

theorem capAltsWith_keeps {P : (t : Ty) → t.den0 T → Bool} (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) →
    {f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → {u : TermTable} → Read u (L.sort t) → Grown u (TmIn · .bool)} →
    (∀ a (ha : a ∈ vs) t (h : t ∈ a.tys), Caps L P t (f a ha t h)) → {u : TermTable} → {x : Read u (.dt d)} →
    {w : SolverModel → Val} → x.Gives w →
    (capAltsWith L d k vs f x).Keeps fun X c => ∀ M (y : (Ty.semAltsWith Dsl.base T vs).1),
      RelStructureFreeAlts L d k vs y (w M) → (X.Holds M c.tm ↔ Dens.all _ (Alts.view y).2 (fun t _ z => P t z) = true)
  | _, [], _, _, _, _, _, _ => fun _ _ _ y => nomatch y
  | k, a :: vs, f, hf, _, x, w, hx => by
    unfold capAltsWith
    refine Grown.Keeps.bind (capFieldsWith_keeps d k a.tys (hf a List.mem_cons_self) hx 0) fun h1 cf hcf => ?_
    refine Grown.Keeps.bind (capAltsWith_keeps d (k + 1) vs (fun b hb => hf b (List.mem_cons_of_mem _ hb))
      (Read.When.lift hx h1)) fun h2 ca hca => ?_
    refine (iteT_holds _ _ (Read.When.is (Read.When.lift hx (h1.trans h2)) k)).mono fun X hX hc M y hy => ?_
    have l2 := (Grown.le _).trans hX
    refine (hc M).trans (alts_arms hy (fun vals z hv hz e => ?_) fun z hz e => ?_) <;> subst e
    · exact hcf X (h2.trans l2) M vals hv z (by simpa using hz)
    · exact hca X l2 M z hz

/-- The check of a one-item slot, from that of its item. -/
theorem item1_keeps {t : Ty} {f : {u : TermTable} → Read u (L.sort t) → Grown u (TmIn · .bool)}
    {P : (t : Ty) → t.den0 T → Bool} (hf : Caps L P t f) {u : TermTable} (xs : ItemsIn u [L.sort t]) :
    (f (.of xs.fst)).Keeps fun X c => ∀ M (e : t.den0 T),
      (∃ z, xs.items.dens X M = [z] ∧ RelStructureFree L t e z) → (X.Holds M c.tm ↔ P t e = true) :=
  (hf (Read.gives_of xs.fst)).mono fun X hX hc M e ⟨z, hz, hez⟩ => hc M e (by
    simp only [SlotItems.dens, List.cons.injEq, and_true] at hz
    rw [← TmIn.den_at xs.fst ((Grown.le _).trans hX), show X.den M xs.fst.id = z from hz]; exact hez)

theorem bothItems_keeps {k w : Ty} {f : {u : TermTable} → Read u (L.sort k) → Grown u (TmIn · .bool)}
    {g : {u : TermTable} → Read u (L.sort w) → Grown u (TmIn · .bool)} {P : (t : Ty) → t.den0 T → Bool}
    (hf : Caps L P k f) (hg : Caps L P w g) {u : TermTable} (xs : ItemsIn u [L.sort k, L.sort w]) :
    (bothItems f g xs).Keeps fun X c => ∀ M (e : k.den0 T × w.den0 T),
      (∃ zk zv, xs.items.dens X M = [zk, zv] ∧ RelStructureFree L k e.1 zk ∧ RelStructureFree L w e.2 zv) →
      (X.Holds M c.tm ↔ (P k e.1 && P w e.2) = true) := by
  unfold bothItems
  refine Grown.Keeps.bind (hf (Read.gives_of _)) fun h1 a ha => ?_
  refine Grown.Keeps.bind (hg (Read.gives_of _)) fun h2 b hb =>
    (G.andT_holds _ _).mono fun X hX hc M e ⟨zk, zv, hz, hk, hv⟩ => ?_
  have l := (Grown.le _).trans hX
  simp only [SlotItems.dens, List.cons.injEq, and_true] at hz
  rw [hc M, TmIn.lift_tm, ha X (h2.trans l) M e.1 (by
      rw [← TmIn.den_at xs.fst (h1.trans (h2.trans l)), show X.den M xs.fst.id = zk from hz.1]; exact hk),
    hb X l M e.2 (by
      rw [← TmIn.den_at (xs.snd.lift h1) (h2.trans l), show X.den M (xs.snd.lift h1).id = zv from hz.2]; exact hv),
    Bool.and_eq_true]

/-- The bound check over a list's slots, from its items' checks `g`. -/
theorem listCap_keeps {t : Ty} {d k dt : Nat} (hc : L.coll? (.list t) [t] = some (d, k, dt))
    {g : {u : TermTable} → Read u (L.sort t) → Grown u (TmIn · .bool)} {P : (t : Ty) → t.den0 T → Bool}
    (hg : Caps L P t g) (top : Option Nat) {u : TermTable} {x : Read u (L.sort (.list t))} {w : SolverModel → Val}
    (hx : x.Gives w) :
    (collCapT top (L.dtOf (.list t)) dt k x fun xs : ItemsIn _ [L.sort t] => g (.of xs.fst)).Keeps fun X c =>
      ∀ M (xs : List (t.den0 T)), RelStructureFree L (.list t) xs (w M) →
        (X.Holds M c.tm ↔ (Written.le top xs.length && xs.all (P t)) = true) := by
  refine (collCapT_keeps (E := fun (e : t.den0 T) vs => ∃ z, vs = [z] ∧ RelStructureFree L t e z)
    (P := fun e => P t e = true) top hx fun xs => item1_keeps hg xs).mono fun X _ hc' M xs hrel => ?_
  obtain ⟨d', k', dt', sv, hc2, hl, hv, hw, hh⟩ := (RelWith_list L).1 hrel
  rw [hc] at hc2; cases hc2
  rw [hc' M sv xs (by rw [hv, Layout.dtOf_eq (Layout.coll?_eq.1 hc).1]) hl (by simpa using hw) hh, Bool.and_eq_true,
    ← all_perm (List.Perm.refl xs)]

/-- The bound check over a bag's slots, from its items' checks `g`. -/
theorem bagCap_keeps {t : Ty} {d k dt : Nat} (hc : L.coll? (.bag t) [t] = some (d, k, dt))
    {g : {u : TermTable} → Read u (L.sort t) → Grown u (TmIn · .bool)} {P : (t : Ty) → t.den0 T → Bool}
    (hg : Caps L P t g) (top : Option Nat) {u : TermTable} {x : Read u (L.sort (.bag t))} {w : SolverModel → Val}
    (hx : x.Gives w) :
    (collCapT top (L.dtOf (.bag t)) dt k x fun xs : ItemsIn _ [L.sort t] => g (.of xs.fst)).Keeps fun X c =>
      ∀ M (xs : List (t.den0 T)), RelStructureFree L (.bag t) xs (w M) →
        (X.Holds M c.tm ↔ (Written.le top xs.length && xs.all (P t)) = true) := by
  refine (collCapT_keeps (E := fun (e : t.den0 T) vs => ∃ z, vs = [z] ∧ RelStructureFree L t e z)
    (P := fun e => P t e = true) top hx fun xs => item1_keeps hg xs).mono fun X _ hc' M xs hrel => ?_
  obtain ⟨d', k', dt', sv, hc2, hl, hv, hw, ys, hp, hh⟩ := (RelWith_bag L).1 hrel
  rw [hc] at hc2; cases hc2
  rw [hc' M sv ys (by rw [hv, Layout.dtOf_eq (Layout.coll?_eq.1 hc).1]) hl (by simpa using hw) hh, Bool.and_eq_true,
    ← all_perm hp, hp.length_eq]

/-- The bound check over a table's slots, from its keys' checks `f` and values' checks `g`. -/
theorem tableCap_keeps {k w : Ty} {d m dt : Nat} (hc : L.coll? (.table k w) [k, w] = some (d, m, dt))
    {f : {u : TermTable} → Read u (L.sort k) → Grown u (TmIn · .bool)}
    {g : {u : TermTable} → Read u (L.sort w) → Grown u (TmIn · .bool)} {P : (t : Ty) → t.den0 T → Bool}
    (hf : Caps L P k f) (hg : Caps L P w g) (top : Option Nat) {u : TermTable} {x : Read u (L.sort (.table k w))}
    {wv : SolverModel → Val} (hx : x.Gives wv) :
    (collCapT top (L.dtOf (.table k w)) dt m x (bothItems f g)).Keeps fun X c =>
      ∀ M (tb : (Ty.table k w).den0 T), RelStructureFree L (.table k w) tb (wv M) →
        (X.Holds M c.tm ↔ (Written.le top tb.1.length && tb.1.all fun e => P k e.1 && P w e.2) = true) := by
  refine (collCapT_keeps (E := fun (e : k.den0 T × w.den0 T) vs => ∃ zk zv, vs = [zk, zv] ∧
      RelStructureFree L k e.1 zk ∧ RelStructureFree L w e.2 zv)
    (P := fun e => (P k e.1 && P w e.2) = true) top hx fun xs => bothItems_keeps hf hg xs).mono
      fun X _ hc' M tb hrel => ?_
  obtain ⟨d', m', dt', sv, hc2, hl, hv, hw, ys, hp, hh⟩ := (RelWith_table L).1 hrel
  rw [hc] at hc2; cases hc2
  rw [hc' M sv ys (by rw [hv, Layout.dtOf_eq (Layout.coll?_eq.1 hc).1]) hl (by simpa using hw) hh, Bool.and_eq_true,
    ← all_perm hp, hp.length_eq]

theorem capT_caps (n : Option Nat) : (t : Ty) → Caps (T := T) L (fun t y => Ty.maxItemsOk n t y) t (capT L T n t)
  | .list t => fun _ x w hx => by
    dsimp only; rw [capT]
    rcases hc : L.coll? _ _ with _ | ⟨d, k, dt⟩
    · exact caps_true fun M xs hrel => by obtain ⟨_, _, _, _, hc2, -⟩ := (RelWith_list L).1 hrel; simp_all
    · exact (listCap_keeps hc (capT_caps n t) n hx).mono fun X _ h M xs hr => by
        rw [h M xs hr]; simp only [Ty.maxItemsOk]
  | .bag t => fun _ x w hx => by
    dsimp only; rw [capT]
    rcases hc : L.coll? _ _ with _ | ⟨d, k, dt⟩
    · exact caps_true fun M xs hrel => by obtain ⟨_, _, _, _, hc2, -⟩ := (RelWith_bag L).1 hrel; simp_all
    · exact (bagCap_keeps hc (capT_caps n t) n hx).mono fun X _ h M xs hr => by
        rw [h M xs hr]; simp only [Ty.maxItemsOk]
  | .table k w => fun _ x wv hx => by
    dsimp only; rw [capT]
    rcases hc : L.coll? _ _ with _ | ⟨d, m, dt⟩
    · exact caps_true fun M xs hrel => by obtain ⟨_, _, _, _, hc2, -⟩ := (RelWith_table L).1 hrel; simp_all
    · exact (tableCap_keeps hc (capT_caps n k) (capT_caps n w) n hx).mono fun X _ h M tb hr => by
        rw [h M tb hr]; simp only [Ty.maxItemsOk]
  | .tuple ts => fun _ x w hx => by
    dsimp only; rw [capT]
    rcases hf : L.find? _ with _ | ⟨d, m⟩
    · exact caps_true fun M y hrel => by obtain ⟨_, _, _, hf', -⟩ := (RelWith_tuple L).1 hrel; simp_all
    · refine (capFieldsWith_keeps (P := fun t y => Ty.maxItemsOk n t y) _ 0 ts (fun t _ => capT_caps n t) hx 0).mono
        fun X _ hc M y hrel => ?_
      obtain ⟨d', m', vals, hf', hv, hr⟩ := (RelWith_tuple L).1 hrel
      rw [hf] at hf'; cases hf'
      simp only [Ty.maxItemsOk_tuple]
      exact hc M vals (by rw [hv, Layout.dtOf_eq hf]) y (by simpa using hr)
  | .adt i a => fun _ x w hx => by
    dsimp only; rw [capT]
    rcases hf : L.find? _ with _ | ⟨d, m⟩
    · exact caps_true fun M y hrel => by obtain ⟨_, _, hf', -⟩ := (RelWith_adt L).1 hrel; simp_all
    · refine (capAltsWith_keeps (P := fun t y => Ty.maxItemsOk n t y) _ 0 _ (fun _ _ t _ => capT_caps n t) hx).mono
        fun X _ hc M y hrel => ?_
      obtain ⟨d', m', hf', hr⟩ := (RelWith_adt L).1 hrel
      rw [hf] at hf'; cases hf'
      simp only [Ty.maxItemsOk_adt]
      exact hc M (Adt.toAlts y) (by rw [Layout.dtOf_eq hf]; exact hr)
  | .int | .str | .point _ | .span | .bool | .id | .dsl .. | .fn .. | .param _ => fun _ _ _ _ => by
    simp only [capT]
    exact caps_true fun _ _ _ => by simp [Ty.maxItemsOk]
termination_by t => t.size T

theorem namedT_caps (n : Option Nat) (m : Nat) : (t : Ty) →
    Caps (T := T) L (fun t y => Ty.named n m t y) t (namedT L T n m t)
  | .list t => fun _ x w hx => by
    dsimp only; rw [namedT]
    rcases hc : L.coll? _ _ with _ | ⟨d, k, dt⟩
    · exact caps_true fun M xs hrel => by obtain ⟨_, _, _, _, hc2, -⟩ := (RelWith_list L).1 hrel; simp_all
    · exact (listCap_keeps hc (capT_caps n t) (some m) hx).mono fun X _ h M xs hr => by
        rw [h M xs hr]; simp only [Ty.named, Written.le]
  | .bag t => fun _ x w hx => by
    dsimp only; rw [namedT]
    rcases hc : L.coll? _ _ with _ | ⟨d, k, dt⟩
    · exact caps_true fun M xs hrel => by obtain ⟨_, _, _, _, hc2, -⟩ := (RelWith_bag L).1 hrel; simp_all
    · exact (bagCap_keeps hc (capT_caps n t) (some m) hx).mono fun X _ h M xs hr => by
        rw [h M xs hr]; simp only [Ty.named, Written.le]
  | .table k w => fun _ x wv hx => by
    dsimp only; rw [namedT]
    rcases hc : L.coll? _ _ with _ | ⟨d, m', dt⟩
    · exact caps_true fun M xs hrel => by obtain ⟨_, _, _, _, hc2, -⟩ := (RelWith_table L).1 hrel; simp_all
    · exact (tableCap_keeps hc (capT_caps n k) (capT_caps n w) (some m) hx).mono fun X _ h M tb hr => by
        rw [h M tb hr]; simp only [Ty.named, Written.le]
  | .tuple _ | .adt .. | .int | .str | .point _ | .span | .bool | .id | .dsl .. | .fn .. | .param _ => fun _ _ _ hx => by
    simp only [namedT]
    exact capT_caps n _ hx

theorem fieldBoundT_caps (w : Written) (j : Nat) (t : Ty) :
    Caps (T := T) L (fun t y => w.field j t y) t (fieldBoundT L T w j t) := fun _ x wv hx => by
  unfold fieldBoundT
  cases hl : w.fields.lookup j with
  | some m => exact (namedT_caps w.maxItems m t hx).mono fun X _ h M y hy => by rw [h M y hy]; simp [Written.field, hl]
  | none => exact (capT_caps w.maxItems t hx).mono fun X _ h M y hy => by rw [h M y hy]; simp [Written.field, hl]

theorem fieldsRT_keeps (w : Written) (d k : Nat) : (ts : List Ty) → {u : TermTable} → {x : Read u (.dt d)} →
    {wv : SolverModel → Val} → x.Gives wv → (j : Nat) →
    (fieldsRT L T w d k ts x j).Keeps fun X c => ∀ M vals, wv M = .ctor d k vals →
      ∀ y : (Ty.semsWith Dsl.base T ts).1, RelStructureFrees L ts y (vals.drop j) →
      (X.Holds M c.tm ↔ w.fieldsFrom j ts y = true)
  | [], _, _, _, _, _ => (G.lit_holds true).mono fun _ _ h M _ _ _ _ => iff_of_true ((h M).2 rfl) rfl
  | t :: ts, _, x, wv, hx, j => by
    unfold fieldsRT
    refine Grown.Keeps.bind (fieldBoundT_caps w j t (Read.When.sel hx k j)) fun h1 c hc => ?_
    refine Grown.Keeps.bind (fieldsRT_keeps w d k ts (Read.When.lift hx h1) (j + 1)) fun h2 r hr =>
      (G.andT_holds _ _).mono fun X hX ha M vals hw y hy => ?_
    have l2 := (Grown.le _).trans hX
    obtain ⟨y0, ys⟩ := y
    obtain ⟨v, hsel, hv, hvs⟩ := field_at (M := M) hw hy
    rw [ha M, TmIn.lift_tm, hc X (h2.trans l2) M y0 (by simp only [hsel]; exact hv), hr X l2 M vals hw ys hvs]
    simp only [Written.fieldsFrom, Bool.and_eq_true]

theorem altsRT_keeps (w : Written) (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → {u : TermTable} →
    {x : Read u (.dt d)} → {wv : SolverModel → Val} → x.Gives wv →
    (altsRT L T w d k vs x).Keeps fun X c => ∀ M (y : (Ty.semAltsWith Dsl.base T vs).1),
      RelStructureFreeAlts L d k vs y (wv M) → (X.Holds M c.tm ↔ w.alts vs y = true)
  | _, [], _, _, _, _ => fun _ _ _ y => nomatch y
  | k, ⟨_, fs⟩ :: vs, _, x, wv, hx => by
    unfold altsRT
    refine Grown.Keeps.bind (fieldsRT_keeps w d k (fs.map Field.ty) hx 0) fun h1 cf hcf => ?_
    refine Grown.Keeps.bind (altsRT_keeps w d (k + 1) vs (Read.When.lift hx h1)) fun h2 ca hca => ?_
    refine (iteT_holds _ _ (Read.When.is (Read.When.lift hx (h1.trans h2)) k)).mono fun X hX hc M y hy => ?_
    have l2 := (Grown.le _).trans hX
    refine (hc M).trans (alts_arms hy (fun vals z hv hz e => ?_) fun z hz e => ?_) <;> subst e
    · exact hcf X (h2.trans l2) M vals hv z (by simpa using hz)
    · exact hca X l2 M z hz

theorem dataT_caps (w : Written) : (t : Ty) → Caps (T := T) L (fun t y => w.data t y) t (dataT L T w t)
  | .adt i a => fun _ x wv hx => by
    dsimp only; rw [dataT]
    rcases hf : L.find? _ with _ | ⟨d, m⟩
    · exact caps_true fun M y hrel => by obtain ⟨_, _, hf', -⟩ := (RelWith_adt L).1 hrel; simp_all
    · refine (altsRT_keeps w _ 0 _ hx).mono fun X _ hc M y hrel => ?_
      obtain ⟨d', m', hf', hr⟩ := (RelWith_adt L).1 hrel
      rw [hf] at hf'; cases hf'
      exact hc M (Adt.toAlts y) (by rw [Layout.dtOf_eq hf]; exact hr)
  | .tuple _ | .list _ | .bag _ | .table .. | .int | .str | .point _ | .span | .bool | .id | .dsl .. | .fn .. | .param _ =>
    fun _ _ _ hx => by
      simp only [dataT]
      exact capT_caps w.maxItems _ hx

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

theorem tableBoundT_keeps (w : Written) {v : ServiceV T} (m : MachineV T v.data v.event) {u : TermTable}
    (x : TmIn u (L.sort m.table)) :
    (tableBoundT L w m x).Keeps fun X c => ∀ M (tb : m.table.den0 T),
      RelStructureFree L (.table m.key m.state) tb (X.den M x.id) →
      (X.Holds M c.tm ↔ (Written.le (w.machine m.name) tb.1.length && tb.1.all fun e =>
        Ty.maxItemsOk w.maxItems m.key e.1 && Ty.maxItemsOk w.maxItems m.state e.2) = true) := by
  unfold tableBoundT
  rcases hc : L.coll? m.table [m.key, m.state] with _ | ⟨d, k, dt⟩
  · refine fun X hX M tb hrel => ?_
    obtain ⟨_, _, _, _, hc2, -⟩ := (RelWith_table L).1 hrel
    rw [MachineV.table] at hc
    rw [hc] at hc2; cases hc2
  · refine (tableCap_keeps (P := fun t y => Ty.maxItemsOk w.maxItems t y) hc (capT_caps w.maxItems m.key)
      (capT_caps w.maxItems m.state) _ (Read.gives_of x)).mono fun X hX h M tb hrel => h M tb ?_
    rw [← TmIn.den_at x ((Grown.le _).trans hX)]; exact hrel

theorem instancesT_keeps (w : Written) {v : ServiceV T} : (ms : List (MachineV T v.data v.event)) →
    {u : TermTable} → (xs : TablesIn L ms u) →
    (instancesT L w ms xs).Keeps fun X c => ∀ M (sms : Step.Machines ms),
      MachinesRel X M L ms xs.val sms → (X.Holds M c.tm ↔ w.instances ms sms = true)
  | [], _, _ => (G.lit_holds true).mono fun _ _ h M sms _ => by cases sms; exact iff_of_true ((h M).2 rfl) rfl
  | m :: ms, _, ⟨.cons x xs, hv⟩ => by
    unfold instancesT
    refine Grown.Keeps.bind (tableBoundT_keeps w m _) fun h1 c hc => ?_
    refine Grown.Keeps.bind (instancesT_keeps w ms _) fun h2 r hr =>
      (G.andT_holds _ _).mono fun X hX ha M sms hrel => ?_
    have l2 := (Grown.le _).trans hX
    cases sms with
    | cons insts sms =>
    obtain ⟨⟨tbl, hrl, rfl⟩, hrest⟩ := hrel
    obtain ⟨hlen, hall⟩ := instancesOf_all m tbl fun a b =>
      Ty.maxItemsOk w.maxItems m.key a && Ty.maxItemsOk w.maxItems m.state b
    rw [ha M, TmIn.lift_tm, hc X (h2.trans l2) M tbl (relV_up _ m.table_isStructureFree tbl _ hrl),
      hr X l2 M sms hrest]
    simp only [Written.instances, instancesIn_val, Bool.and_eq_true, hlen, hall, List.all_eq_true]

variable (L) in
/-- Whether the data and the machines' tables stay within the written bounds. -/
def boundsT {v : ServiceV T} {t : TermTable} (data : TmIn t (L.sort v.data)) (tables : TablesIn L v.machines t) :
    Grown t (TmIn · .bool) :=
  (dataT L T L.written v.data (.of data)).bind fun h1 a =>
  (instancesT L L.written v.machines (tables.lift h1)).bind fun h2 b =>
  G.andT (a.lift h2) b

theorem boundsT_keeps {v : ServiceV T} {t : TermTable} (data : TmIn t (L.sort v.data))
    (tables : TablesIn L v.machines t) :
    (boundsT L data tables).Keeps fun X c => ∀ M (r : v.data.den0 T) (sms : Step.Machines v.machines),
      RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree r) (X.den M data.id) →
      MachinesRel X M L v.machines tables.val sms →
      (X.Holds M c.tm ↔ (L.written.data v.data r && L.written.instances v.machines sms) = true) := by
  unfold boundsT
  refine Grown.Keeps.bind (dataT_caps _ _ (Read.gives_of data)) fun h1 a ha => ?_
  refine Grown.Keeps.bind (instancesT_keeps _ _ _) fun h2 b hb => (G.andT_holds _ _).mono fun X hX hc M r sms hr hms => ?_
  have l := (Grown.le _).trans hX
  rw [hc M, TmIn.lift_tm, ha X (h2.trans l) M r (by
    rw [← TmIn.den_at data (h1.trans (h2.trans l))]; exact relV_up _ v.data_isStructureFree r _ hr), hb X l M sms hms,
    Bool.and_eq_true]

theorem inputT_keeps {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {hc : v.caller.isStructureFree T = true}
    (inp : SymInput L v lf n) {u : TermTable} :
    (inputT L inp : Grown u (TmIn · .bool)).Keeps fun X c => ∀ M (x : Input v), inp.decode M L hc = some x →
      (X.Holds M c.tm ↔ L.written.input x = true) := by
  have both : ∀ (t₁ t₂ : Ty) (k₁ k₂ : Nat), (inputT.both L (T := T) (u := u) t₁ t₂ k₁ k₂).Keeps fun X c =>
      ∀ M (y₁ : t₁.den0 T) (y₂ : t₂.den0 T), RelStructureFree L t₁ y₁ (M.vars k₁) →
        RelStructureFree L t₂ y₂ (M.vars k₂) → (X.Holds M c.tm ↔
          Ty.maxItemsOk L.written.maxItems t₁ y₁ = true ∧ Ty.maxItemsOk L.written.maxItems t₂ y₂ = true) := by
    intro t₁ t₂ k₁ k₂
    unfold inputT.both
    refine Grown.Keeps.bind (capT_caps _ t₁ (Read.gives_var _ k₁)) fun h1 a ha => ?_
    refine Grown.Keeps.bind (capT_caps _ t₂ (Read.gives_var _ k₂)) fun h2 b hb =>
      (G.andT_holds _ _).mono fun X hX hcX M y₁ y₂ e₁ e₂ => ?_
    have l := (Grown.le _).trans hX
    rw [hcX M, TmIn.lift_tm, ha X (h2.trans l) M y₁ e₁, hb X l M y₂ e₂]
  cases inp with
  | command i sc si =>
    refine (both _ _ sc si).mono fun X _ hcX M x h => ?_
    obtain ⟨cl, y, rfl, e1, e2⟩ := decode_command h
    rw [hcX M _ _ (relV_up _ _ _ _ e1) (relV_up _ _ _ _ e2)]
    simp [Written.input]
  | query i sc si =>
    refine (both _ _ sc si).mono fun X _ hcX M x h => ?_
    obtain ⟨cl, y, rfl, e1, e2⟩ := decode_query h
    rw [hcX M _ _ (relV_up _ _ _ _ e1) (relV_up _ _ _ _ e2)]
    simp [Written.input]
  | response k j to value =>
    refine (capT_caps _ _ (Read.gives_var _ value)).mono fun X _ hcX M x h => ?_
    obtain ⟨ht, _, y, rfl, -, e1⟩ := decode_response h
    exact hcX M _ (relV_up _ ht _ _ e1)
  | event i sv =>
    refine (capT_caps _ _ (Read.gives_var _ sv)).mono fun X _ hcX M x h => ?_
    obtain ⟨y, rfl, e1⟩ := decode_event h
    exact hcX M _ (relV_up _ _ _ _ e1)
  | clock a =>
    refine (G.lit_holds true).mono fun X _ h M x hd => ?_
    obtain ⟨_, rfl, -⟩ := decode_clock hd
    exact iff_of_true ((h M).2 rfl) rfl
  | timer j k =>
    refine (capT_caps _ _ (Read.gives_var _ k)).mono fun X _ hcX M x h => ?_
    obtain ⟨t, rfl, rfl, e1⟩ := decode_timer h
    exact hcX M _ (relV_up _ _ _ _ e1)

end

end Tazuna.Smt
