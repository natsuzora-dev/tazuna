import Tazuna.Smt.Encode.Defaults

/-! Builds that may meet a gap, collections, and `eqFn`. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- What `x` builds, or the gaps it meets; the nodes built before a gap stay. -/
abbrev BuildE (t : TermTable) (F : TermTable → Type) := Build t fun u => Except EncodeGaps (F u)

namespace BuildE
variable {t : TermTable} {F G : TermTable → Type}

/-- What follows a build that may meet a gap. -/
@[inline] def bindE (x : BuildE t F) (k : {u : TermTable} → t.Le u → F u → BuildE u G) : BuildE t G :=
  x.bind fun h r => match r with
    | .ok a => k h a
    | .error e => .pure (.error e)

/-- A build that meets no gap. -/
@[inline] def ofG (x : Build t F) : BuildE t F := x.bind fun _ a => .pure (.ok a)

/-- What follows a value read before anything is built, or its gap. -/
@[inline] def look {α : Type} (x : Except EncodeGaps α) (k : (a : α) → x = .ok a → BuildE t G) : BuildE t G :=
  match x, k with
  | .ok a, k => k a rfl
  | .error e, _ => .pure (.error e)

/-- A builder decided before anything is built, read as the gap `r` where there is none. -/
@[inline] def orGap (r : EncodeGap) : Option (Make F) → BuildE t F
  | some b => ofG (b t)
  | none => .pure (.error r)

/-- `Q` of what is built, in every table that keeps it, where no gap was met. -/
def KeepsOk (x : BuildE t F) (Q : {u : TermTable} → TermTable → F u → Prop) : Prop :=
  x.Keeps fun X r => ∀ a, r = .ok a → Q X a

theorem KeepsOk.bind {x : BuildE t F} {k : {u : TermTable} → t.Le u → F u → BuildE u G}
    {P : {u : TermTable} → TermTable → F u → Prop} {Q : {u : TermTable} → TermTable → G u → Prop} (hx : KeepsOk x P)
    (hk : ∀ {u : TermTable} (h : t.Le u) (a : F u), (∀ X, u.Le X → P X a) → KeepsOk (k h a) Q) : KeepsOk (bindE x k) Q := by
  rcases x with ⟨u, h, e | a⟩
  · exact fun _ _ _ h => nomatch h
  · exact hk h a fun X hX => hx X hX a rfl

theorem KeepsOk.after {x : Build t F} {k : {u : TermTable} → t.Le u → F u → BuildE u G}
    {Q : {u : TermTable} → TermTable → G u → Prop} (hk : ∀ {u : TermTable} (h : t.Le u) (a : F u), KeepsOk (k h a) Q) :
    KeepsOk (x.bind k) Q := hk x.le x.val

theorem KeepsOk.ofG {x : Build t F} {Q : {u : TermTable} → TermTable → F u → Prop} (hx : x.Keeps Q) : KeepsOk (ofG x) Q :=
  fun X hX _ h => by cases h; exact hx X hX

theorem KeepsOk.look {α : Type} {x : Except EncodeGaps α} {k : (a : α) → x = .ok a → BuildE t G}
    {Q : {u : TermTable} → TermTable → G u → Prop} (hk : ∀ a h, KeepsOk (k a h) Q) : KeepsOk (look x k) Q := by
  cases x with
  | ok a => exact hk a rfl
  | error e => exact fun _ _ _ h => nomatch h

theorem KeepsOk.forall {ι : Type} {x : BuildE t F} {Q : ι → {u : TermTable} → TermTable → F u → Prop} (h : ∀ i, KeepsOk x (Q i)) :
    KeepsOk x fun X a => ∀ i, Q i X a := fun X hX a e i => h i X hX a e

theorem KeepsOk.ok {a : F t} {Q : {u : TermTable} → TermTable → F u → Prop} (h : ∀ X, t.Le X → Q X a) : KeepsOk (.pure (.ok a)) Q :=
  fun X hX _ e => by cases e; exact h X hX

theorem KeepsOk.trivial {x : BuildE t F} : KeepsOk x fun _ _ => True := fun _ _ _ _ => True.intro

theorem KeepsOk.mono {x : BuildE t F} {Q Q' : {u : TermTable} → TermTable → F u → Prop} (h : KeepsOk x Q)
    (hq : ∀ X, x.tab.Le X → ∀ a : F x.tab, Q X a → Q' X a) : KeepsOk x Q' := fun X hX a e => hq X hX a (h X hX a e)

/-- A plain value built, with a claim that holds of it where no gap was met. -/
@[inline] def sure {α : Type} {P : TermTable → α → Prop} (x : BuildE t fun _ => α) (h : KeepsOk x P) : BuildE t (In P) :=
  ⟨x.tab, x.le, match h' : x.val with | .ok a => .ok ⟨a, h _ (.refl _) a h'⟩ | .error e => .error e⟩
end BuildE

namespace G
variable {S : Signatures} (L : Layout S) {t : TermTable}
open BuildE

def defaultItems (T : TypeTable) (item : List Ty) : BuildE t (ItemsIn · (item.map L.sort)) :=
  orGap (lacks T (.tuple item)) (defaultsS L T item)

/-- `n` free slots. -/
def emptySlots (T : TypeTable) (item : List Ty) (n : Nat) : BuildE t (SlotsIn · (item.map L.sort)) :=
  bindE (defaultItems L T item) fun _ xs => ofG ((lit false).bind fun h ff =>
    .pure ⟨List.replicate n (ff.tm, xs.val), fun sl hsl => by
      rw [(List.mem_replicate.1 hsl).2]; exact ⟨ff.valid, xs.valid.le h⟩⟩)

/-- The collection of `c` that holds the occupied slots of `S`, where they fit. -/
def collOf (T : TypeTable) (c : Ty) (item : List Ty) (S : SlotsIn t (item.map L.sort))
    (hs : L.sort c = .dt (L.dtOf c) := by rfl) : BuildE t fun u => TmIn u (L.sort c) × TmIn u .bool :=
  look (collD L T c item) fun (d, n, dt) _ =>
  bindE (defaultItems L T item) fun h dflt =>
  ofG ((resizeSlots d dt dflt n (S.lift h)).bind fun _ rs =>
    (slotsTerm (L.dtOf c) dt rs.1).bind fun h' r => .pure (r.cast hs.symm, rs.2.lift h'))

/-- The list of `items`, where they fit. -/
def listOf (T : TypeTable) (a : Ty) (items : TmsIn (L.sort a) t) :
    BuildE t fun u => TmIn u (L.sort (.list a)) × TmIn u .bool :=
  look (collD L T (.list a) [a]) fun (_, n, dt) _ =>
  bindE (orGap (lacks T a) (defaultT L T a)) fun h dflt =>
  ofG (if items.val.length ≤ n then
    (lit true).bind fun h1 tr => (lit false).bind fun h2 ff =>
    (slotsTerm (ss := [L.sort a]) (L.dtOf (.list a)) dt ⟨items.val.map (fun x => (tr.tm, x, ())) ++
        List.replicate (n - items.val.length) (ff.tm, dflt.tm, ()), fun sl hsl => by
      rcases List.mem_append.1 hsl with hsl | hsl
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hsl
        exact ⟨tr.valid.le h2, (items.valid x hx).le (by le_chain), trivial⟩
      · rw [(List.mem_replicate.1 hsl).2]; exact ⟨ff.valid, dflt.valid.le (by le_chain), trivial⟩⟩).bind fun _ r =>
    (lit true).bind fun h' c => .pure (r.lift h', c)
  else (slotsTerm (ss := [L.sort a]) (L.dtOf (.list a)) dt ⟨[], fun _ h => nomatch h⟩).bind fun _ r =>
    (lit false).bind fun h' c => .pure (r.lift h', c))
end G

/-- Code made in `t`: it runs in the tables that keep `t`. -/
@[inline] def FnIn.made {A F : TermTable → Type} {t : TermTable} (f : {u : TermTable} → t.Le u → A u → Build u F) : FnIn A F t :=
  ⟨⟨t.Le, .trans, f⟩, .refl _⟩

/-- The tests of a list of types, each built by `f` (which may use the type's membership). -/
def EqFns.build {L : LayoutTypes} {t : TermTable} : (ts : List Ty) →
    ({u : TermTable} → (a : Ty) → a ∈ ts → BuildE u (EqIn (L.sort a))) → BuildE t (In (EqFns.Valid (L := L) (ts := ts)))
  | [], _ => .pure (.ok ⟨(), trivial⟩)
  | a :: ts, f => BuildE.bindE (f a List.mem_cons_self) fun _ g =>
      BuildE.bindE (EqFns.build ts fun b h => f b (List.mem_cons_of_mem _ h)) fun h gs =>
        .pure (.ok ⟨(g.val, gs.val), g.val.keep g.valid h, gs.valid⟩)

/-- The tests of each variant's fields. -/
def EqFnss.build {L : LayoutTypes} {t : TermTable} : (vs : List (Alt Ty)) →
    ({u : TermTable} → (a : Alt Ty) → a ∈ vs → BuildE u (In (EqFns.Valid (L := L) (ts := a.tys)))) →
    BuildE t (In (EqFnss.Valid (L := L) (vs := vs)))
  | [], _ => .pure (.ok ⟨(), trivial⟩)
  | a :: vs, f => BuildE.bindE (f a List.mem_cons_self) fun _ g =>
      BuildE.bindE (EqFnss.build vs fun b h => f b (List.mem_cons_of_mem _ h)) fun h gs =>
        .pure (.ok ⟨(g.val, gs.val), Stays.le (V := EqFns.Valid) g.valid h, gs.valid⟩)

/-- A term of a declared type, tuple or structure at its datatype. -/
abbrev Found.viewT {L : LayoutTypes} {a : Ty} {t : TermTable} (F : Found L a) (x : TmIn t (L.sort a))
    (hs : L.sort a = .dt (L.dtOf a) := by rfl) : TmIn t (.dt F.d) := x.cast (by rw [hs, LayoutTypes.dtOf_eq F.h])

namespace G
section
variable {t : TermTable} {d : Nat} {s sk sv : SmtSort}

/-- Whether two bags' terms, of `n` slots of the datatype `dt`, hold the same items as often. -/
def bagsEqT (dt n : Nat) (eq : EqIn s t) (x y : TmIn t (.dt d)) : Build t (TmIn · .bool) :=
  (slotsOf d dt n [s] x).bind fun h1 A => (slotsOf d dt n [s] (y.lift h1)).bind fun h2 B' =>
  bagEqT (eq.lift (by le_chain)) (A.lift h2) B'

def tablesEqT (dt n : Nat) (keq : EqIn sk t) (eq : EqIn sv t) (dv : TmIn t sv) (x y : TmIn t (.dt d)) : Build t (TmIn · .bool) :=
  (slotsOf d dt n [sk, sv] x).bind fun h1 A => (slotsOf d dt n [sk, sv] (y.lift h1)).bind fun h2 B' =>
  tableEqT (keq.lift (by le_chain)) (eq.lift (by le_chain)) (dv.lift (by le_chain)) (A.lift h2) B'

def listsEqT (dt n : Nat) (eq : EqIn s t) (dv : TmIn t s) (x y : TmIn t (.dt d)) : Build t (TmIn · .bool) :=
  (slotsOf d dt n [s] x).bind fun h1 A => (slotsOf d dt n [s] (y.lift h1)).bind fun h2 B' =>
  listEqT (eq.lift (by le_chain)) (dv.lift (by le_chain)) (A.lift h2) B'
end

variable {S : Signatures} (L : Layout S)
open BuildE

/-- The test of a type's equality; its default values are built once, here. -/
def eqFn (T : TypeTable) : (a : Ty) → {t : TermTable} → BuildE t (EqIn (L.sort a))
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => .pure (.ok (FnIn.made fun _ p => G.eq p.1 p.2))
  | .dsl k a, _ => if k == .fresh then .pure (.ok (FnIn.made fun _ p => G.eq p.1 p.2)) else
      .pure (.error (EncodeGap.unencodable (.equality (.dsl k a))))
  | .tuple ts, _ => if Ty.eqables T ts then .pure (.ok (FnIn.made fun _ p => G.eq p.1 p.2)) else
      look (Found.of L T (.tuple ts)) fun F _ =>
      bindE (EqFns.build ts fun u _ => eqFn T u) fun _ fs => .pure (.ok (FnIn.made fun h p =>
        fieldsEqT F.d 0 0 ts fs.val (Stays.le (V := EqFns.Valid) fs.valid h) (F.viewT p.1) (F.viewT p.2)))
  | .adt i a, _ => if (Ty.adt i a).eqable T then .pure (.ok (FnIn.made fun _ p => G.eq p.1 p.2)) else
      look (Found.of L T (.adt i a)) fun F _ =>
      bindE (EqFnss.build (TypeDecl.altsAt T i a) fun a0 _ => EqFns.build a0.tys fun u _ => eqFn T u) fun _ fss =>
      .pure (.ok (FnIn.made fun h p =>
        altsEqT F.d 0 _ fss.val (Stays.le (V := EqFnss.Valid) fss.valid h) (F.viewT p.1) (F.viewT p.2)))
  | .bag a, _ =>
      look (collD L T (.bag a) [a]) fun (_, n, dt) _ =>
      bindE (eqFn T a) fun _ f => .pure (.ok (FnIn.made fun h p => bagsEqT dt n (f.lift h) p.1 p.2))
  | .table k v, _ =>
      look (collD L T (.table k v) [k, v]) fun (_, n, dt) _ =>
      bindE (orGap (lacks T v) (defaultT L T v)) fun _ dv =>
      bindE (eqFn T k) fun h3 kf => bindE (eqFn T v) fun h4 f => .pure (.ok (FnIn.made fun h p =>
        tablesEqT dt n (kf.lift (by le_chain)) (f.lift h) (dv.lift (by le_chain)) p.1 p.2))
  | .list a, _ =>
      look (collD L T (.list a) [a]) fun (_, n, dt) _ =>
      bindE (orGap (lacks T a) (defaultT L T a)) fun _ dv =>
      bindE (eqFn T a) fun h3 f => .pure (.ok (FnIn.made fun h p => listsEqT dt n (f.lift h) (dv.lift (by le_chain)) p.1 p.2))
  | a@(.fn ..), _ | a@(.param _), _ => .pure (.error (EncodeGap.unencodable (.equality a)))
termination_by a => a.size T
end G
end Tazuna.Smt
