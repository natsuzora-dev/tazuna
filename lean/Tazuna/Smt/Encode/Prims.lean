import Tazuna.Smt.Encode.Pats

/-! The built-ins' codes. -/

namespace Tazuna.Smt

@[inline] def ArgsIn.one {t : TermTable} {s : SmtSort} (x : TmIn t s) : ArgsIn t := .cons x .nil

namespace G
variable {t : TermTable}

local macro "fits2 " a:ident b:ident : term => `(TermTable.fits_of (by
  simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, ($a).id_lt, ($a).sortAt_id, ($b).id_lt, ($b).sortAt_id]))

def mul (a b : TmIn t .int) : Grown t (TmIn · .int) := node (.mul a.id b.id) (fits2 a b)
def div (a b : TmIn t .int) : Grown t (TmIn · .int) := node (.div a.id b.id) (fits2 a b)
def mod (a b : TmIn t .int) : Grown t (TmIn · .int) := node (.mod a.id b.id) (fits2 a b)
def len (a : TmIn t .str) : Grown t (TmIn · .int) := node (.len a.id) (fits2 a a)
def cat (a b : TmIn t .str) : Grown t (TmIn · .str) := node (.cat a.id b.id) (fits2 a b)

def scaleT (x : TmIn t .int) (k : Int) : Grown t (TmIn · .int) :=
  match x.node.lit? with
  | some (.int n) => int (n * k)
  | _ => (int k).bind fun h c => mul (x.lift h) c

def absT (a : TmIn t .int) : Grown t (TmIn · .int) :=
  (int 0).bind fun h1 z => (lt (a.lift h1) z).bind fun h2 c => (sub (z.lift h2) (a.lift (h1.trans h2))).bind fun h3 n =>
  ite (c.lift h3) n (a.lift (h1.trans (h2.trans h3)))

/-- Gleam's `/`: truncating, and zero for a zero divisor. SMT-LIB's `div` is Euclidean, so it divides magnitudes. -/
def tdivT (x y : TmIn t .int) : Grown t (TmIn · .int) :=
  (int 0).bind fun h1 z => (absT (x.lift h1)).bind fun h2 ax => (absT (y.lift (h1.trans h2))).bind fun h3 ay =>
  (div (ax.lift h3) ay).bind fun h4 q =>
  have h := h1.trans (h2.trans (h3.trans h4)); have hz := h2.trans (h3.trans h4)
  (eq (y.lift h) (z.lift hz)).bind fun h5 y0 => (lt (x.lift (h.trans h5)) (z.lift (hz.trans h5))).bind fun h6 xn =>
  (lt (y.lift (h.trans (h5.trans h6))) (z.lift (hz.trans (h5.trans h6)))).bind fun h7 yn =>
  (eq (xn.lift h7) yn).bind fun h8 same =>
  have h' := h5.trans (h6.trans (h7.trans h8))
  (sub (z.lift (hz.trans h')) (q.lift h')).bind fun h9 nq =>
  (ite (same.lift h9) (q.lift (h'.trans h9)) nq).bind fun h10 r =>
  ite (y0.lift (h6.trans (h7.trans (h8.trans (h9.trans h10))))) (z.lift (hz.trans (h'.trans (h9.trans h10)))) r

/-- Gleam's `%`: the remainder takes the dividend's sign, and is zero for a zero divisor. -/
def tmodT (x y : TmIn t .int) : Grown t (TmIn · .int) :=
  (int 0).bind fun h1 z => (absT (x.lift h1)).bind fun h2 ax => (absT (y.lift (h1.trans h2))).bind fun h3 ay =>
  (mod (ax.lift h3) ay).bind fun h4 r =>
  have h := h1.trans (h2.trans (h3.trans h4)); have hz := h2.trans (h3.trans h4)
  (eq (y.lift h) (z.lift hz)).bind fun h5 y0 => (lt (x.lift (h.trans h5)) (z.lift (hz.trans h5))).bind fun h6 xn =>
  (sub (z.lift (hz.trans (h5.trans h6))) (r.lift (h5.trans h6))).bind fun h7 nr =>
  (ite (xn.lift h7) nr (r.lift (h5.trans (h6.trans h7)))).bind fun h8 s =>
  ite (y0.lift (h6.trans (h7.trans h8))) (z.lift (hz.trans (h5.trans (h6.trans (h7.trans h8))))) s

def fieldT {s : SmtSort} (d j : Nat) : {t : TermTable} → TmIn t (.dt d) → Nat → Nat → Grown t (TmIn · s)
  | _, x, k, 0 => sel d k j x
  | _, x, k, n + 1 => (is d k x).bind fun h1 c => (sel d k j (x.lift h1)).bind fun h2 a =>
    (fieldT d j (x.lift (h1.trans h2)) (k + 1) n).bind fun h3 b => ite (c.lift (h2.trans h3)) (a.lift h3) b
end G

abbrev Found.termT {L : Layout} {a : Ir.Ty} {t : TermTable} (F : Found L a) (x : TmIn t (.dt F.d))
    (hs : L.sort a = .dt (L.dtOf a) := by rfl) : TmIn t (L.sort a) := x.cast (by rw [hs, Layout.dtOf_eq F.h])

open Tazuna.Ir GrownE G
variable {T : TypeTable} {L : Layout} {t : TermTable}

def CodesIn.hd {a : Ty} {ts : List Ty} (c : CodesIn L (a :: ts) t) : CodeIn L a t := ⟨c.val.1, c.valid.1⟩
def CodesIn.tl {a : Ty} {ts : List Ty} (c : CodesIn L (a :: ts) t) : CodesIn L ts t := ⟨c.val.2, c.valid.2⟩
def CodesIn.cons {a : Ty} {ts : List Ty} (x : CodeIn L a t) (xs : CodesIn L ts t) : CodesIn L (a :: ts) t :=
  ⟨(x.val, xs.val), x.valid, xs.valid⟩
def CodesIn.nil : CodesIn L [] t := ⟨(), trivial⟩

/-- A code in a table that keeps its own. -/
@[inline] def CodeIn.up {a : Ty} {u : TermTable} (c : CodeIn L a t) (h : t.Le u) : CodeIn L a u := ⟨c.val, coded_le L a c.valid h⟩

/-- A function's code at arguments. -/
def CodeIn.app {ps : List Ty} {r : Ty} (f : CodeIn L (.fn ps r) t) (xs : CodesIn L ps t) : GrownE t (CondIn L r) :=
  f.val.run f.valid xs

/-- The code of a function that holds no term. -/
def closed {ps : List Ty} {r : Ty} (f : {u : TermTable} → CodesIn L ps u → GrownE u (CondIn L r)) : CodeIn L (.fn ps r) t :=
  ⟨⟨fun _ => True, fun _ _ => trivial, fun _ xs => f xs⟩, trivial⟩

def placed {F : TermTable → Type} (pl : SpecPlace) (x : GrownE t F) : GrownE t F :=
  x.bind fun _ r => .pure (r.mapError (EncodeGaps.at pl))

/-- A built-in's code at the place the spec names it: a gap its function meets when called names that place. -/
def CodeIn.placed (pl : SpecPlace) : (a : Ty) → CodeIn L a t → CodeIn L a t
  | .fn .., f => ⟨⟨f.val.ok, f.val.keep, fun h xs => Smt.placed pl (f.val.run h xs)⟩, f.valid⟩
  | _, c => c

/-- `c`'s term, or the gap that its type's codes are none. -/
@[inline] def termOf {F : TermTable → Type} {a : Ty} (c : CodeIn L a t) (k : TmIn t (L.sort a) → GrownE t F) : GrownE t F :=
  needs (a.termCoded = true) (.unencodable (.function a)) fun h => k (c.term h)

/-- A code that stands under no condition. -/
def always {r : Ty} (x : Grown t (CodeIn L r)) : GrownE t (CondIn L r) :=
  ofG (x.bind fun _ a => (lit true).bind fun h c => .pure (a.lift h, c))

/-- `always` of a term. -/
def one {r : Ty} (x : Grown t (TmIn · (L.sort r))) (h : r.termCoded = true := by rfl) : GrownE t (CondIn L r) :=
  always (x.bind fun _ a => .pure (.ofTerm h a))

/-- The `k`th variant of `t` at `fs`. -/
def variant (T : TypeTable) (a : Ty) (k : Nat) (fs : ArgsIn t) (hs : L.sort a = .dt (L.dtOf a) := by rfl) : GrownE t (TmIn · (L.sort a)) :=
  look (Found.of L T a) fun F _ => ofG ((ctor F.d k fs).bind fun _ x => .pure (F.termT x hs))

/-- What a function's code gives at each slot: its terms, and the conditions under which they stand. -/
abbrev ResultsIn (s : SmtSort) := In (α := List (Tm s × Tm .bool)) (AllIn (BothIn (@Tm.Valid s) (@Tm.Valid .bool)))

def ResultsIn.terms {s : SmtSort} (R : ResultsIn s t) : TmsIn s t :=
  ⟨R.val.map (·.1), fun _ h => by obtain ⟨_, h', rfl⟩ := List.mem_map.1 h; exact (R.valid _ h').1⟩
def ResultsIn.conds {s : SmtSort} (R : ResultsIn s t) : TmsIn .bool t :=
  ⟨R.val.map (·.2), fun _ h => by obtain ⟨_, h', rfl⟩ := List.mem_map.1 h; exact (R.valid _ h').2⟩

def slotTerms {ps : List Ty} {r : Ty} {ss : List SmtSort} (hss : ps.map L.sort = ss) : {t : TermTable} →
    CodeIn L (.fn ps r) t → (S : List (Slot ss)) → SlotsValid t S → GrownE t (ResultsIn (L.sort r))
  | _, _, [], _ => .pure (.ok ⟨[], fun _ h => nomatch h⟩)
  | _, f, sl :: S, hS =>
    have hS' := slotsValid_cons.1 hS
    needs (termsCoded ps) (.unencodable (.function (.tuple ps))) fun hp =>
    bindE (f.app (.ofItems ps hp ⟨sl.2.cast hss.symm, SlotItems.Valid.cast _ hS'.1.2⟩)) fun h1 v => termOf v.1 fun x =>
    bindE (slotTerms hss (f.up h1) S (hS'.2.le h1)) fun h2 R => .pure (.ok ⟨(x.tm, v.2.tm) :: R.val, fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨x.valid.le h2, v.2.valid.le h2⟩
      · exact R.valid y hy⟩)

/-- What `use` builds of the slots' results, under the condition that every occupied slot's result stands. -/
def overSlots {ps : List Ty} {r o : Ty} {ss : List SmtSort} (hss : ps.map L.sort = ss) (f : CodeIn L (.fn ps r) t) (S : SlotsIn t ss)
    (use : {u : TermTable} → SlotsIn u ss → TmsIn (L.sort r) u → Grown u (TmIn · (L.sort o))) (ho : o.termCoded = true := by rfl) :
    GrownE t (CondIn L o) :=
  bindE (slotTerms hss f S.val S.valid) fun h1 R => ofG ((use (S.lift h1) R.terms).bind fun h2 x =>
    (G.allSlotT (S.lift (h1.trans h2)) (ResultsIn.conds (R.lift h2))).bind fun h3 c => .pure (.ofTerm ho (x.lift h3), c))

/-- Slots with new items: what `N` gives of each one's items and the term beside it. -/
def mapSlotsT {s : SmtSort} {ss ss' : List SmtSort} (N : SlotItems ss → Tm s → SlotItems ss')
    (hN : ∀ {u xs q}, xs.Valid u → q.Valid u → (N xs q).Valid u) (S : SlotsIn t ss) (qs : TmsIn s t) : SlotsIn t ss' :=
  ⟨mapSlots N S.val qs.val, mapSlots_valid (fun _ _ => hN) S.valid qs.valid⟩

/-- The collection of `c` of the slots' results, as `N` places them. -/
def mapOver (T : TypeTable) {ps : List Ty} {r : Ty} {ss : List SmtSort} (hss : ps.map L.sort = ss) (f : CodeIn L (.fn ps r) t)
    (S : SlotsIn t ss) (c : Ty) (item : List Ty) (N : SlotItems ss → Tm (L.sort r) → SlotItems (item.map L.sort))
    (hN : ∀ {u xs q}, xs.Valid u → q.Valid u → (N xs q).Valid u)
    (hs : L.sort c = .dt (L.dtOf c) := by rfl) (hc : c.termCoded = true := by rfl) : GrownE t (CondIn L c) :=
  bindE (slotTerms hss f S.val S.valid) fun h1 R =>
  bindE (G.collOf L T c item (mapSlotsT N hN (S.lift h1) R.terms) hs) fun h2 x =>
  ofG ((G.allSlotT (S.lift (h1.trans h2)) (ResultsIn.conds (R.lift h2))).bind fun h3 g => (G.andT g (x.2.lift h3)).bind fun h4 c =>
    .pure (.ofTerm hc (x.1.lift (h3.trans h4)), c))

/-- The collection `c` of the slots' items, as `N` places them. -/
def viewOver (T : TypeTable) {ss : List SmtSort} (S : SlotsIn t ss) (c : Ty) (item : List Ty)
    (N : SlotItems ss → SlotItems (item.map L.sort)) (hN : ∀ {u xs}, xs.Valid u → (N xs).Valid u)
    (hs : L.sort c = .dt (L.dtOf c) := by rfl) (hc : c.termCoded = true := by rfl) : GrownE t (CondIn L c) :=
  bindE (ofG (G.lit true)) fun h tr =>
  bindE (G.collOf L T c item (mapSlotsT (s := .bool) (fun xs _ => N xs) (fun h _ => hN h) (S.lift h) ⟨S.val.map fun _ => tr.tm, fun _ hq => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq; exact tr.valid⟩) hs) fun _ x => .pure (.ok (.ofTerm hc x.1, x.2))

/-- The bag `b`'s slots, and the datatype of one. -/
@[inline] def onBag {F : TermTable → Type} (T : TypeTable) (a : Ty) (b : TmIn t (L.sort (.bag a)))
    (k : {u : TermTable} → t.Le u → Nat → SlotsIn u [L.sort a] → GrownE u F) : GrownE t F :=
  look (collD L T (.bag a) [a]) fun (_, n, dt) _ => (G.slotsOf (L.dtOf (.bag a)) dt n [L.sort a] b).bind fun h S => k h dt S

/-- The table `x`'s slots, and the datatype of one. -/
@[inline] def onTable {F : TermTable → Type} (T : TypeTable) (k v : Ty) (x : TmIn t (L.sort (.table k v)))
    (g : {u : TermTable} → t.Le u → Nat → SlotsIn u [L.sort k, L.sort v] → GrownE u F) : GrownE t F :=
  look (collD L T (.table k v) [k, v]) fun (_, n, dt) _ =>
    (G.slotsOf (L.dtOf (.table k v)) dt n [L.sort k, L.sort v] x).bind fun h S => g h dt S

/-- `v` where `c` holds, else `err`, which has no gap. -/
def chooseT {r : Ty} (c : TmIn t .bool) (v : CondIn L r t) (err : TmIn t (L.sort r)) (hr : r.termCoded = true := by rfl) : Grown t (CondIn L r) :=
  (G.ite c (v.1.term hr) err).bind fun h1 x => (G.lit true).bind fun h2 tr =>
  (G.ite (c.lift (h1.trans h2)) (v.2.lift (h1.trans h2)) tr).bind fun h3 g => .pure (.ofTerm hr (x.lift (h2.trans h3)), g)

/-- What `use` builds of the results of a function over a bag's items. -/
def bagOver (T : TypeTable) (a r o : Ty)
    (use : Nat → {u : TermTable} → SlotsIn u [L.sort a] → TmsIn (L.sort r) u → Grown u (TmIn · (L.sort o)))
    (xs : CodesIn L [.bag a, .fn [a] r] t) (ho : o.termCoded = true := by rfl) : GrownE t (CondIn L o) :=
  onBag T a (xs.hd.term rfl) fun h dt S => overSlots rfl (xs.tl.hd.up h) S (use dt) ho

/-- What `use` builds of the results of a function over a table's entries. -/
def tableOver (T : TypeTable) (k v r o : Ty)
    (use : Nat → {u : TermTable} → SlotsIn u [L.sort k, L.sort v] → TmsIn (L.sort r) u → Grown u (TmIn · (L.sort o)))
    (xs : CodesIn L [.table k v, .fn [k, v] r] t) (ho : o.termCoded = true := by rfl) : GrownE t (CondIn L o) :=
  onTable T k v (xs.hd.term rfl) fun h dt S => overSlots rfl (xs.tl.hd.up h) S (use dt) ho

/-- The slots of those that `qs` keeps, as the collection of datatype `d`. -/
def keptT {ss : List SmtSort} (d dt : Nat) (S : SlotsIn t ss) (qs : TmsIn .bool t) : Grown t (TmIn · (.dt d)) :=
  (G.filterSlots S.val qs.val S.valid qs.valid).bind fun _ S' => G.slotsTerm d dt S'

/-- The item with the best of the slots' integers, by `lt`; a gap in the order where two share it or none is there. -/
def pickCode (T : TypeTable) (lt : {u : TermTable} → TmIn u .int → TmIn u .int → Grown u (TmIn · .bool)) (a : Ty)
    (b : TmIn t (L.sort (.bag a))) (f : CodeIn L (.fn [a] .int) t) : GrownE t (CondIn L (Ty.result a Ty.pickError)) :=
  onBag T a b fun h0 _ S => bindE (slotTerms (ss := [L.sort a]) rfl (f.up h0) S.val S.valid) fun h1 R =>
  let ks : TmsIn .int _ := R.terms
  bindE (ofG (mapT TmIn.plain ks.val fun h k hk => winsT (S.lift (h1.trans h)) lt ⟨k.id, (ks.valid k hk).le h⟩ (ks.lift h))) fun h2 ws =>
  bindE (orGap (lacks T a) (G.defaultT L T a)) fun h3 dv =>
  bindE (ofG (G.pickT firstT dv S.val (S.valid.le (h1.trans (h2.trans h3))) ws.val (ws.lift h3).valid)) fun h4 x =>
  bindE (variant T (Ty.result a Ty.pickError) 0 (.one x)) fun h5 found =>
  bindE (variant (L := L) T Ty.pickError 1 .nil) fun h6 e1 =>
  bindE (variant T (Ty.result a Ty.pickError) 1 (.one e1)) fun h7 tie =>
  bindE (variant (L := L) T Ty.pickError 0 .nil) fun h8 e0 =>
  bindE (variant T (Ty.result a Ty.pickError) 1 (.one e0)) fun h9 empty =>
  have hS := h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans h9)))))))
  ofG ((G.lit true).bind fun h10 tr =>
    (G.anySlotT (S.lift (hS.trans h10)) (ws.lift (by le_chain))).bind fun h11 best =>
    (G.anySlotT (S.lift (hS.trans (h10.trans h11))) ⟨S.val.map fun _ => tr.tm, fun _ hq => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq; exact tr.valid.le h11⟩).bind fun h12 some =>
    (G.ite some (tie.lift (by le_chain)) (empty.lift (by le_chain))).bind fun h13 none =>
    (G.ite (best.lift (by le_chain)) (found.lift (by le_chain)) none).bind fun h14 r =>
    (G.allSlotT (S.lift (hS.trans (by le_chain))) (ResultsIn.conds (R.lift (by le_chain)))).bind fun h15 c =>
    .pure (.ofTerm rfl (r.lift h15), c))
where
  /-- Whether only `k` itself, of the occupied slots' `ks`, is not beaten by it. -/
  winsT {t : TermTable} {ss : List SmtSort} (S : SlotsIn t ss) (lt : {u : TermTable} → TmIn u .int → TmIn u .int → Grown u (TmIn · .bool))
      (k : TmIn t .int) (ks : TmsIn .int t) : Grown t (TmIn · .bool) :=
    (mapT TmIn.plain ks.val fun h k' hk => (lt (k.lift h) ⟨k'.id, (ks.valid k' hk).le h⟩).bind fun _ c => G.not c).bind fun h1 qs =>
    (G.countT (S.lift h1) qs).bind fun h2 n => (G.int 1).bind fun h3 o => G.eq (n.lift h3) o

/-- An external request's term: its key's variant of the request type at the payload and both closures' environments. -/
def externalT (T : TypeTable) (key : ExternalKey) (payload : TmIn t (L.sort key.payload)) (ens response : ArgsIn t) :
    GrownE t (TmIn · (L.sort (.dsl .request [key.event]))) :=
  look (Found.of L T (.dsl .request [key.event])) fun F _ =>
  look (needLazy (fun _ => lacksKind T key.name.name key.fields) ((L.externalsOf key.event).findIdx? (· == key))) fun k _ =>
  look (tupleD L T key.ensures.keyΓ) fun de _ => look (tupleD L T key.response.Γ) fun da _ =>
  ofG ((ctor de 0 ens).bind fun h1 e => (ctor da 0 (response.lift h1)).bind fun h2 a =>
    (ctor F.d k (.cons (payload.lift (h1.trans h2)) (.cons (e.lift h2) (.one a)))).bind fun _ x =>
    .pure (F.termT x))

/-- A request to the service itself: its key's variant at the payload and the response closure's environment. -/
def ownT (T : TypeTable) (key : OwnKey) (payload : TmIn t (L.sort key.payload)) (response : ArgsIn t) :
    GrownE t (TmIn · (L.sort (.dsl .request [key.event]))) :=
  look (Found.of L T (.dsl .request [key.event])) fun F _ =>
  look (needLazy (fun _ => lacksKind T key.name.name key.fields) ((L.ownsOf key.event).findIdx? (· == key))) fun k _ =>
  look (tupleD L T key.response.Γ) fun da _ =>
  ofG ((ctor da 0 response).bind fun h1 a => (ctor F.d ((L.externalsOf key.event).length + k) (.cons (payload.lift h1) (.one a))).bind fun _ x =>
    .pure (F.termT x))

end Tazuna.Smt
