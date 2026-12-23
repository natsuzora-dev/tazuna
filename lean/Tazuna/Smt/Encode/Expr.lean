import Tazuna.Smt.Encode.PrimCode

/-! The expression encoder. -/

namespace Tazuna.Smt

open Tazuna.Ir BuildE G
variable {T : Program} {L : Layout} {t : TermTable}

/-- What follows two builds, where neither meets a gap; the second is built whether or not the first meets one, so every
gap of the two is reported. -/
@[inline] def bothE {F G H : TermTable → Type} (x : BuildE t F) (y : {u : TermTable} → t.Le u → BuildE u G)
    (k : {u v : TermTable} → t.Le u → F u → u.Le v → G v → BuildE v H) : BuildE t H :=
  x.bind fun h a => (y h).bind fun h' b => match a, b with
    | .ok a, .ok b => k h a h' b
    | .error e, .ok _ => .pure (.error e)
    | .ok _, .error e => .pure (.error e)
    | .error e1, .error e2 => .pure (.error ⟨e1.first, e1.rest ++ e2.toList⟩)

/-- What a table of codes holds for a definition: a global's code with its condition, or its gaps. A site's code is made
where it is run, from the codes of what it captured. -/
@[reducible] def entryCoded (L : Layout) : Signature → Coded
  | .global _ a => ⟨Except EncodeGaps ((coded L a).Code × Tm .bool), fun X e =>
      ∀ r, e = .ok r → (coded L a).Valid X r.1 ∧ r.2.Valid X⟩
  | .site .. => plain Unit

/-- The first `n` definitions' codes, each at its definition's place. -/
structure GlobalCodes (L : Layout) (T : Signatures) (n : Nat) where
  entries : Vector ((s : Signature) × (entryCoded L s).Code) n
  signature : ∀ (i : Nat) (h : i < n), T.signatures[i]? = some entries[i].1

def GlobalCodes.Valid {L : Layout} {T : Signatures} {n : Nat} (X : TermTable) (gs : GlobalCodes L T n) : Prop :=
  ∀ (i : Nat) (h : i < n), (entryCoded L gs.entries[i].1).Valid X gs.entries[i].2

abbrev GlobalsIn (L : Layout) (T : Signatures) (n : Nat) (t : TermTable) := In (GlobalCodes.Valid (L := L) (T := T) (n := n)) t

theorem entryCoded_le (L : Layout) {X X' : TermTable} (hle : X.Le X') : (s : Signature) → {c : (entryCoded L s).Code} →
    (entryCoded L s).Valid X c → (entryCoded L s).Valid X' c
  | .global _ a, _, h => fun r e => ⟨coded_le L a (h r e).1 hle, (h r e).2.le hle⟩
  | .site .., _, _ => trivial

instance {n : Nat} : Stays (GlobalCodes.Valid (L := L) (T := T.toSignatures) (n := n)) :=
  ⟨fun h hle i hi => entryCoded_le L hle _ (h i hi)⟩

section
variable {T : Signatures} {n m : Nat}

def GlobalCodes.entry (gs : GlobalCodes L T n) {s : Signature} (h : T.At m s) (hn : h.place < n) : (entryCoded L s).Code :=
  cast (congrArg (fun s => (entryCoded L s).Code) (Option.some.inj ((gs.signature _ hn).symm.trans h.getElem?_place)))
    gs.entries[h.place].2

theorem GlobalCodes.valid_entry {X : TermTable} {gs : GlobalCodes L T n} (hv : gs.Valid X) {s : Signature} (h : T.At m s)
    (hn : h.place < n) : (entryCoded L s).Valid X (gs.entry h hn) := by
  have key : ∀ (e : (s : Signature) × (entryCoded L s).Code) (hs : e.1 = s), (entryCoded L e.1).Valid X e.2 →
      (entryCoded L s).Valid X (cast (congrArg (fun s => (entryCoded L s).Code) hs) e.2) := by
    rintro ⟨_, c⟩ rfl hc; exact hc
  exact key _ (Option.some.inj ((gs.signature _ hn).symm.trans h.getElem?_place)) (hv _ hn)

def globalCode {a : Ty} (g : T.GlobalBelow m a) (hn : g.found.place < n) (gs : GlobalsIn L T n t) : Except EncodeGaps (CondIn L a t) :=
  match h : gs.val.entry g.found hn with
  | .ok r => .ok (⟨r.1, (GlobalCodes.valid_entry gs.valid g.found hn r h).1⟩, ⟨r.2.id, (GlobalCodes.valid_entry gs.valid g.found hn r h).2⟩)
  | .error e => .error e

end

/-- Equality's code; the terms compared may stand for functions, a gap. -/
def eqCode (T : TypeTable) (a : Ty) (x y : CodeIn L a t) : BuildE t (TmIn · .bool) :=
  bindE (G.eqFn L T a) fun h eq => termOf (x.up h) fun x => termOf (y.up h) fun y => ofG (eq.app (x, y))

def encodeBin {a b c : Ty} : BinOp T a b c → CodeIn L a t → CodeIn L b t → BuildE t (CodeIn L c)
  | .add, x, y => int2 add x y
  | .sub, x, y => int2 sub x y
  | .mul, x, y => int2 G.mul x y
  | .div, x, y => int2 G.tdivT x y
  | .mod, x, y => int2 G.tmodT x y
  | .lt, x, y => int2 lt x y
  | .le, x, y => int2 G.le x y
  | .gt, x, y => int2 lt y x
  | .ge, x, y => int2 G.le y x
  | .and, x, y => ofG ((G.and (x.term rfl) (y.term rfl)).bind fun _ r => .pure (.ofTerm rfl r))
  | .or, x, y => ofG ((G.or (x.term rfl) (y.term rfl)).bind fun _ r => .pure (.ofTerm rfl r))
  | .concat, x, y => ofG ((G.cat (x.term rfl) (y.term rfl)).bind fun _ r => .pure (.ofTerm rfl r))
  | @BinOp.eq _ a _, x, y => bindE (eqCode T a x y) fun _ r => .pure (.ok (.ofTerm rfl r))
  | @BinOp.ne _ a _, x, y => bindE (eqCode T a x y) fun _ r => ofG ((G.not r).bind fun _ r => .pure (.ofTerm rfl r))
where
  int2 {r : Ty} (op : TmIn t .int → TmIn t .int → Build t (TmIn · (L.sort r))) (x y : CodeIn L .int t) (h : r.termCoded = true := by rfl) :
      BuildE t (CodeIn L r) := ofG ((op (x.term rfl) (y.term rfl)).bind fun _ z => .pure (.ofTerm h z))

/-- Codes of a list literal's items. -/
abbrev ItemCodes (L : Layout) (a : Ty) (t : TermTable) := In (AllIn (coded L a).Valid) t

/-- The items' terms. -/
def itemTerms {a : Ty} (xs : ItemCodes L a t) (h : ∀ x ∈ xs.val, a.termCoded = true) : TmsIn (L.sort a) t :=
  ⟨xs.val.pmap (fun c (hc : (coded L a).Valid t c ∧ a.termCoded = true) => (CodeIn.term hc.2 ⟨c, hc.1⟩).tm) fun c hc => ⟨xs.valid c hc, h c hc⟩, fun y hy => by
    obtain ⟨c, hc, rfl⟩ := List.mem_pmap.1 hy; exact TmIn.valid _⟩

/-- What a list of clauses builds: a code and its condition, none only where there is no clause. -/
abbrev ArmsIn (L : Layout) (r : Ty) (ne : Bool) (t : TermTable) := { o : Option (CondIn L r t) // ne = true → o.isSome }

section
variable {k n : Nat} (hk : k ≤ n)

mutual
/-- The expression's code from its variables' codes, and the condition under which it stands for its value. -/
def encode {Γ : List Ty} {a : Ty} {t : TermTable} : Expr T k Γ a → GlobalsIn L T n t → CodesIn L Γ t → BuildE t (CondIn L a)
  | .int n, _, _ => one (G.int n)
  | .str s, _, _ => one (G.str s)
  | .bool b, _, _ => one (G.lit b)
  | .var v, _, σ => always (.pure (lookupVar v σ))
  | .global v, gs, _ => .pure (globalCode v (Nat.lt_of_lt_of_le v.2.place_lt hk) gs)
  | @ExprAt.ctor _ _ _ _ _ i args v es pl, gs, σ => placed pl <|
    bindE (encodes es gs σ) fun _ r =>
    let tys := ((TypeDecl.altsAt T i args).get v).tys
    needs (termsCoded tys) (.unencodable (.function (.tuple tys))) fun hc =>
    bindE (variant T (.adt i args) v.val (r.1.terms tys hc)) fun h2 x => .pure (.ok (.ofTerm rfl x, r.2.lift h2))
  | @ExprAt.field _ _ _ _ _ i args ft _ j _ e pl, gs, σ => placed pl <|
    bindE (encode e gs σ) fun _ r => look (Found.of L T (.adt i args)) fun F _ =>
    bindE (ofG (G.fieldT F.d j (F.viewT (r.1.term rfl)) 0 ((TypeDecl.altsAt T i args).length - 1))) fun h2 x =>
    needs (ft.termCoded = true) (.unencodable (.function ft)) fun hc => .pure (.ok (.ofTerm hc x, r.2.lift h2))
  | @ExprAt.index _ _ _ _ _ ts e j pl, gs, σ => placed pl <|
    bindE (encode e gs σ) fun _ r => look (Found.of L T (.tuple ts)) fun F _ =>
    bindE (ofG (G.sel F.d 0 j.val (F.viewT (r.1.term rfl)))) fun h2 x =>
    needs ((ts.get j).termCoded = true) (.unencodable (.function (ts.get j))) fun hc => .pure (.ok (.ofTerm hc x, r.2.lift h2))
  | @ExprAt.update _ _ _ _ _ i args _ _ e p pl, gs, σ => placed pl <|
    bindE (encode e gs σ) fun h1 r => look (Found.of L T (.adt i args)) fun F _ =>
    bindE (encodePatch p (gs.lift h1) (σ.lift h1) F.d (F.viewT (r.1.term rfl)) 0) fun h2 p =>
    ofG ((G.ctor F.d 0 p.1).bind fun h3 x => (G.andT (r.2.lift (by le_chain)) (p.2.lift h3)).bind fun h4 c =>
      .pure (.ofTerm rfl (F.termT (x.lift h4)), c))
  | .call f args, gs, σ => bothE (encode f gs σ) (fun h => encodes args (gs.lift h) (σ.lift h)) fun _ f h2 xs =>
    bindE ((f.1.up h2).app xs.1) fun h3 r => ofG ((G.andT (xs.2.lift h3) r.2).bind fun h4 c =>
      (G.andT (f.2.lift (by le_chain)) c).bind fun h5 c => .pure (r.1.up (by le_chain), c))
  | .lam body, gs, σ => ofG ((G.lit true).bind fun h c =>
    .pure (⟨⟨t.Le, .trans, fun hw xs => encode body (gs.lift hw) (CodesIn.append xs (σ.lift hw))⟩, h⟩, c))
  | .let_ e body, gs, σ => bindE (encode e gs σ) fun h1 x =>
    bindE (encode body (gs.lift h1) (.cons x.1 (σ.lift h1))) fun h2 r => ofG ((G.andT (x.2.lift h2) r.2).bind fun h3 c => .pure (r.1.up h3, c))
  | .case e cs _ pl, gs, σ => placed pl <| bindE (encode e gs σ) fun h1 x =>
    bindE (encodeClauses cs (gs.lift h1) (σ.lift h1) x.1) fun h2 r =>
    let r := r.val.get (r.property rfl)
    ofG ((G.andT (x.2.lift h2) r.2).bind fun h3 c => .pure (r.1.up h3, c))
  | @ExprAt.list _ _ _ _ _ a items pl, gs, σ => placed pl <| bindE (encodeItems items gs σ) fun _ xs =>
    needs (∀ x ∈ xs.1.val, a.termCoded = true) (.unencodable (.function a)) fun hc =>
    bindE (G.listOf L T a (itemTerms xs.1 hc)) fun h2 r => ofG ((G.andT (xs.2.lift h2) r.2).bind fun h3 c => .pure (.ofTerm rfl (r.1.lift h3), c))
  | @ExprAt.tuple _ _ _ _ _ ts es pl, gs, σ => placed pl <| bindE (encodes es gs σ) fun _ r =>
    needs (termsCoded ts) (.unencodable (.function (.tuple ts))) fun hc =>
    bindE (variant T (.tuple ts) 0 (r.1.terms ts hc)) fun h2 x => .pure (.ok (.ofTerm rfl x, r.2.lift h2))
  | .bin op l r pl, gs, σ => placed pl <| bothE (encode l gs σ) (fun h => encode r (gs.lift h) (σ.lift h)) fun _ x h2 y =>
    bindE (encodeBin op (x.1.up h2) y.1) fun h3 r => ofG ((G.andT (x.2.lift (by le_chain)) (y.2.lift h3)).bind fun h4 c => .pure (r.up h4, c))
  | .not e, gs, σ => bindE (encode e gs σ) fun _ x => ofG ((G.not (x.1.term rfl)).bind fun h2 r => .pure (.ofTerm rfl r, x.2.lift h2))
  | .neg e, gs, σ => bindE (encode e gs σ) fun _ x => ofG ((G.int 0).bind fun h2 z => (G.sub z ((x.1.term rfl : TmIn _ .int).lift h2)).bind fun h3 r =>
      .pure (.ofTerm rfl r, x.2.lift (by le_chain)))
  | .prim p args h pl, _, _ => placed pl.ref <| look (primCode L p pl.lit args h) fun s _ => always (.pure (s.placed pl.ref _))
  | .close (Γ' := Γ') site env _, gs, σ => placed (T.code.site site).ref <| bindE (encodes env gs σ) fun _ r =>
    needs (termsCoded Γ') (.unencodable (.function (.tuple Γ'))) fun hc =>
    let ts := r.1.terms Γ' hc
    .pure (.ok (⟨(⟨⟨site.1, Γ'⟩, ts.val⟩ : ClosureCode), ts.valid⟩, r.2))
  | .closeRequest site .., _, _ => .pure (.error (EncodeGap.unencodable .requestClosure (some (T.code.site site).ref)))
def encodes {Γ : List Ty} {ts : List Ty} {t : TermTable} : Exprs T k Γ ts → GlobalsIn L T n t → CodesIn L Γ t →
    BuildE t fun u => CodesIn L ts u × TmIn u .bool
  | .nil, _, _ => ofG ((G.lit true).bind fun _ c => .pure (.nil, c))
  | .cons e es, gs, σ => bothE (encode e gs σ) (fun h => encodes es (gs.lift h) (σ.lift h)) fun _ x h2 xs =>
    ofG ((G.andT (x.2.lift h2) xs.2).bind fun h3 c => .pure (.cons (x.1.up (by le_chain)) (xs.1.lift h3), c))
def encodeItems {Γ : List Ty} {a : Ty} {t : TermTable} : Items T k Γ a → GlobalsIn L T n t → CodesIn L Γ t →
    BuildE t fun u => ItemCodes L a u × TmIn u .bool
  | .nil, _, _ => ofG ((G.lit true).bind fun _ c => .pure (⟨[], fun _ h => nomatch h⟩, c))
  | .cons e es, gs, σ => bothE (encode e gs σ) (fun h => encodeItems es (gs.lift h) (σ.lift h)) fun _ x h2 xs =>
    ofG ((G.andT (x.2.lift h2) xs.2).bind fun h3 c =>
      .pure (⟨x.1.val :: xs.1.val, List.forall_mem_cons.2 ⟨(x.1.up (by le_chain)).valid, fun y hy => coded_le L a (xs.1.valid y hy) h3⟩⟩, c))
def encodePatch {Γ : List Ty} {ts : List Ty} {t : TermTable} : Patch T k Γ ts → GlobalsIn L T n t → CodesIn L Γ t →
    (d : Nat) → TmIn t (.dt d) → Nat →
    BuildE t fun u => ArgsIn u × TmIn u .bool
  | .nil, _, _, _, _, _ => ofG ((G.lit true).bind fun _ c => .pure (.nil, c))
  | @PatchAt.keep _ _ _ _ _ a _ rest, gs, σ, d, x, j => bindE (encodePatch rest gs σ d x (j + 1)) fun h1 r =>
    ofG ((G.sel (s := L.sort a) d 0 j (x.lift h1)).bind fun h2 y => .pure (.cons y (r.1.lift h2), r.2.lift h2))
  | @PatchAt.set _ _ _ _ _ a _ e rest, gs, σ, d, x, j =>
    bothE (F := fun u => TmIn u (L.sort a) × TmIn u .bool) (bindE (encode e gs σ) fun _ r => termOf r.1 fun y => .pure (.ok (y, r.2)))
      (fun h => encodePatch rest (gs.lift h) (σ.lift h) d (x.lift h) (j + 1)) fun _ y h2 r =>
    ofG ((G.andT (y.2.lift h2) r.2).bind fun h3 c => .pure (.cons (y.1.lift (by le_chain)) (r.1.lift h3), c))
def encodeClauses {Γ : List Ty} {a r : Ty} {sh : List Shape} {ne : Bool} {t : TermTable} : Clauses T k Γ a r sh ne →
    GlobalsIn L T n t → CodesIn L Γ t →
    CodeIn L a t → BuildE t (ArmsIn L r ne)
  | .nil, _, _, _ => .pure (.ok ⟨none, nofun⟩)
  | .cons p body rest, gs, σ, s =>
    bothE (F := fun u => TmIn u .bool × CondIn L r u)
      (bindE (encodePat L p s) fun h1 m => bindE (encode body (gs.lift h1) (m.2.append (σ.lift h1))) fun h2 b => .pure (.ok (m.1.lift h2, b)))
      (fun h => encodeClauses rest (gs.lift h) (σ.lift h) (s.up h)) fun _ (m, b) h2 o =>
    match o with
    | ⟨none, _⟩ => .pure (.ok ⟨some (b.1.up h2, b.2.lift h2), fun _ => rfl⟩)
    | ⟨some o, _⟩ => needs (r.termCoded = true) (.unencodable (.function r)) fun hr =>
      ofG ((G.ite (m.lift h2) ((b.1.up h2).term hr) (o.1.term hr)).bind fun h3 v => (G.ite (m.lift (by le_chain)) (b.2.lift (by le_chain)) (o.2.lift h3)).bind fun h4 c =>
        .pure ⟨some (.ofTerm hr (v.lift h4), c), fun _ => rfl⟩)
  | .guarded p g body rest, gs, σ, s =>
    bothE (F := fun u => TmIn u .bool × CondIn L .bool u × CondIn L r u)
      (bindE (encodePat L p s) fun h1 m => bothE (encode g (gs.lift h1) (m.2.append (σ.lift h1)))
        (fun h => encode body (gs.lift (by le_chain)) ((m.2.append (σ.lift h1)).lift h)) fun h2 g h3 b =>
          .pure (.ok (m.1.lift (by le_chain), (g.1.up h3, g.2.lift h3), b)))
      (fun h => encodeClauses rest (gs.lift h) (σ.lift h) (s.up h)) fun _ (m, g, b) h2 o =>
    match o with
    | ⟨none, _⟩ => ofG ((G.andT (g.2.lift h2) (b.2.lift h2)).bind fun h3 c => .pure ⟨some (b.1.up (by le_chain), c), fun _ => rfl⟩)
    | ⟨some o, _⟩ => needs (r.termCoded = true) (.unencodable (.function r)) fun hr =>
      let vg : TmIn _ .bool := g.1.term rfl
      ofG ((G.and (m.lift h2) (vg.lift h2)).bind fun h3 mg =>
        (G.ite mg ((b.1.up (by le_chain)).term hr) ((o.1.up h3).term hr)).bind fun h4 v =>
        have h := h2.trans (h3.trans h4)
        (G.ite (vg.lift h) (b.2.lift h) (o.2.lift (by le_chain))).bind fun h5 i => (G.andT (g.2.lift (by le_chain)) i).bind fun h6 j =>
        (G.ite (m.lift (by le_chain)) j (o.2.lift (by le_chain))).bind fun h7 c =>
        .pure ⟨some (.ofTerm hr (v.lift (by le_chain)), c), fun _ => rfl⟩)
end
end
end Tazuna.Smt
