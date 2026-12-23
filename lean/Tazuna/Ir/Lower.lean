import Tazuna.Ir.Capture
import Tazuna.Ir.Place

/-! Each function a body keeps becomes a definition of its own (`Piece`), after those it keeps itself, and the body names it
by its place among them. -/

namespace Tazuna.Ir.Lower

/-- The place among the pieces of one that captures the first types and has the second for its function's. -/
abbrev Place (_ : List Ty) (_ : Ty) : Type := Nat

structure Piece (W : NodeRef → Prop) (T : TypeTable) (g : Bool) (Gl : Ty → Type) where
  ref : RefIn W
  captured : List Ty
  ty : Ty
  okCaptured : Ty.Ok T g (.tuple captured)
  structureFree : (Ty.tuple captured).isStructureFree T = true
  noFn : (Ty.tuple captured).holdsFn T = false
  body : ExprAt T Gl Place (RefIn W) captured ty
  ok : body.All (Ty.Ok T g)

variable {W : NodeRef → Prop} {T : TypeTable} {g : Bool} {Gl : Ty → Type}

/-- The piece at `i`, before the `n`-th, captures `Γ`, and its function has the type `t`. -/
def At (ps : Array (Piece W T g Gl)) (n : Nat) (Γ : List Ty) (t : Ty) (i : Place Γ t) : Prop :=
  i < n ∧ ∃ p, ps[i]? = some p ∧ p.captured = Γ ∧ p.ty = t

def Within (ps : Array (Piece W T g Gl)) (n : Nat) {Γ : List Ty} {t : Ty} (e : ExprAt T Gl Place (RefIn W) Γ t) : Prop :=
  e.Refs (fun _ _ => True) (At ps n)

/-- Pieces, each naming only pieces before it. -/
structure Pieces (W : NodeRef → Prop) (T : TypeTable) (g : Bool) (Gl : Ty → Type) where
  pieces : Array (Piece W T g Gl)
  ordered : ∀ (k : Nat) (h : k < pieces.size), Within pieces k pieces[k].body

abbrev Pieces.size (a : Pieces W T g Gl) : Nat := a.pieces.size

def Pieces.empty : Pieces W T g Gl := ⟨#[], fun _ h => absurd h (Nat.not_lt_zero _)⟩

structure Pieces.Le (a b : Pieces W T g Gl) : Prop where
  size : a.size ≤ b.size
  get : ∀ (k : Nat) p, a.pieces[k]? = some p → b.pieces[k]? = some p

theorem Pieces.Le.refl (a : Pieces W T g Gl) : a.Le a := ⟨Nat.le_refl _, fun _ _ h => h⟩

theorem Pieces.Le.trans {a b c : Pieces W T g Gl} (h1 : a.Le b) (h2 : b.Le c) : a.Le c :=
  ⟨Nat.le_trans h1.size h2.size, fun k p h => h2.get k p (h1.get k p h)⟩

theorem At.lift {a b : Pieces W T g Gl} (h : a.Le b) {Γ : List Ty} {t : Ty} {i : Place Γ t} (hi : At a.pieces a.size Γ t i) :
    At b.pieces b.size Γ t i :=
  let ⟨hlt, p, hp, e⟩ := hi
  ⟨Nat.lt_of_lt_of_le hlt h.size, p, h.get _ p hp, e⟩

def Pieces.push (a : Pieces W T g Gl) (p : Piece W T g Gl) (h : Within a.pieces a.size p.body) : Pieces W T g Gl where
  pieces := a.pieces.push p
  ordered := fun k hk => by
    have mono {n : Nat} (hn : n ≤ a.size) {Γ : List Ty} {t : Ty} (e : ExprAt T Gl Place (RefIn W) Γ t) (he : Within a.pieces n e) :
        Within (a.pieces.push p) n e :=
      e.refs_mono (fun _ _ h => h) (fun Γ t i ⟨hi, q, hq, e⟩ => ⟨hi, q, by
        rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hn))]; exact hq, e⟩) he
    rw [Array.size_push] at hk
    by_cases hlt : k < a.pieces.size
    · rw [Array.getElem_push_lt hlt]; exact mono (Nat.le_of_lt hlt) _ (a.ordered k hlt)
    · obtain rfl : k = a.pieces.size := by omega
      rw [Array.getElem_push_eq]; exact mono (Nat.le_refl _) _ h

theorem Pieces.le_push (a : Pieces W T g Gl) (p : Piece W T g Gl) (h : Within a.pieces a.size p.body) : a.Le (a.push p h) :=
  ⟨by simp [push, size], fun k q hq => by
    have := (Array.getElem?_eq_some_iff.1 hq).1
    simp only [push]
    rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt this)]; exact hq⟩

/-- A kept function: what adds its pieces to those before them, with its place there. -/
abbrev PieceIndex (W : NodeRef → Prop) (T : TypeTable) (g : Bool) (Gl : Ty → Type) (Γ : List Ty) (t : Ty) : Type :=
  (a : Pieces W T g Gl) → {r : Pieces W T g Gl × Place Γ t // a.Le r.1 ∧ At r.1.pieces r.1.size Γ t r.2}

/-- `F` made after the pieces `a`: more pieces, and an `F` that names them. -/
structure Out (a : Pieces W T g Gl) (F : Type) (Good : Pieces W T g Gl → F → Prop) where
  pieces : Pieces W T g Gl
  le : a.Le pieces
  val : F
  good : Good pieces val



section
variable (a : Pieces W T g Gl) {b : Pieces W T g Gl} (h : a.Le b)
include h

theorem Within.lift {Γ : List Ty} {t : Ty} {e : ExprAt T Gl Place (RefIn W) Γ t} (he : Within a.pieces a.size e) :
    Within b.pieces b.size e := e.refs_mono (fun _ _ h => h) (fun _ _ _ hi => hi.lift h) he

end

mutual
def expr (a : Pieces W T g Gl) {Γ : List Ty} {t : Ty} : (e : ExprAt T Gl (PieceIndex W T g Gl) (RefIn W) Γ t) →
    Out a (ExprAt T Gl Place (RefIn W) Γ t) fun b e' => Within b.pieces b.size e' ∧ (e.Parts (Ty.Ok T g) → e'.Parts (Ty.Ok T g))
  | .int n => ⟨a, .refl a, .int n, trivial, fun h => h⟩
  | .str s => ⟨a, .refl a, .str s, trivial, fun h => h⟩
  | .bool b => ⟨a, .refl a, .bool b, trivial, fun h => h⟩
  | .var v => ⟨a, .refl a, .var v, trivial, fun h => h⟩
  | .global v => ⟨a, .refl a, .global v, trivial, fun h => h⟩
  | .prim p args ok m => ⟨a, .refl a, .prim p args ok m, trivial, fun h => h⟩
  | .ctor v es r => let ⟨b, l, es, u, q⟩ := exprs a es; ⟨b, l, .ctor v es r, u, q⟩
  | .tuple es r => let ⟨b, l, es, u, q⟩ := exprs a es; ⟨b, l, .tuple es r, u, q⟩
  | .field l' k hk e r => let ⟨b, l, e, u, q⟩ := expr a e; ⟨b, l, .field l' k hk e r, u, fun h => ⟨h.1, q h.2⟩⟩
  | .index e k r => let ⟨b, l, e, u, q⟩ := expr a e; ⟨b, l, .index e k r, u, fun h => ⟨h.1, q h.2⟩⟩
  | .lam e => let ⟨b, l, e, u, q⟩ := expr a e; ⟨b, l, .lam e, u, fun h => ⟨h.1, q h.2⟩⟩
  | .not e => let ⟨b, l, e, u, q⟩ := expr a e; ⟨b, l, .not e, u, fun h => ⟨h.1, q h.2⟩⟩
  | .neg e => let ⟨b, l, e, u, q⟩ := expr a e; ⟨b, l, .neg e, u, fun h => ⟨h.1, q h.2⟩⟩
  | .update hfs e p r =>
    let ⟨b, l1, e, u1, q1⟩ := expr a e
    let ⟨c, l2, p, u2, q2⟩ := patch b p
    ⟨c, l1.trans l2, .update hfs e p r, ⟨u1.lift _ l2, u2⟩, fun h => ⟨⟨h.1.1, q1 h.1.2⟩, q2 h.2⟩⟩
  | .call f args =>
    let ⟨b, l1, f, u1, q1⟩ := expr a f
    let ⟨c, l2, args, u2, q2⟩ := exprs b args
    ⟨c, l1.trans l2, .call f args, ⟨u1.lift _ l2, u2⟩, fun h => ⟨⟨h.1.1, q1 h.1.2⟩, q2 h.2⟩⟩
  | .let_ e body =>
    let ⟨b, l1, e, u1, q1⟩ := expr a e
    let ⟨c, l2, body, u2, q2⟩ := expr b body
    ⟨c, l1.trans l2, .let_ e body, ⟨u1.lift _ l2, u2⟩, fun h => ⟨⟨h.1.1, q1 h.1.2⟩, h.2.1, q2 h.2.2⟩⟩
  | .bin op e e' r =>
    let ⟨b, l1, e, u1, q1⟩ := expr a e
    let ⟨c, l2, e', u2, q2⟩ := expr b e'
    ⟨c, l1.trans l2, .bin op e e' r, ⟨u1.lift _ l2, u2⟩, fun h => ⟨⟨h.1.1, q1 h.1.2⟩, h.2.1, q2 h.2.2⟩⟩
  | .case e cs hc r =>
    let ⟨b, l1, e, u1, q1⟩ := expr a e
    let ⟨c, l2, cs, u2, q2⟩ := clauses b cs
    ⟨c, l1.trans l2, .case e cs hc r, ⟨u1.lift _ l2, u2⟩, fun h => ⟨⟨h.1.1, q1 h.1.2⟩, q2 h.2⟩⟩
  | .list es r => let ⟨b, l, es, u, q⟩ := items a es; ⟨b, l, .list es r, u, q⟩
  | .close s env ht =>
    let ⟨(b, i), l1, hi⟩ := s a
    let ⟨c, l2, env, u, q⟩ := exprs b env
    ⟨c, l1.trans l2, .close i env ht, ⟨hi.lift l2, u⟩, q⟩
  | .closeRequest s env hps hr =>
    let ⟨(b, i), l1, hi⟩ := s a
    let ⟨c, l2, env, u, q⟩ := exprs b env
    ⟨c, l1.trans l2, .closeRequest i env hps hr, ⟨hi.lift l2, u⟩, q⟩
def exprs (a : Pieces W T g Gl) {Γ ts : List Ty} : (es : ExprsAt T Gl (PieceIndex W T g Gl) (RefIn W) Γ ts) →
    Out a (ExprsAt T Gl Place (RefIn W) Γ ts) fun b es' =>
      es'.Refs (fun _ _ => True) (At b.pieces b.size) ∧ (es.All (Ty.Ok T g) → es'.All (Ty.Ok T g))
  | .nil => ⟨a, .refl a, .nil, trivial, fun h => h⟩
  | .cons e es =>
    let ⟨b, l1, e, u1, q1⟩ := expr a e
    let ⟨c, l2, es, u2, q2⟩ := exprs b es
    ⟨c, l1.trans l2, .cons e es, ⟨u1.lift _ l2, u2⟩, fun h => ⟨⟨h.1.1, q1 h.1.2⟩, q2 h.2⟩⟩
def items (a : Pieces W T g Gl) {Γ : List Ty} {t : Ty} : (es : ItemsAt T Gl (PieceIndex W T g Gl) (RefIn W) Γ t) →
    Out a (ItemsAt T Gl Place (RefIn W) Γ t) fun b es' =>
      es'.Refs (fun _ _ => True) (At b.pieces b.size) ∧ (es.All (Ty.Ok T g) → es'.All (Ty.Ok T g))
  | .nil => ⟨a, .refl a, .nil, trivial, fun h => h⟩
  | .cons e es =>
    let ⟨b, l1, e, u1, q1⟩ := expr a e
    let ⟨c, l2, es, u2, q2⟩ := items b es
    ⟨c, l1.trans l2, .cons e es, ⟨u1.lift _ l2, u2⟩, fun h => ⟨⟨h.1.1, q1 h.1.2⟩, q2 h.2⟩⟩
def patch (a : Pieces W T g Gl) {Γ ts : List Ty} : (p : PatchAt T Gl (PieceIndex W T g Gl) (RefIn W) Γ ts) →
    Out a (PatchAt T Gl Place (RefIn W) Γ ts) fun b p' =>
      p'.Refs (fun _ _ => True) (At b.pieces b.size) ∧ (p.All (Ty.Ok T g) → p'.All (Ty.Ok T g))
  | .nil => ⟨a, .refl a, .nil, trivial, fun h => h⟩
  | .keep rest => let ⟨b, l, rest, u, q⟩ := patch a rest; ⟨b, l, .keep rest, u, q⟩
  | .set e rest =>
    let ⟨b, l1, e, u1, q1⟩ := expr a e
    let ⟨c, l2, rest, u2, q2⟩ := patch b rest
    ⟨c, l1.trans l2, .set e rest, ⟨u1.lift _ l2, u2⟩, fun h => ⟨⟨h.1.1, q1 h.1.2⟩, q2 h.2⟩⟩
def clauses (a : Pieces W T g Gl) {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : ClausesAt T Gl (PieceIndex W T g Gl) (RefIn W) Γ t r sh ne) →
      Out a (ClausesAt T Gl Place (RefIn W) Γ t r sh ne) fun b cs' =>
        cs'.Refs (fun _ _ => True) (At b.pieces b.size) ∧ (cs.All (Ty.Ok T g) → cs'.All (Ty.Ok T g))
  | .nil => ⟨a, .refl a, .nil, trivial, fun h => h⟩
  | .cons p body rest =>
    let ⟨b, l1, body, u1, q1⟩ := expr a body
    let ⟨c, l2, rest, u2, q2⟩ := clauses b rest
    ⟨c, l1.trans l2, .cons p body rest, ⟨u1.lift _ l2, u2⟩, fun h => ⟨⟨h.1.1, q1 h.1.2⟩, q2 h.2⟩⟩
  | .guarded p e body rest =>
    let ⟨b, l1, e, u1, q1⟩ := expr a e
    let ⟨c, l2, body, u2, q2⟩ := expr b body
    let ⟨d, l3, rest, u3, q3⟩ := clauses c rest
    ⟨d, l1.trans (l2.trans l3), .guarded p e body rest, ⟨u1.lift _ (l2.trans l3), u2.lift _ l3, u3⟩,
      fun h => ⟨⟨h.1.1, q1 h.1.2⟩, ⟨h.2.1.1, q2 h.2.1.2⟩, q3 h.2.2⟩⟩
end

def keep {Γ : List Ty} {t : Ty} (ref : RefIn W) (okΓ : Ty.Ok T g (.tuple Γ))
    (hΓ : (Ty.tuple Γ).isStructureFree T = true) (hF : (Ty.tuple Γ).holdsFn T = false)
    (body : ExprAt T Gl (PieceIndex W T g Gl) (RefIn W) Γ t) (ok : body.All (Ty.Ok T g)) : PieceIndex W T g Gl Γ t := fun a =>
  let ⟨b, l, body, u, q⟩ := expr a body
  let p : Piece W T g Gl := ⟨ref, Γ, t, okΓ, hΓ, hF, body, ok.1, q ok.2⟩
  ⟨(b.push p u, b.size), l.trans (b.le_push p u), by simp [Pieces.push, Pieces.size], p, by simp [Pieces.push], rfl, rfl⟩

end Tazuna.Ir.Lower
