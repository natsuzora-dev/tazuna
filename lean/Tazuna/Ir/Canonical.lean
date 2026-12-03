import Tazuna.Ir.Core

/-! A canonical text of an elaborated program, which the direct cache keys hash (`Smt.directKey`): two programs give
the same text exactly where they are equal, proofs, the names of declared types' parameters and the names sites carry
of the functions that write them aside, which no term reads (a field's type reads a parameter by its index; a site's
owner tells sites apart and orders nothing a script holds). Elaboration has resolved names, labels, positions and the
source's declaration order away, so an edit that changes no meaning keeps the text, and since the text is the program
the engine runs, nothing the engine reads is left out of it, as Bazel keys an action by the digests of exactly its
inputs.

The text is a sequence of tokens, each followed by a space: a string is its length, a colon and its characters, so no
string reads as a delimiter, and a list is each item after a `,`, then a `.`. A term's type is written only where its
context does not give it (a scrutinee, a let's value, a call's parameters, a field's record, a tuple index's tuple, the
operands of `==` and `!=`, a kept function's captures): reading the text from a definition's type down, every other
term's type follows from its position, so the text determines the program. -/

namespace Tazuna.Ir.Canonical

def atom (s : String) (out : String) : String := out ++ s ++ " "

def str (s : String) (out : String) : String := out ++ s!"{s.length}:{s} "

def list {α : Type} (f : α → String → String) : List α → String → String
  | [], out => atom "." out
  | x :: xs, out => list f xs (f x (atom "," out))

mutual
def ty : Ty → String → String
  | .int, out => atom "int" out
  | .str, out => atom "str" out
  | .bool, out => atom "bool" out
  | .list t, out => ty t (atom "list" out)
  | .tuple ts, out => tys ts (atom "tuple" out)
  | .fn ps r, out => ty r (tys ps (atom "fn" out))
  | .adt i args vs, out => tyss vs (tys args (atom (toString i) (atom "adt" out)))
  | .param k, out => atom (toString k) (atom "param" out)
  | .bag t, out => ty t (atom "bag" out)
  | .table k v, out => ty v (ty k (atom "table" out))
  | .point u, out => atom (reprStr u) (atom "point" out)
  | .span, out => atom "span" out
  | .id, out => atom "id" out
  | .dsl k args, out => tys args (atom (reprStr k) (atom "dsl" out))
def tys : List Ty → String → String
  | [], out => atom "." out
  | t :: ts, out => tys ts (ty t (atom "," out))
def tyss : List (List Ty) → String → String
  | [], out => atom "." out
  | ts :: vs, out => tyss vs (tys ts (atom "," out))
end

def typeDecl (d : TypeDecl) (out : String) : String :=
  let field (f : Field) (out : String) : String :=
    ty f.ty (match f.label with
      | some l => str l (atom "label" out)
      | none => atom "nolabel" out)
  list (fun (v : Variant) out => list field v.fields (str v.name out)) d.variants
    (atom (toString d.params.length) (str d.name out))

def binOp {a b c : Ty} : BinOp a b c → String → String
  | .add, out => atom "+" out
  | .sub, out => atom "-" out
  | .mul, out => atom "*" out
  | .div, out => atom "/" out
  | .mod, out => atom "%" out
  | .lt, out => atom "<" out
  | .le, out => atom "<=" out
  | .gt, out => atom ">" out
  | .ge, out => atom ">=" out
  | .and, out => atom "&&" out
  | .or, out => atom "||" out
  | .concat, out => atom "<>" out
  | @BinOp.eq t _, out => ty t (atom "==" out)
  | @BinOp.ne t _, out => ty t (atom "!=" out)

mutual
def pat {t : Ty} {Δ : List Ty} : Pat t Δ → String → String
  | .wild, out => atom "_" out
  | .bind, out => atom "bind" out
  | .int n, out => atom (toString n) (atom "int" out)
  | .str s, out => str s.1 (atom "str" out)
  | .bool b, out => atom (toString b) (atom "bool" out)
  | .tuple ps, out => pats ps (atom "tuple" out)
  | .ctor v ps, out => pats ps (atom (toString v.val) (atom "ctor" out))
  | .as p, out => pat p (atom "as" out)
def pats {ts Δ : List Ty} : Pats ts Δ → String → String
  | .nil, out => atom "." out
  | .cons p ps, out => pats ps (pat p (atom "," out))
end

/-- A kept function's site by its ordinal alone: the site's owner is the definition whose body writes it, which the
text's position already says, so renaming that function keeps the text. -/
def siteId (s : SiteId) (out : String) : String := atom (toString s.ordinal) out

section
variable {G : List Ty}

mutual
def expr {Γ : List Ty} {t : Ty} : Expr G Γ t → String → String
  | .int n, out => atom (toString n) (atom "int" out)
  | .str s, out => str s.1 (atom "str" out)
  | .bool b, out => atom (toString b) (atom "bool" out)
  | .var v, out => atom (toString v.idx) (atom "var" out)
  | .global v, out => atom (toString v.idx) (atom "global" out)
  | .ctor v es, out => exprs es (atom (toString v.val) (atom "ctor" out))
  | @ExprAt.field _ _ _ i args vs _ label k _ e, out =>
    expr e (ty (.adt i args vs) (atom (toString k) (str label (atom "field" out))))
  | @ExprAt.index _ _ _ ts e k, out => expr e (atom (toString k.val) (ty (.tuple ts) (atom "index" out)))
  | .update e p, out => patch p (expr e (atom "update" out))
  | @ExprAt.call _ _ _ ps _ f args, out => exprs args (expr f (tys ps (atom "call" out)))
  | .lam body, out => expr body (atom "lam" out)
  | @ExprAt.let_ _ _ _ t' _ e body, out => expr body (expr e (ty t' (atom "let" out)))
  | @ExprAt.case _ _ _ t' _ _ e cs _, out => clauses cs (expr e (ty t' (atom "case" out)))
  | .list items, out => itemsText items (atom "list" out)
  | .tuple es, out => exprs es (atom "tuple" out)
  | .bin op l r, out => expr r (expr l (binOp op (atom "bin" out)))
  | .not e, out => expr e (atom "not" out)
  | .neg e, out => expr e (atom "neg" out)
  | .prim p args _, out => tys args (atom (reprStr p) (atom "prim" out))
  | @ExprAt.close _ _ _ Γ' _ site env _ _ _ body, out =>
    expr body (exprs env (tys Γ' (siteId site (atom "close" out))))
  | @ExprAt.closeEffect _ _ _ Γ' _ _ site env _ _ _ _ body, out =>
    expr body (exprs env (tys Γ' (siteId site (atom "closeEffect" out))))
def exprs {Γ ts : List Ty} : Exprs G Γ ts → String → String
  | .nil, out => atom "." out
  | .cons e es, out => exprs es (expr e (atom "," out))
def itemsText {Γ : List Ty} {t : Ty} : Items G Γ t → String → String
  | .nil, out => atom "." out
  | .cons e es, out => itemsText es (expr e (atom "," out))
def patch {Γ ts : List Ty} : Patch G Γ ts → String → String
  | .nil, out => atom "." out
  | .keep rest, out => patch rest (atom "keep" out)
  | .set e rest, out => patch rest (expr e (atom "set" out))
def clauses {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses G Γ t r sh ne → String → String
  | .nil, out => atom "." out
  | .cons p body rest, out => clauses rest (expr body (pat p (atom "clause" out)))
  | .guarded p g body rest, out => clauses rest (expr body (expr g (pat p (atom "guarded" out))))
end

end

def defs : {G : List Ty} → Defs G → String → String
  | [], .nil, out => out
  | _ :: _, .snoc ds t body, out => expr body (ty t (atom "def" (defs ds out)))

end Tazuna.Ir.Canonical

namespace Tazuna.Ir

/-- The program's canonical text (`Canonical`): its type table, its definitions and its root. -/
def Program.canonical {r : Ty} (p : Program r) : String :=
  Canonical.atom (toString p.root.idx) (Canonical.ty r
    (Canonical.atom "root" (Canonical.defs p.defs (Canonical.list Canonical.typeDecl p.types ""))))

end Tazuna.Ir
