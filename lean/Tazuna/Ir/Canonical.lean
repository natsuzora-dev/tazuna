import Tazuna.Ir.Core

namespace Tazuna.Ir.Canonical

variable {T : List TypeDecl}

def atom (s : String) (out : String) : String := out ++ s ++ " "

def str (s : String) (out : String) : String := out ++ s!"{s.length}:{s} "

def ty (ks : Array DeclKey) (t : Ty) (out : String) : String := TypeText.render (TypeText.words ks t) out

def tys (ks : Array DeclKey) (ts : List Ty) (out : String) : String := TypeText.render (TypeText.wordsAll ks ts) out

def binOp (ks : Array DeclKey) {T : List TypeDecl} {a b c : Ty} : BinOp T a b c → String → String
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
  | @BinOp.eq _ t _, out => ty ks t (atom "==" out)
  | @BinOp.ne _ t _, out => ty ks t (atom "!=" out)

mutual
def pat {t : Ty} {Δ : List Ty} : Pat T t Δ → String → String
  | .wild, out => atom "_" out
  | .bind, out => atom "bind" out
  | .int n, out => atom (toString n) (atom "int" out)
  | .str s, out => str s.1 (atom "str" out)
  | .bool b, out => atom (toString b) (atom "bool" out)
  | .tuple ps, out => pats ps (atom "tuple" out)
  | .ctor v ps, out => pats ps (atom (toString v.val) (atom "ctor" out))
  | .as p, out => pat p (atom "as" out)
def pats {ts Δ : List Ty} : Pats T ts Δ → String → String
  | .nil, out => atom "." out
  | .cons p ps, out => pats ps (pat p (atom "," out))
end

def siteId (s : SiteId) (out : String) : String := atom (toString s.ordinal) out

end Tazuna.Ir.Canonical

