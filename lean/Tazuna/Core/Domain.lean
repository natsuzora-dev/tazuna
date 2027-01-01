import Tazuna.Core.Term

/-! **The meaning of the language, written once.** `Domain V` gives one entry for each form and one
for all the built-ins together; `eval` walks a term once. Running a spec is `V := Val`, asking about
one is `V := Shape`, and neither repeats what a term means. -/

namespace Tazuna.Core

/-- One value for each type of a context. -/
def Env (V : Ty → Type) : List Ty → Type
  | [] => PUnit
  | t :: ts => V t × Env V ts

namespace Env

def lookup {V : Ty → Type} {ctx t} : Var ctx t → Env V ctx → V t
  | .here, e => e.1
  | .there v, e => lookup v e.2

/-- The variables a form binds, in front of the context it was written in. -/
def append {V : Ty → Type} : {bs ctx : List Ty} → Env V bs → Env V ctx → Env V (bs ++ ctx)
  | [], _, _, e => e
  | _ :: _, _, x, e => (x.1, append x.2 e)

/-- The same for the fields an arm of a `case` binds. It walks the fields, so running a `case` does
not build the list of their types first. -/
def appendFields {V : Ty → Type} : (fs : Fields) → {ctx : List Ty} → Env V fs.tys → Env V ctx →
    Env V (fs.tys ++ ctx)
  | .nil, _, _, e => e
  | .cons _ _ r, _, x, e => (x.1, appendFields r x.2 e)

theorem appendFields_eq {V : Ty → Type} : ∀ (fs : Fields) {ctx : List Ty} (x : Env V fs.tys)
    (e : Env V ctx), appendFields fs x e = append x e
  | .nil, _, _, _ => rfl
  | .cons _ _ r, _, x, e => congrArg (Prod.mk x.1) (appendFields_eq r x.2 e)

end Env

/-- The arms of a `case`: for the place of a constructor and its fields, the answer. -/
abbrev Arms (V : Ty → Type) (cs : Ctors) (t : Ty) : Type :=
  (k : Nat) → {fs : Fields} → cs.at? k = some fs → Env V fs.tys → V t

/-- What `V` gives for one function a built-in takes, read at the place it is used in. -/
def Arg.Carrier (Place : Type) (V : Ty → Type) (a : Arg) : Type := Place → Env V a.under → V a.ty

/-- One for each function a built-in takes. -/
def Funs (Place : Type) (V : Ty → Type) : List Arg → Type
  | [] => PUnit
  | a :: as => a.Carrier Place V × Funs Place V as

/-- What it takes to give the language a meaning: one entry for each form, and one for every
built-in. -/
class Domain (V : Ty → Type) where
  /-- Where a term is read. A question counts the quantifiers outside; running has one place. -/
  Place : Type
  int : Int → V .int
  bool : Bool → V .bool
  str : Gleam.Str → V .str
  bi {ins fns out} : Bi ins fns out → Place → Env V ins → Funs Place V fns → V out
  con {name cs fs} (k : Nat) : cs.at? k = some fs → Env V fs.tys → V (.data name cs)
  case {name cs t} : V (.data name cs) → Arms V cs t → V t
  ite {t} : V .bool → (Unit → V t) → (Unit → V t) → V t

mutual

/-- **The meaning of the language.** Only a function a built-in takes is read at another place than
the term it stands in. -/
def eval {V : Ty → Type} [Domain V] {ctx t} : Term ctx t → Domain.Place V → Env V ctx → V t
  | .var v, _, e => Env.lookup v e
  | .int n, _, _ => Domain.int n
  | .bool x, _, _ => Domain.bool x
  | .str s, _, _ => Domain.str s
  | .bi b args fs, p, e => Domain.bi b p (evalArgs args p e) (evalLams fs e)
  | .con k h args, p, e => Domain.con k h (evalArgs args p e)
  | .case scr bs, p, e => Domain.case (eval scr p e) (fun k _ h xs => evalArm bs p e k h xs)
  | .ite c a b, p, e => Domain.ite (eval c p e) (fun _ => eval a p e) (fun _ => eval b p e)
  | .let_ x body, p, e => eval body p (eval x p e, e)

def evalArgs {V : Ty → Type} [Domain V] {ctx ts} :
    Terms ctx ts → Domain.Place V → Env V ctx → Env V ts
  | .nil, _, _ => PUnit.unit
  | .cons x xs, p, e => (eval x p e, evalArgs xs p e)

/-- The arm a constructor's place names. -/
def evalArm {V : Ty → Type} [Domain V] {ctx cs t} :
    Branches ctx cs t → Domain.Place V → Env V ctx → Arms V cs t
  | .cons b _, p, e, 0, _, rfl, xs => eval b p (Env.appendFields _ xs e)
  | .cons _ bs, p, e, k + 1, _, h, xs => evalArm bs p e k h xs

def evalLams {V : Ty → Type} [Domain V] {ctx as} :
    Lams ctx as → Env V ctx → Funs (Domain.Place V) V as
  | .nil, _ => PUnit.unit
  | .cons f fs, e => (fun p xs => eval f p (Env.append xs e), evalLams fs e)

end

end Tazuna.Core
