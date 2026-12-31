import Next.Meaning.Fit

/-! Binders that name what they bind, so that a sample reads like the spec it is. A name bound by one
of these can be used under any others. -/

namespace Tazuna.Questions

open Tazuna.Core

/-- The variables of `ctx` can be used in `c`, which has more in front. -/
class In (ctx c : List Ty) where
  ren : Ren ctx c

instance {ctx : List Ty} : In ctx ctx := ⟨fun v => v⟩
instance {ctx c : List Ty} {u : Ty} [In ctx c] : In ctx (u :: c) := ⟨fun v => .there (In.ren v)⟩

/-- A term that can be used here and under every binder. -/
abbrev V (ctx : List Ty) (t : Ty) : Type := {c : List Ty} → [In ctx c] → Term c t

def up {ctx : List Ty} {t : Ty} (x : Term ctx t) : V ctx t := fun {_} [_] => x.ren In.ren

scoped macro "bound" v:term:max : term => `(fun {_} [i : In _ _] => Term.var (In.ren (self := i) $v))

variable {ctx : List Ty} {a b c t k v : Ty}

/-! ## Functions -/

def fn1 (f : V [a] a → Term [a] t) : Term [a] t := f (bound .here)
def fn2 (f : V [a, b] a → V [a, b] b → Term [a, b] t) : Term [a, b] t := f (bound .here) (bound (.there .here))
def fn3 (f : V [a, b, c] a → V [a, b, c] b → V [a, b, c] c → Term [a, b, c] t) : Term [a, b, c] t :=
  f (bound .here) (bound (.there .here)) (bound (.there (.there .here)))
/-- The tree of an input. -/
def tree {leaf : List Ty → Type} (f : V [a, b, c] a → V [a, b, c] b → V [a, b, c] c → Tree leaf [a, b, c]) :
    Tree leaf [a, b, c] := f (bound .here) (bound (.there .here)) (bound (.there (.there .here)))

/-! ## Choosing: one arm for each constructor, by how many fields it has -/

section

variable {n n1 n2 n3 n4 n5 : Option String} {name : String} {r : Ctors} {x y z w q : Ty}

def on0 (e : Term ctx t) (rest : Branches ctx r t) : Branches ctx (.cons name .nil r) t := .cons e rest
def on1 (e : V (x :: ctx) x → Term (x :: ctx) t) (rest : Branches ctx r t) :
    Branches ctx (.cons name (.cons n1 x .nil) r) t := .cons (e (bound .here)) rest
def on2 (e : V (x :: y :: ctx) x → V (x :: y :: ctx) y → Term (x :: y :: ctx) t) (rest : Branches ctx r t) :
    Branches ctx (.cons name (.cons n1 x (.cons n2 y .nil)) r) t :=
  .cons (e (bound .here) (bound (.there .here))) rest
def on3 (e : V (x :: y :: z :: ctx) x → V (x :: y :: z :: ctx) y → V (x :: y :: z :: ctx) z →
      Term (x :: y :: z :: ctx) t) (rest : Branches ctx r t) :
    Branches ctx (.cons name (.cons n1 x (.cons n2 y (.cons n3 z .nil))) r) t :=
  .cons (e (bound .here) (bound (.there .here)) (bound (.there (.there .here)))) rest
def on4 (e : V (x :: y :: z :: w :: ctx) x → V (x :: y :: z :: w :: ctx) y → V (x :: y :: z :: w :: ctx) z →
      V (x :: y :: z :: w :: ctx) w → Term (x :: y :: z :: w :: ctx) t) (rest : Branches ctx r t) :
    Branches ctx (.cons name (.cons n1 x (.cons n2 y (.cons n3 z (.cons n4 w .nil)))) r) t :=
  .cons (e (bound .here) (bound (.there .here)) (bound (.there (.there .here)))
    (bound (.there (.there (.there .here))))) rest
def on5 (e : V (x :: y :: z :: w :: q :: ctx) x → V (x :: y :: z :: w :: q :: ctx) y →
      V (x :: y :: z :: w :: q :: ctx) z → V (x :: y :: z :: w :: q :: ctx) w →
      V (x :: y :: z :: w :: q :: ctx) q → Term (x :: y :: z :: w :: q :: ctx) t) (rest : Branches ctx r t) :
    Branches ctx (.cons name (.cons n1 x (.cons n2 y (.cons n3 z (.cons n4 w (.cons n5 q .nil))))) r) t :=
  .cons (e (bound .here) (bound (.there .here)) (bound (.there (.there .here)))
    (bound (.there (.there (.there .here)))) (bound (.there (.there (.there (.there .here)))))) rest
/-- Every other constructor. -/
def rest : {r : Ctors} → Term ctx t → Branches ctx r t
  | .nil, _ => .nil
  | .cons _ fs _, e => .cons (e.ren (Ren.skip fs.tys)) (rest e)

variable {leaf : List Ty → Type}

def arm0 (e : Tree leaf ctx) (rest : TreeArms leaf ctx r) : TreeArms leaf ctx (.cons name .nil r) := .cons e rest
def arm1 (e : V (x :: ctx) x → Tree leaf (x :: ctx)) (rest : TreeArms leaf ctx r) :
    TreeArms leaf ctx (.cons name (.cons n1 x .nil) r) := .cons (e (bound .here)) rest
def arm3 (e : V (x :: y :: z :: ctx) x → V (x :: y :: z :: ctx) y → V (x :: y :: z :: ctx) z →
      Tree leaf (x :: y :: z :: ctx)) (rest : TreeArms leaf ctx r) :
    TreeArms leaf ctx (.cons name (.cons n1 x (.cons n2 y (.cons n3 z .nil))) r) :=
  .cons (e (bound .here) (bound (.there .here)) (bound (.there (.there .here)))) rest

end

/-! ## Bags, lists and tables -/

def anyIn (xs : Term ctx (.bag a)) (f : V (a :: ctx) a → Term (a :: ctx) .bool) : Term ctx .bool :=
  Term.anyOf xs (f (bound .here))
def allIn (xs : Term ctx (.bag a)) (f : V (a :: ctx) a → Term (a :: ctx) .bool) : Term ctx .bool :=
  Term.allOf xs (f (bound .here))

def eachIn (xs : Term ctx (.list a)) (f : V (a :: ctx) a → Term (a :: ctx) .bool) : Term ctx .bool :=
  Term.op1 (.listAll a) (Term.args1 xs) (f (bound .here))
def listMap (xs : Term ctx (.list a)) (f : V (a :: ctx) a → Term (a :: ctx) b) : Term ctx (.list b) :=
  Term.op1 (.listMap a b) (Term.args1 xs) (f (bound .here))
def bagMap (xs : Term ctx (.bag a)) (f : V (a :: ctx) a → Term (a :: ctx) b) : Term ctx (.bag b) :=
  Term.op1 (.bagMap a b) (Term.args1 xs) (f (bound .here))
def bagSum (xs : Term ctx (.bag a)) (f : V (a :: ctx) a → Term (a :: ctx) .int) : Term ctx .int :=
  Term.op1 (.bagSum a) (Term.args1 xs) (f (bound .here))
def bagFrom (xs : Term ctx (.list a)) : Term ctx (.bag a) := Term.op (.bagFromList a) (Term.args1 xs)

/-- `let`. -/
def name_ (x : Term ctx a) (f : V (a :: ctx) a → Term (a :: ctx) t) : Term ctx t := .let_ x (f (bound .here))

variable (hk : k.simple = true)

abbrev Row2 (ctx : List Ty) (k v t : Ty) : Type := V (k :: v :: ctx) k → V (k :: v :: ctx) v → Term (k :: v :: ctx) t

def rowsAll (x : Term ctx (.table k v)) (f : Row2 ctx k v .bool) (hk : k.simple = true := by rfl) : Term ctx .bool :=
  Term.op1 (.tableAll k v hk) (Term.args1 x) (f (bound .here) (bound (.there .here)))
def rowsAny (x : Term ctx (.table k v)) (f : Row2 ctx k v .bool) (hk : k.simple = true := by rfl) : Term ctx .bool :=
  Term.op1 (.tableAny k v hk) (Term.args1 x) (f (bound .here) (bound (.there .here)))
def rowsCount (x : Term ctx (.table k v)) (f : Row2 ctx k v .bool) (hk : k.simple = true := by rfl) : Term ctx .int :=
  Term.op1 (.tableCount k v hk) (Term.args1 x) (f (bound .here) (bound (.there .here)))
def rowsMap {w : Ty} (x : Term ctx (.table k v)) (f : Row2 ctx k v w) (hk : k.simple = true := by rfl) :
    Term ctx (.table k w) :=
  Term.op1 (.tableMapValues k v w hk) (Term.args1 x) (f (bound .here) (bound (.there .here)))
def rows0 (hk : k.simple = true := by rfl) : Term ctx (.table k v) := Term.op (.tableNew k v hk) .nil
def rowOf (x : Term ctx (.table k v)) (key : Term ctx k) (hk : k.simple = true := by rfl) : Term ctx (.res v .nil) :=
  Term.op (.tableGet k v hk) (Term.args2 x key)
def rowPut (x : Term ctx (.table k v)) (key : Term ctx k) (val : Term ctx v) (hk : k.simple = true := by rfl) :
    Term ctx (.table k v) := Term.op (.tableInsert k v hk) (Term.args3 x key val)
def rowGone (x : Term ctx (.table k v)) (key : Term ctx k) (hk : k.simple = true := by rfl) : Term ctx (.table k v) :=
  Term.op (.tableDelete k v hk) (Term.args2 x key)
def rowsSize (x : Term ctx (.table k v)) (hk : k.simple = true := by rfl) : Term ctx .int :=
  Term.op (.tableSize k v hk) (Term.args1 x)

/-! ## The rest -/

def yes : Term ctx .bool := .bool true
def no : Term ctx .bool := .bool false
def noError : Term ctx (.res a .nil) := Term.err_ Term.nilV
def after (x y : Term ctx .instant) : Term ctx .bool := Term.op .instantIsAfter (Term.args2 x y)
def earlier (x y : Term ctx .instant) : Term ctx .bool := Term.op .instantIsBefore (Term.args2 x y)
def days (n : Int) : Term ctx .duration := Term.op .durationDays (Term.args1 (.int n))
def newId (label : Gleam.Str) (step : Term ctx .step) : Term ctx .id :=
  Term.op (.newId label) (Term.args1 (Term.field 1 step))
def who {caller what : Ty} (x : Term ctx (.ask caller what)) : Term ctx caller := Term.field 0 x
def what {caller what : Ty} (x : Term ctx (.ask caller what)) : Term ctx what := Term.field 1 x

variable {ts : Topics} {e : Ty}

/-- `tazuna.history` and `tazuna.heard`. -/
def sentOf (own : Term ctx (.ownPast ts e)) : Term ctx (.past ts) := Term.field 0 own
def heardOf (own : Term ctx (.ownPast ts e)) : Term ctx (.past ts) := Term.field 1 own
def eventsOf (own : Term ctx (.ownPast ts e)) : Term ctx (.bag (.timed e)) := Term.field 2 own
/-- Something was sent whose message is so. -/
def said (past : Term ctx (.past ts)) (t : ts.One)
    (so : V (Ty.timed (ts.message t) :: ctx) (ts.message t) → Term (Ty.timed (ts.message t) :: ctx) .bool) :
    Term ctx .bool :=
  Term.anyOf (Term.history past t) (so (fun {_} [i : In _ _] => (Term.message Term.v0).ren i.ren))
def wasSaid (past : Term ctx (.past ts)) (t : ts.One) (m : Term ctx (ts.message t)) : Term ctx .bool :=
  said past t fun x => Term.same x m.wk

/-- A service without one of its rules. -/
def _root_.Tazuna.Core.Service.without (s : Service ts) (rule : String) : Service ts :=
  { s with always := s.always.filter (·.name != rule) }

end Tazuna.Questions
