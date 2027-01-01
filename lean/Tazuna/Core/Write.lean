import Tazuna.Core.Term

/-! Renaming and substitution, so that a helper a spec writes once can stand under any binder, and
short ways of writing the terms a spec is made of. Nothing here adds to the language: each is a term
of the forms above. -/

namespace Tazuna.Core

/-- The place of the `k`-th of a list of types, in front of a context. -/
def Var.ofIndex {ctx : List Ty} {t : Ty} :
    (ts : List Ty) → (k : Nat) → ts[k]? = some t → Var (ts ++ ctx) t
  | _ :: _, 0, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; exact .here
  | _ :: ts, n + 1, h => by
      simp only [List.getElem?_cons_succ] at h
      exact .there (Var.ofIndex (ctx := ctx) ts n h)

/-! ## Renaming -/

def Ren (ctx ctx' : List Ty) : Type := {t : Ty} → Var ctx t → Var ctx' t

@[inline] def Ren.lift {ctx ctx'} (r : Ren ctx ctx') {u : Ty} : Ren (u :: ctx) (u :: ctx') :=
  fun v => match v with
    | .here => .here
    | .there v => .there (r v)

/-- Under these binders, where `to` is the context that comes out. A variable holds its context, so whoever renames many
makes it once. -/
def Ren.under {ctx ctx' : List Ty} {t : Ty} (r : Ren ctx ctx') :
    (bs to : List Ty) → bs ++ ctx' = to → Var (bs ++ ctx) t → Var to t
  | [], _, h, v => h ▸ r v
  | _ :: _, u :: to, h, .here => (List.cons.inj h).1 ▸ (.here : Var (u :: to) u)
  | _ :: bs, _ :: to, h, .there v => .there (r.under bs to (List.cons.inj h).2 v)

@[inline] def Ren.lifts {ctx ctx'} (bs : List Ty) (r : Ren ctx ctx') : Ren (bs ++ ctx) (bs ++ ctx') :=
  let to := bs ++ ctx'
  fun v => r.under bs to rfl v

mutual

def Term.ren : {ctx ctx' : List Ty} → {t : Ty} → Ren ctx ctx' → Term ctx t → Term ctx' t
  | _, _, _, r, .var v => .var (r v)
  | _, _, _, _, .int n => .int n
  | _, _, _, _, .bool x => .bool x
  | _, _, _, _, .str s => .str s
  | _, _, _, r, .bi b args fs => .bi b (Terms.ren r args) (Lams.ren r fs)
  | _, _, _, r, .con k h args => .con k h (Terms.ren r args)
  | _, _, _, r, .case scr bs => .case (Term.ren r scr) (Branches.ren r bs)
  | _, _, _, r, .ite c a b => .ite (Term.ren r c) (Term.ren r a) (Term.ren r b)
  | _, _, _, r, .let_ x b => .let_ (Term.ren r x) (Term.ren (Ren.lift r) b)

def Terms.ren : {ctx ctx' : List Ty} → {ts : List Ty} → Ren ctx ctx' → Terms ctx ts → Terms ctx' ts
  | _, _, _, _, .nil => .nil
  | _, _, _, r, .cons x xs => .cons (Term.ren r x) (Terms.ren r xs)

def Branches.ren : {ctx ctx' : List Ty} → {cs : Ctors} → {t : Ty} → Ren ctx ctx' →
    Branches ctx cs t → Branches ctx' cs t
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, r, .cons (fs := fs) b bs =>
      .cons (Term.ren (Ren.lifts fs.tys r) b) (Branches.ren r bs)

def Lams.ren : {ctx ctx' : List Ty} → {as : List Arg} → Ren ctx ctx' → Lams ctx as → Lams ctx' as
  | _, _, _, _, .nil => .nil
  | _, _, _, r, .cons (a := a) f fs => .cons (Term.ren (Ren.lifts a.under r) f) (Lams.ren r fs)

end

/-- One more binding in front of the context. -/
def Term.wk {ctx t u} (x : Term ctx t) : Term (u :: ctx) t := Term.ren (fun v => .there v) x

def Term.wk2 {ctx t u w} (x : Term ctx t) : Term (u :: w :: ctx) t := x.wk.wk
def Term.wk3 {ctx t u w y} (x : Term ctx t) : Term (u :: w :: y :: ctx) t := x.wk.wk.wk

/-! ## Putting a term in for a variable -/

def Sub (ctx ctx' : List Ty) : Type := {t : Ty} → Var ctx t → Term ctx' t

def Sub.lift {ctx ctx'} (σ : Sub ctx ctx') {u : Ty} : Sub (u :: ctx) (u :: ctx') :=
  fun v => match v with
    | .here => .var .here
    | .there v => Term.wk (σ v)

def Sub.lifts {ctx ctx'} : (bs : List Ty) → Sub ctx ctx' → Sub (bs ++ ctx) (bs ++ ctx')
  | [], σ => σ
  | _ :: bs, σ => Sub.lift (Sub.lifts bs σ)

mutual

def Term.sub : {ctx ctx' : List Ty} → {t : Ty} → Sub ctx ctx' → Term ctx t → Term ctx' t
  | _, _, _, σ, .var v => σ v
  | _, _, _, _, .int n => .int n
  | _, _, _, _, .bool x => .bool x
  | _, _, _, _, .str s => .str s
  | _, _, _, σ, .bi b args fs => .bi b (Terms.sub σ args) (Lams.sub σ fs)
  | _, _, _, σ, .con k h args => .con k h (Terms.sub σ args)
  | _, _, _, σ, .case scr bs => .case (Term.sub σ scr) (Branches.sub σ bs)
  | _, _, _, σ, .ite c a b => .ite (Term.sub σ c) (Term.sub σ a) (Term.sub σ b)
  | _, _, _, σ, .let_ x b => .let_ (Term.sub σ x) (Term.sub (Sub.lift σ) b)

def Terms.sub : {ctx ctx' : List Ty} → {ts : List Ty} → Sub ctx ctx' → Terms ctx ts → Terms ctx' ts
  | _, _, _, _, .nil => .nil
  | _, _, _, σ, .cons x xs => .cons (Term.sub σ x) (Terms.sub σ xs)

def Branches.sub : {ctx ctx' : List Ty} → {cs : Ctors} → {t : Ty} → Sub ctx ctx' →
    Branches ctx cs t → Branches ctx' cs t
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, σ, .cons (fs := fs) b bs =>
      .cons (Term.sub (Sub.lifts fs.tys σ) b) (Branches.sub σ bs)

def Lams.sub : {ctx ctx' : List Ty} → {as : List Arg} → Sub ctx ctx' → Lams ctx as → Lams ctx' as
  | _, _, _, _, .nil => .nil
  | _, _, _, σ, .cons (a := a) f fs => .cons (Term.sub (Sub.lifts a.under σ) f) (Lams.sub σ fs)

end

/-- A function of one argument, used at an argument of the context it is wanted in. -/
def Sub.one {a ctx} (x : Term ctx a) : Sub [a] ctx :=
  fun v => match v with
    | .here => x
    | .there v => nomatch v

/-- Every handler and every rule takes one record and gives one value. -/
abbrev Fn (a b : Ty) : Type := Term [a] b

def Term.at1 {a b ctx} (f : Fn a b) (x : Term ctx a) : Term ctx b := Term.sub (Sub.one x) f

/-! ## Writing terms -/

namespace Term

def args1 {ctx a} (x : Term ctx a) : Terms ctx [a] := .cons x .nil
def args2 {ctx a b} (x : Term ctx a) (y : Term ctx b) : Terms ctx [a, b] := .cons x (.cons y .nil)
def args3 {ctx a b c} (x : Term ctx a) (y : Term ctx b) (z : Term ctx c) : Terms ctx [a, b, c] :=
  .cons x (.cons y (.cons z .nil))

/-- A built-in with no function argument. -/
@[inline] def op {ctx ins out} (b : Bi ins [] out) (args : Terms ctx ins) : Term ctx out :=
  .bi b args .nil

/-- A built-in with one function argument. -/
@[inline] def op1 {ctx ins out} {a : Arg} (b : Bi ins [a] out) (args : Terms ctx ins)
    (f : Term (a.under ++ ctx) a.ty) : Term ctx out :=
  .bi b args (.cons f .nil)

/-- The place of a variable, counted from the innermost binder. -/
def v0 {ctx t} : Term (t :: ctx) t := .var .here
def v1 {ctx t u} : Term (t :: u :: ctx) u := .var (.there .here)
def v2 {ctx t u w} : Term (t :: u :: w :: ctx) w := .var (.there (.there .here))
def v3 {ctx t u w x} : Term (t :: u :: w :: x :: ctx) x :=
  .var (.there (.there (.there .here)))
def v4 {ctx t u w x y} : Term (t :: u :: w :: x :: y :: ctx) y :=
  .var (.there (.there (.there (.there .here))))

/-- A record: a custom type with one constructor. -/
@[inline] def rcd {ctx dname cname fs} (args : Terms ctx fs.tys) :
    Term ctx (.data dname (.cons cname fs .nil)) := .con 0 rfl args

/-- Reading a field of a record, which is a `case` with one arm. -/
@[inline] def field {ctx dname cname fs t} (k : Nat) (r : Term ctx (.data dname (.cons cname fs .nil)))
    (hk : fs.tys[k]? = some t := by rfl) : Term ctx t :=
  .case r (.cons (.var (Var.ofIndex fs.tys k hk)) .nil)

/-- All fields of a record at once: in the body each is a variable. -/
@[inline] def fields {ctx dname cname fs t} (r : Term ctx (.data dname (.cons cname fs .nil))) (body : Term (fs.tys ++ ctx) t) :
    Term ctx t := .case r (.cons body .nil)

/-- One constructor of a custom type. The proof says which one, so the fields are known before they
are written. -/
@[inline] def inj {ctx dname cs fs} (k : Nat) (h : cs.at? k = some fs) (args : Terms ctx fs.tys) :
    Term ctx (.data dname cs) := .con k h args

@[inline] def nilV {ctx} : Term ctx Ty.nil := .con 0 rfl .nil
@[inline] def some_ {ctx v} (a : Term ctx v) : Term ctx (Ty.opt v) := .con 0 rfl (args1 a)
@[inline] def none_ {ctx v} : Term ctx (Ty.opt v) := .con 1 rfl .nil
@[inline] def ok_ {ctx a e} (x : Term ctx a) : Term ctx (Ty.res a e) := .con 0 rfl (args1 x)
@[inline] def err_ {ctx a e} (x : Term ctx e) : Term ctx (Ty.res a e) := .con 1 rfl (args1 x)
@[inline] def pair_ {ctx a b} (x : Term ctx a) (y : Term ctx b) : Term ctx (Ty.pair a b) :=
  .con 0 rfl (args2 x y)

@[inline] def add {ctx} (a b : Term ctx .int) : Term ctx .int := op .add (args2 a b)
@[inline] def minus {ctx} (a b : Term ctx .int) : Term ctx .int := op .sub (args2 a b)
@[inline] def le {ctx} (a b : Term ctx .int) : Term ctx .bool := op .le (args2 a b)
@[inline] def lt {ctx} (a b : Term ctx .int) : Term ctx .bool := op .lt (args2 a b)
@[inline] def not {ctx} (a : Term ctx .bool) : Term ctx .bool := op .not (args1 a)
@[inline] def same {ctx t} (a b : Term ctx t) : Term ctx .bool := op (.eq t) (args2 a b)
@[inline] def ne {ctx t} (a b : Term ctx t) : Term ctx .bool := not (same a b)

/-- `&&`, `||` and `=>`, each a `case` on a `Bool` that does not run the arm it does not take. -/
@[inline] def and {ctx} (a b : Term ctx .bool) : Term ctx .bool := .ite a b (.bool false)
@[inline] def or {ctx} (a b : Term ctx .bool) : Term ctx .bool := .ite a (.bool true) b
@[inline] def imp {ctx} (a b : Term ctx .bool) : Term ctx .bool := .ite a b (.bool true)

/-- A list a spec writes out. -/
def listOf {ctx a} : List (Term ctx a) → Term ctx (.list a)
  | [] => op (.listNil a) .nil
  | x :: xs => op (.listCons a) (args2 x (listOf xs))

/-- `instant.add(t, d)`. -/
@[inline] def later {ctx} (t : Term ctx .instant) (d : Term ctx .duration) : Term ctx .instant :=
  op .instantAdd (args2 t d)
@[inline] def minutes {ctx} (n : Int) : Term ctx .duration := op .durationMinutes (args1 (.int n))
@[inline] def hours {ctx} (n : Int) : Term ctx .duration := op .durationHours (args1 (.int n))

/-- `bag.any` and `bag.all`: the body sees the item first. -/
@[inline] def anyOf {ctx a} (b : Term ctx (.bag a)) (f : Term (a :: ctx) .bool) : Term ctx .bool :=
  op1 (.bagAny a) (args1 b) f
@[inline] def allOf {ctx a} (b : Term ctx (.bag a)) (f : Term (a :: ctx) .bool) : Term ctx .bool :=
  op1 (.bagAll a) (args1 b) f
@[inline] def bagOf {ctx a} (xs : List (Term ctx a)) : Term ctx (.bag a) :=
  op (.bagFromList a) (args1 (listOf xs))

def all {ctx} : List (Term ctx .bool) → Term ctx .bool
  | [] => .bool true
  | [a] => a
  | a :: r => and a (all r)

end Term

end Tazuna.Core
