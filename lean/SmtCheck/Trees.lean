import Tazuna.Smt.Solver

open Tazuna Tazuna.Smt

/-! The solver check writes some scripts as trees, whose meaning `Term.denote` gives, and builds them into a table,
equal subtrees one node. -/

mutual
def Tazuna.Smt.Term.build : {s : SmtSort} → Term s → B (Tm s)
  | s, .var n => B.node (.var s n)
  | _, .int n => B.node (.lit (.int n))
  | _, .str x => B.node (.lit (.str x))
  | _, .bool b => B.node (.lit (.bool b))
  | s, .param i => B.node (.param s i)
  | _, .not a => do B.node (.not (← a.build).id)
  | _, .len a => do B.node (.len (← a.build).id)
  | _, .is d k a => do B.node (.is d k (← a.build).id)
  | s, .sel d k j a => do B.node (.sel s d k j (← a.build).id)
  | _, .and a b => do B.node (.and (← a.build).id (← b.build).id)
  | _, .or a b => do B.node (.or (← a.build).id (← b.build).id)
  | _, @Term.eq s a b => do B.node (.eq s (← a.build).id (← b.build).id)
  | _, .lt a b => do B.node (.lt (← a.build).id (← b.build).id)
  | _, .le a b => do B.node (.le (← a.build).id (← b.build).id)
  | _, .add a b => do B.node (.add (← a.build).id (← b.build).id)
  | _, .sub a b => do B.node (.sub (← a.build).id (← b.build).id)
  | _, .mul a b => do B.node (.mul (← a.build).id (← b.build).id)
  | _, .div a b => do B.node (.div (← a.build).id (← b.build).id)
  | _, .mod a b => do B.node (.mod (← a.build).id (← b.build).id)
  | _, .cat a b => do B.node (.cat (← a.build).id (← b.build).id)
  | _, .slt a b => do B.node (.slt (← a.build).id (← b.build).id)
  | s, .ite c a b => do B.node (.ite s (← c.build).id (← a.build).id (← b.build).id)
  | _, .ctor d k args => do B.node (.ctor d k (← Term.builds args).toArray)
  | _, .app .cat (.cons a (.cons b .nil)) => do B.node (.app .cat #v[(← a.build).id, (← b.build).id])
  | _, .app .len (.cons a .nil) => do B.node (.app .len #v[(← a.build).id])
  | s, .call b args => do B.node (.call s (← b.build).id (← Term.builds args).toArray)
def Tazuna.Smt.Term.builds : List (Σ s, Term s) → B (List Nat)
  | [] => pure []
  | ⟨_, t⟩ :: ts => do pure ((← t.build).id :: (← Term.builds ts))
end

/-- A fixture's script with the table it is over. -/
abbrev Tazuna.Smt.AnyScript := (t : TermTable) × Script t

/-- The script of the assertions `asserts` built in `tab`, which a fixture's untyped builder gave: checked to be
boolean nodes of `tab`. -/
def Tazuna.Smt.Script.ofNodes (datatypes : List Datatype) (vars : List SmtSort) (abstract : Bool) (shows : List Nat)
    (tab : TermTable) (asserts : List (Tm .bool)) : Except String AnyScript :=
  if h : ∀ x ∈ asserts, x.Valid tab then pure ⟨tab, datatypes, vars, abstract, shows, asserts, h⟩
  else throw "a fixture's assertion is no boolean node of its table"

def Tazuna.Smt.TreeScript.toScript (s : TreeScript) : Except String AnyScript :=
  let (asserts, tab) := B.mapL Term.build s.asserts TermTable.empty
  Script.ofNodes s.datatypes s.vars s.abstract s.shows tab asserts

def Tazuna.Smt.TreeScript.keyed (s : TreeScript) (header : List String) : Except String Keyed := do
  pure ((← s.toScript).2.written header).keyed

/-- The script as a question of its own. -/
def Tazuna.Smt.TreeScript.prefixed (s : TreeScript) (header : List String) : Except String Prefixed := do
  let ⟨t, S⟩ ← s.toScript
  pure ((S.sharedPrefix header).ask ⟨t, .refl _, [], fun _ h => nomatch h⟩)
