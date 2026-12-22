import Tazuna.Smt.Solver

open Tazuna Tazuna.Smt

/-! The solver check writes some scripts as trees, whose meaning `Term.denote` gives, and builds them into a table,
equal subtrees one node. -/

/-- The node `n`, interned; where the table does not accept it, which no tree's children give, an id past it. -/
def mkNode (n : Node) : StateM TermTable (Tm n.sort) := fun t =>
  if h : t.accepts n = true then
    let r := t.mk n (TermTable.accepts_fits h)
    (⟨r.1.2⟩, r.1.1)
  else (⟨t.size⟩, t)

mutual
def Tazuna.Smt.Term.build : {s : SmtSort} → Term s → StateM TermTable (Tm s)
  | s, .var n => mkNode (.var s n)
  | _, .int n => mkNode (.lit (.int n))
  | _, .str x => mkNode (.lit (.str x))
  | _, .bool b => mkNode (.lit (.bool b))
  | s, .param i => mkNode (.param s i)
  | _, .not a => do mkNode (.not (← a.build).id)
  | _, .len a => do mkNode (.len (← a.build).id)
  | _, .is d k a => do mkNode (.is d k (← a.build).id)
  | s, .sel d k j a => do mkNode (.sel s d k j (← a.build).id)
  | _, .and a b => do mkNode (.and (← a.build).id (← b.build).id)
  | _, .or a b => do mkNode (.or (← a.build).id (← b.build).id)
  | _, @Term.eq s a b => do mkNode (.eq s (← a.build).id (← b.build).id)
  | _, .lt a b => do mkNode (.lt (← a.build).id (← b.build).id)
  | _, .le a b => do mkNode (.le (← a.build).id (← b.build).id)
  | _, .add a b => do mkNode (.add (← a.build).id (← b.build).id)
  | _, .sub a b => do mkNode (.sub (← a.build).id (← b.build).id)
  | _, .mul a b => do mkNode (.mul (← a.build).id (← b.build).id)
  | _, .div a b => do mkNode (.div (← a.build).id (← b.build).id)
  | _, .mod a b => do mkNode (.mod (← a.build).id (← b.build).id)
  | _, .cat a b => do mkNode (.cat (← a.build).id (← b.build).id)
  | _, .slt a b => do mkNode (.slt (← a.build).id (← b.build).id)
  | s, .ite c a b => do mkNode (.ite s (← c.build).id (← a.build).id (← b.build).id)
  | _, .ctor d k args => do mkNode (.ctor d k (← Term.builds args).toArray)
  | _, .app .cat (.cons a (.cons b .nil)) => do mkNode (.app .cat #v[(← a.build).id, (← b.build).id])
  | _, .app .len (.cons a .nil) => do mkNode (.app .len #v[(← a.build).id])
  | s, .call b args => do mkNode (.call s (← b.build).id (← Term.builds args).toArray)
def Tazuna.Smt.Term.builds : List (Σ s, Term s) → StateM TermTable (List Nat)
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
  let (asserts, tab) := (s.asserts.mapM Term.build).run TermTable.empty
  Script.ofNodes s.datatypes s.vars s.abstract s.shows tab asserts

def Tazuna.Smt.TreeScript.keyed (s : TreeScript) (header : List String) : Except String Keyed := do
  pure ((← s.toScript).2.written header).keyed

/-- The script as a question of its own. -/
def Tazuna.Smt.TreeScript.prefixed (s : TreeScript) (header : List String) : Except String Prefixed := do
  let ⟨t, S⟩ ← s.toScript
  pure ((S.sharedPrefix header).ask ⟨t, .refl _, [], fun _ h => nomatch h⟩)
