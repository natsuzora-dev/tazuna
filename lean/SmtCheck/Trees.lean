import Tazuna.Smt.Solver

open Tazuna Tazuna.Smt

/-! The solver check writes some scripts as trees, whose meaning `Term.denote` gives, and builds them into a table,
equal subtrees one node. -/

mutual
def Tazuna.Smt.Term.build : {s : SmtSort} → Term s → B (Tm s)
  | _, .var n => B.node (.var n) #[]
  | _, .int n => B.node (.int n) #[]
  | _, .str x => B.node (.str x) #[]
  | _, .bool b => B.node (.bool b) #[]
  | _, .param i => B.node (.param i) #[]
  | _, .not a => do B.node .not #[(← a.build).id]
  | _, .len a => do B.node .len #[(← a.build).id]
  | _, .is d k a => do B.node (.is d k) #[(← a.build).id]
  | _, .sel d k j a => do B.node (.sel d k j) #[(← a.build).id]
  | _, .and a b => do B.node .and #[(← a.build).id, (← b.build).id]
  | _, .or a b => do B.node .or #[(← a.build).id, (← b.build).id]
  | _, .eq a b => do B.node .eq #[(← a.build).id, (← b.build).id]
  | _, .lt a b => do B.node .lt #[(← a.build).id, (← b.build).id]
  | _, .le a b => do B.node .le #[(← a.build).id, (← b.build).id]
  | _, .add a b => do B.node .add #[(← a.build).id, (← b.build).id]
  | _, .sub a b => do B.node .sub #[(← a.build).id, (← b.build).id]
  | _, .mul a b => do B.node .mul #[(← a.build).id, (← b.build).id]
  | _, .div a b => do B.node .div #[(← a.build).id, (← b.build).id]
  | _, .mod a b => do B.node .mod #[(← a.build).id, (← b.build).id]
  | _, .cat a b => do B.node .cat #[(← a.build).id, (← b.build).id]
  | _, .slt a b => do B.node .slt #[(← a.build).id, (← b.build).id]
  | _, .ite c a b => do B.node .ite #[(← c.build).id, (← a.build).id, (← b.build).id]
  | _, .ctor d k args => do B.node (.ctor d k) (← Term.builds args).toArray
  | _, .app .cat (.cons a (.cons b .nil)) => do B.node (.app 0) #[(← a.build).id, (← b.build).id]
  | _, .app .len (.cons a .nil) => do B.node (.app 1) #[(← a.build).id]
  | _, .call b args => do B.node .call ((← b.build).id :: (← Term.builds args)).toArray
def Tazuna.Smt.Term.builds : List (Σ s, Term s) → B (List Nat)
  | [] => pure []
  | ⟨_, t⟩ :: ts => do pure ((← t.build).id :: (← Term.builds ts))
end

def Tazuna.Smt.TreeScript.toScript (s : TreeScript) : Script :=
  let (asserts, tab) := B.mapL Term.build s.asserts TermTable.empty
  { datatypes := s.datatypes, vars := s.vars, abstract := s.abstract, shows := s.shows, tab, asserts }

def Tazuna.Smt.TreeScript.keyed (s : TreeScript) (header : List String) : Keyed := (s.toScript.written header).keyed

/-- The script as a question of its own. -/
def Tazuna.Smt.TreeScript.prefixed (s : TreeScript) (header : List String) : Prefixed :=
  ⟨Thunk.mk fun _ => s.toScript.sharedPrefix header 1 (fun _ => []) (by simp), ⟨0, by decide⟩⟩
