import Tazuna.Smt.Shorter

/-! Where a first question is `none`, prove asks the full one and says nothing, so what has a first question is held here. -/

namespace Tazuna.Smt

private def table (ns : List Node) : Option TermTable :=
  ns.foldlM (fun t n => if h : t.accepts n then some (t.mk n (TermTable.accepts_fits h)).1.1 else none) .empty

private def pair : List Datatype := [⟨[[.int, .int]]⟩]

/-- What z3 is asked first of the last term of `ns`, where all but it of the boolean terms hold. -/
private def firstText (ns : List Node) : Option (Nat × String) := do
  let t ← table ns
  let said := ((List.range t.size).map (⟨·⟩ : Nat → Tm .bool)).filter (·.Valid t)
  have h : ∀ x ∈ said, x.Valid t := fun x hx => by simpa using (List.mem_filter.1 hx).2
  let K ← Known.of (.of pair [.dt 0]) t said.dropLast [] (fun x hx => h x (List.dropLast_subset _ hx)) nofun
  let w ← K.ask [] (.refl t) (fun x hx => h x (List.dropLast_subset _ hx)) said.getLast?.toList fun x hx =>
    h x (List.mem_of_getLast? (Option.mem_toList.1 hx))
  return (w.script.vars.length, w.script.text [])

private def says (text x : String) : Bool := (text.splitOn x).length > 1

-- The goal reads the first field alone, so nothing says that there is a second.
#guard match firstText [.var (.dt 0) 0, .sel .int 0 0 0 0, .sel .int 0 0 1 0, .lit (.int 55), .lit (.int 77), .le 1 3, .le 2 4, .lt 3 1] with
  | some (vars, text) => vars == 1 && says text "55" && !says text "77"
  | none => false

/-- Whether `n`, of a pair, its first field, an integer, two booleans and a string, is read in places. -/
private def reads (n : Node) : Bool :=
  (table [.var (.dt 0) 0, .sel .int 0 0 0 0, .lit (.int 5), .le 1 2, .is 0 0 0, .lit (.str default)]).any fun t =>
    if h : t.accepts n then
      let r := G.node n (TermTable.accepts_fits h)
      (Reads.look (S := .start (.of pair [.dt 0]) r.tab) #[] nofun r.val).isSome
    else false

#guard [.not 3, .and 3 4, .or 3 4, .ite .int 3 1 2, .eq .int 1 2, .eq (.dt 0) 0 0, .lt 1 2, .le 2 1, .add 1 2, .sub 1 2, .mul 1 2,
  .div 1 2, .mod 1 2, .len 5, .cat 5 5, .slt 5 5, .ctor 0 0 #[1, 2], .is 0 0 0, .sel .int 0 0 1 0, .call .int 1 #[]].all reads

-- A variable or a datatype that the question does not declare, a parameter with no argument, and a function's result have none.
#guard [.var .int 1, .ctor 1 0 #[], .param .int 0, .app .len #v[5]].all (!reads ·)

end Tazuna.Smt
