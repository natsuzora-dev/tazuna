import Tazuna.Smt.Prove

/-! Where a question cannot be asked in places, prove asks it as it stands and says nothing, so what can is held here. -/

namespace Tazuna.Smt

private def table (ns : List Node) : Option TermTable :=
  ns.foldlM (fun t n => if h : t.accepts n then some (t.mk n (TermTable.accepts_fits h)).1.1 else none) .empty

/-- A pair, and a pair or nothing. -/
private def dts : List Datatype := [⟨[[.int, .int]]⟩, ⟨[[.dt 0], []]⟩]

/-- The question of the last term of `ns`, which read a pair, a string and what may be a pair, where the other boolean terms hold. -/
private def request (ns : List Node) : Option Request := do
  let t ← table ns
  let said := ((List.range t.size).map (⟨·⟩ : Nat → Tm .bool)).filter (·.Valid t)
  have h : ∀ x ∈ said, x.Valid t := fun x hx => by simpa using (List.mem_filter.1 hx).2
  have hc : ∀ x ∈ said.dropLast, x.Valid t := fun x hx => h x (List.dropLast_subset _ hx)
  let σ : {σ : Sorts // σ = .of dts [.dt 0, .str, .dt 1]} := ⟨_, rfl⟩
  return .of (σ := σ) [] (Thunk.mk fun _ => Context.of (.start _ t) said.dropLast [] hc nofun)
    ⟨dts, [], [.dt 0, .str, .dt 1], .of t ⟨said.dropLast, said.getLast?.toList, fun x hx => (List.mem_append.1 hx).elim (hc x) fun hx =>
      h x (List.mem_of_getLast? (Option.mem_toList.1 hx))⟩⟩ [] _ (.refl t) ⟨rfl, rfl, rfl⟩

/-- The variables z3 is asked first of, and the text. -/
private def firstScript (ns : List Node) : Option (List SmtSort × String) := do
  let a ← (← request ns).asks ()
  return (a.first.means.script.vars, (a.first.keyed []).text ())

/-- What the question comes to, and how many scripts are asked, where z3 answers the script `n` in order with `answer n`. -/
private def comes (ns : List Node) (answer : Nat → Keyed → Answer) : Option (Answer × Nat) :=
  (request ns).map fun r => (askStages (m := StateM Nat) (fun k => do let n ← get; set (n + 1); return answer n k) r).run 0

/-- That it is so with `n` for every variable. -/
private def all (n : Int) (k : Keyed) : Answer := .sat (k.shows.map (·, .int n))

private def says (text x : String) : Bool := (text.splitOn x).length > 1

/-- That the first field of the pair is at most 55, that its second is at most 77, and that 55 is less than the first. -/
private def fields : List Node := [.var (.dt 0) 0, .sel .int 0 0 0 0, .sel .int 0 0 1 0, .lit (.int 55), .lit (.int 77), .le 1 3, .le 2 4, .lt 3 1]

-- The goal reads the first field alone, so nothing says that there is a second.
#guard match firstScript fields with
  | some (vars, text) => vars.length == 1 && says text "55" && !says text "77"
  | none => false

/-- That the string is `x`. -/
private def named (x : Str) : List Node := [.var .str 1, .lit (.str x), .eq .str 0 1]

-- A string that has the code of one the question names is that one.
#guard match comes (named ⟨"abc", by decide⟩) fun _ => all 0 with
  | some (.sat vs, 1) => vs.any fun v => v.2 == .str ⟨"abc", by decide⟩
  | _ => false

-- Values that do not hold are no answer: z3 may say of a string that it is as long as is asked, and it is not. A question is asked whole
-- only where the first left something out.
#guard comes [.var .str 1, .len 0, .lit (.int 3), .eq .int 1 2] (fun _ k => if says (k.text ()) "str.len" then .unsat else all 0 k) matches some (.unsat, 2)
#guard comes fields (fun n k => if n < 2 then all 0 k else .unsat) matches some (.unsat, 3)

-- Where z3 does not know, it is asked more.
#guard comes fields (fun n _ => if n = 0 then .solverUnknown .incomplete else .unsat) matches some (.unsat, 2)
#guard comes fields (fun n _ => if n < 2 then .solverUnknown .incomplete else .unsat) matches some (.unsat, 3)

-- What does not read as an answer is the answer, at any stage.
#guard (List.range 3).all fun stage => match comes fields fun n _ => if n < stage then .solverUnknown .other else .failed "x" with
  | some (.failed "x", scripts) => scripts == stage + 1
  | _ => false

-- A pair read by a field and as a whole is told as its two fields, so what z3 gives them cannot differ.
#guard match firstScript [.var (.dt 0) 0, .sel .int 0 0 0 0, .lit (.int 5), .le 1 2, .var (.dt 1) 2, .ctor 1 0 #[0], .eq (.dt 1) 4 5] with
  | some (vars, _) => vars == [.int, .int, .dt 1]
  | none => false

/-- Whether `n`, of a pair, its first field, an integer, two booleans and a string, is read in places. -/
private def reads (n : Node) : Bool :=
  (table [.var (.dt 0) 0, .sel .int 0 0 0 0, .lit (.int 5), .le 1 2, .is 0 0 0, .lit (.str default)]).any fun t =>
    if h : t.accepts n then
      let r := G.node n (TermTable.accepts_fits h)
      (Reads.look (S := .start (.of dts [.dt 0]) r.tab) #[] nofun r.val).isSome
    else false

#guard [.not 3, .and 3 4, .or 3 4, .ite .int 3 1 2, .eq .int 1 2, .eq (.dt 0) 0 0, .lt 1 2, .le 2 1, .add 1 2, .sub 1 2, .mul 1 2,
  .div 1 2, .mod 1 2, .len 5, .cat 5 5, .slt 5 5, .ctor 0 0 #[1, 2], .is 0 0 0, .sel .int 0 0 1 0, .call .int 1 #[]].all reads

-- A variable or a datatype that the question does not declare, a parameter with no argument, and a function's result have none.
#guard [.var .int 1, .ctor 2 0 #[], .param .int 0, .app .len #v[5]].all (!reads ·)

end Tazuna.Smt
