import Tazuna.Check.Value

/-! `case` as `Core` has it: one constructor at a time, with an arm for each.

The clauses become a graph of tests in which what is left to do after two tests is one node when it is
the same work. A clause, or a node, that several tests lead to is not written again for each of them:
the tests then only say which one it is, as a value of a type made for this `case`, and one more `case`
on that value goes on. So each body stands in the term once, and clauses that follow one another add to
the term and do not multiply it. -/

namespace Tazuna.Check

open Core

/-- A pattern whose names are the numbers of locals. The type is that of what it is matched with. -/
inductive Pat where
  | any
  | bind (l : Nat) (p : Pat)
  | ctor (t : MTy) (k : Nat) (fields : List Pat)
  | int (n : Int)
  | str (s : Gleam.Str)
  /-- `[]` or `[_, ..]` of a list of these -/
  | empty (item : MTy) (isEmpty : Bool)
  deriving Inhabited

namespace Pat

/-- What a test asks of a value. -/
inductive Test where
  | ctor (k : Nat)
  | int (n : Int)
  | str (s : String)
  | empty (b : Bool)
  deriving DecidableEq, Hashable, Repr

/-- One alternative of a clause: the tests left, each before those within what it opens. -/
structure Row where
  tests : List (Nat × Test)
  index : Nat
  deriving BEq, Hashable

/-- Something found while a row is made flat. -/
structure Flat where
  tests : List (Nat × Test) := []
  binds : List (Nat × Nat) := []
  /-- the variables that are known to be of a constructor, with its fields -/
  facts : List (Nat × Nat × List Nat) := []

/-- The variables of the values looked at. A field has one variable in all clauses. -/
structure Places where
  tys : Std.HashMap Nat Ty := {}
  fields : Std.HashMap (Nat × Nat) (List Nat) := {}

abbrev Flatten := StateT Places B

mutual

private def flatten (at_ : Option Place) (n : Nat) : Pat → Flat → Flatten Flat
  | .any, f => return f
  | .bind l p, f => flatten at_ n p { f with binds := (l, n) :: f.binds }
  | .int k, f => return { f with tests := (n, .int k) :: f.tests }
  | .str s, f => return { f with tests := (n, .str s.1) :: f.tests }
  | .empty _ b, f => return { f with tests := (n, .empty b) :: f.tests }
  | .ctor t k ps, f => do
    let t ← B.ty at_ t
    let f := { f with tests := (n, .ctor k) :: f.tests }
    match t with
    | .data _ cs =>
      let tys := (cs.at? k).elim [] (·.tys)
      let ns ← match (← get).fields[(n, k)]? with
        | some ns => pure ns
        | none =>
          let ns := List.range' (← B.freshes tys.length) tys.length
          modify fun p => { tys := p.tys.insertMany (ns.zip tys), fields := p.fields.insert (n, k) ns }
          pure ns
      flattenAll at_ ns ps { f with facts := (n, k, ns) :: f.facts }
    | _ => return f

private def flattenAll (at_ : Option Place) : List Nat → List Pat → Flat → Flatten Flat
  | n :: ns, p :: ps, f => do flattenAll at_ ns ps (← flatten at_ n p f)
  | _, _, f => return f

end

/-! ### The graph -/

inductive Node where
  | leaf (row : Nat)
  /-- whether the guard of this row holds -/
  | guard (row yes no : Nat)
  /-- an arm for each constructor -/
  | switch (n : Nat) (arms : List (List Nat × Nat))
  | ask (n : Nat) (t : Test) (yes no : Nat)

structure Graph where
  nodes : Array Node := #[]
  seen : Std.HashMap (List Row) Nat := {}

private def weight : List Row → Nat
  | [] => 0
  | r :: rs => r.tests.length + 1 + weight rs

/-- What is left of the rows where value `n` is so, or `none` for a row that this rules out. -/
private def left (keep : Test → Option Bool) (n : Nat) (rows : List Row) : List Row :=
  match rows with
  | [] => []
  | r :: rs => match r.tests.lookup n with
    | none => r :: left keep n rs
    | some t => match keep t with
      -- the test is done
      | some true => { r with tests := r.tests.eraseP (·.1 == n) } :: left keep n rs
      | some false => r :: left keep n rs
      | none => left keep n rs

private theorem left_le (keep : Test → Option Bool) (n : Nat) : ∀ rows, weight (left keep n rows) ≤ weight rows
  | [] => Nat.le_refl _
  | r :: rs => by
      have ih := left_le keep n rs
      have := List.length_eraseP_le (p := fun (e : Nat × Test) => e.1 == n) (l := r.tests)
      unfold left
      split
      · simp only [weight]; omega
      · split <;> simp only [weight] <;> omega

private theorem left_lt {keep : Test → Option Bool} {n : Nat} {t : Test} {ts : List (Nat × Test)} {i : Nat} {rs : List Row}
    (h : keep t ≠ some false) : weight (left keep n (⟨(n, t) :: ts, i⟩ :: rs)) < weight (⟨(n, t) :: ts, i⟩ :: rs) := by
  have := left_le keep n rs
  unfold left
  simp only [List.lookup_cons, beq_self_eq_true]
  split
  · simp [weight]; omega
  · contradiction
  · simp only [weight, List.length_cons]; omega

private abbrev Draw := StateT Graph Option

private def Graph.add (rows : List Row) (x : Node) : Draw Nat := modifyGet fun g =>
  (g.nodes.size, { nodes := g.nodes.push x, seen := g.seen.insert rows g.nodes.size })

/-- The node for these rows; `none` where no row is left. -/
private def draw (places : Places) (guarded : Nat → Bool) (rows : List Row) : Draw Nat := do
  if let some i := (← get).seen[rows]? then return i
  match rows with
  | [] => failure
  | ⟨[], i⟩ :: rest =>
    if guarded i then
      let no ← draw places guarded rest
      Graph.add rows (.guard i i no)
    else Graph.add rows (.leaf i)
  | ⟨(n, .ctor k) :: ts, i⟩ :: rest =>
    let arm (j : Nat) (ns : List Nat) : Draw (List Nat × Nat) :=
      return (ns, ← draw places guarded (left (fun t => if t == .ctor j then some true else none) n
        (⟨(n, .ctor k) :: ts, i⟩ :: rest)))
    match places.tys[n]? with
    | some (.data _ cs) =>
      let arms ← (List.range cs.count).mapM fun j => do
        arm j ((places.fields[(n, j)]?).elim [] id)
      Graph.add rows (.switch n arms)
    | _ =>
      let yes ← arm 0 []
      let no ← arm 1 []
      Graph.add rows (.ask n (.ctor 0) yes.2 no.2)
  | ⟨(n, .empty b) :: ts, i⟩ :: rest =>
    let arm (c : Bool) := draw places guarded (left (fun t => if t == .empty c then some true else none) n
      (⟨(n, .empty b) :: ts, i⟩ :: rest))
    let yes ← arm true
    let no ← arm false
    Graph.add rows (.ask n (.empty true) yes no)
  | ⟨(n, t) :: ts, i⟩ :: rest =>
    let yes ← draw places guarded (left (fun u => if u == t then some true else none) n (⟨(n, t) :: ts, i⟩ :: rest))
    let no ← draw places guarded (left (fun u => if u == t then none else some false) n (⟨(n, t) :: ts, i⟩ :: rest))
    Graph.add rows (.ask n t yes no)
termination_by weight rows
decreasing_by
  · simp only [weight, List.length_nil]; omega
  · apply left_lt; split <;> simp
  · apply left_lt; split <;> simp
  · apply left_lt; split <;> simp
  · apply left_lt; split <;> simp_all

/-! ### The term -/

/-- One clause, once its body is known. -/
structure Clause where
  /-- the variables that the body takes from the tests, each with its type -/
  takes : List (Nat × Ty)
  guard : Option Rough
  body : Rough
  deriving Inhabited

/-- What a row gives to its clause, for what the clause takes. -/
structure Row.Gives where
  clause : Nat
  gives : List Nat
  deriving Inhabited

private def childrenOf : Node → List Nat
  | .leaf _ => []
  | .guard _ _ no => [no]
  | .switch _ arms => arms.map (·.2)
  | .ask _ _ yes no => [yes, no]

/-- So little that several tests may each have it. -/
private def tiny : Rough → Bool
  | .con _ _ _ args => args.all fun
    | .con _ _ _ args => args.all (·.small)
    | x => x.small
  | x => x.small

private def named (takes : List (Nat × Ty)) (gives : List Nat) (x : Rough) : Rough :=
  (takes.zip gives).foldr (fun ((n, t), m) x => if n == m then x else .let_ n t (.var m) x) x

/-- `top` are the variables of what the `case` is on, which are known everywhere. -/
private def write (places : Places) (top : List Nat) (rows : Array Row.Gives) (nodes : Array Node) (clauses : Array Clause) :
    Rough :=
  let row (i : Nat) : Row.Gives := (rows[i]?).elim default id
  let clause (i : Nat) : Clause := (clauses[i]?).elim default id
  let tyOf (n : Nat) : Ty := (places.tys[n]?).elim .bool id
  let guardOf (i : Nat) : Rough :=
    let r := row i
    let c := clause r.clause
    named c.takes r.gives ((c.guard).elim (.bool true) id)
  let root := nodes.size - 1
  -- node `i`, where some nodes that it leads to may be written as something else
  let writeFrom (i : Nat) (leaf : Nat → Rough) (other : Nat → Option Rough) : Rough :=
    -- a node leads only to earlier ones
    let needed := (List.range (i + 1)).foldr (init := (({} : Std.HashSet Nat).insert i)) fun j needed =>
      if needed.contains j then needed.insertMany ((((nodes[j]?).elim [] childrenOf)).filter fun k => (other k).isNone) else needed
    let done : Array Rough := nodes.zipIdx.foldl (init := #[]) fun done (x, j) => if !needed.contains j then done.push default else
      let child (i : Nat) : Rough := (other i).elim ((done[i]?).elim default id) id
      done.push <| match x with
        | .leaf i => leaf i
        | .guard i _ no => .ite (guardOf i) (leaf i) (child no)
        | .ask n (.ctor _) yes no => .ite (.var n) (child yes) (child no)
        | .ask n (.int k) yes no => .ite (.eq .int (.var n) (.int k)) (child yes) (child no)
        | .ask n (.str s) yes no => .ite (.eq .str (.var n) ((Gleam.Str.of? s).elim default .str)) (child yes) (child no)
        | .ask n (.empty _) yes no => .ite (.eq (tyOf n) (.var n)
            (match tyOf n with | .list a => .listNil a | _ => default)) (child yes) (child no)
        | .switch n arms => match tyOf n with
          | .data name cs => .case name cs (.var n) (arms.map fun (ns, i) => (ns, child i))
          | _ => default
    (done[i]?).elim default id
  let usesOf : Std.HashMap Nat Nat := nodes.foldl (init := {}) fun m x =>
    (childrenOf x).foldl (fun m i => m.insert i ((m[i]?).elim 1 (· + 1))) m
  let uses (i : Nat) : Nat := (usesOf[i]?).elim 0 id
  let leaves := nodes.foldl (init := []) fun ls x => match x with | .leaf i | .guard i _ _ => (row i).clause :: ls | _ => ls
  let usesClause (i : Nat) : Nat := nodes.size.fold (init := 0) fun j _ c => match nodes[j]? with
    | some (.leaf r) => if (row r).clause == i then c + max 1 (uses j) else c
    | some (.guard r _ _) => if (row r).clause == i then c + 1 else c
    | _ => c
  let isLeaf (i : Nat) : Bool := match nodes[i]? with | some (.leaf _) => true | _ => false
  let shared := (List.range nodes.size).reverse.filter fun i => i != root && !isLeaf i && uses i > 1
  let again := leaves.eraseDups.any fun i => usesClause i > 1 && !tiny (clause i).body
  if shared.isEmpty && !again then
    writeFrom root (fun i => let r := row i; let c := clause r.clause; named c.takes r.gives c.body) fun _ => none
  else
    -- what each node reads that is not known everywhere
    let needs : Array (List Nat) := nodes.foldl (init := #[]) fun done x =>
      let child (i : Nat) : List Nat := (done[i]?).elim [] id
      let own := match x with
        | .leaf i => (row i).gives
        | .guard i _ no => (row i).gives ++ child no
        | .ask n _ yes no => n :: child yes ++ child no
        | .switch n arms => n :: arms.flatMap fun ((ns : List Nat), i) => (child i).filter (!ns.contains ·)
      done.push (own.filter (!top.contains ·)).eraseDups
    let fieldsOf (ts : List (Nat × Ty)) : Fields := ts.foldr (fun t r => .cons none t.2 r) .nil
    -- the ways to go on from here: these nodes, or a clause
    let ways (after : List Nat) : List (String × List (Nat × Ty)) :=
      after.map (fun i => (s!"Next{i}", ((needs[i]?).elim [] id).map fun n => (n, tyOf n))) ++
        clauses.toList.zipIdx.map fun (c, i) => (s!"Clause{i}", c.takes)
    let ctors (after : List Nat) : Ctors := (ways after).foldr (fun w r => .cons w.1 (fieldsOf w.2) r) .nil
    let go (cs : Ctors) (k : Nat) (args : List Nat) : Rough := .con "Next" cs k (args.map .var)
    let stage (after : List Nat) (i : Nat) : Rough :=
      let cs := ctors after
      writeFrom i (fun i => let r := row i; go cs (after.length + r.clause) r.gives) fun i =>
        (after.idxOf? i).map fun k => go cs k ((needs[i]?).elim [] id)
    let rec stages (x : Rough) : List Nat → Rough
      | [] => .case "Next" (ctors []) x (clauses.toList.map fun c => (c.takes.map (·.1), c.body))
      | i :: after =>
        let cs := ctors after
        let others := (ways after).zipIdx.map fun (w, k) => (w.2.map (·.1), go cs k (w.2.map (·.1)))
        stages (.case "Next" (ctors (i :: after)) x ((((needs[i]?).elim [] id), stage after i) :: others)) after
    stages (stage shared root) shared

end Pat

/-- A clause as it was written: its alternatives, each with a pattern for each subject. -/
structure Clause where
  rows : List (List Pat)
  /-- the locals that it binds, with their types -/
  binds : List (Nat × MTy)
  guard : Option ((Nat → Option Any) → B Any)
  body : (Nat → Option Any) → B Any

/-- A clause whose body is there. -/
private structure Built where
  /-- each local with its variable -/
  own : List (Nat × Nat × MTy)
  guard : Option Rough
  /-- what the clause's pattern says of the values around it -/
  facts : List (Nat × Nat × List Nat)
  /-- of several alternatives: a variable for each field of a name that is of one constructor in all of them, and what
  it is in each -/
  fields : List (Nat × Ty × List Nat) := []
  body : Any

open Pat in
/-- What a clause takes from the tests, and what each of its alternatives gives for it. `from_` has the variable
that a value looked at is read from: the body may read it from there again. -/
private def Built.clause (b : Built) (places : Places) (from_ : List (Nat × Nat)) (rows : List Flat) (tys : List (Nat × Ty)) (body : Rough) :
    Pat.Clause × List (List Nat) :=
  let used := (b.guard.elim {} Rough.vars).insertMany (Rough.vars body)
  -- a field that the clause does not take has no name in it
  let clause (takes : List (Nat × Ty)) : Pat.Clause :=
    let knowing (r : Rough) : Rough := b.facts.foldr (init := r) fun (n, k, ns) r =>
      .known n k (ns.map fun n => if takes.any (·.1 == n) then some n else none) r
    { takes, guard := b.guard.map knowing, body := knowing body }
  -- the fields of what is known are read where it is
  let used := b.facts.foldl (fun (u : Std.HashSet Nat) (n, _, ns) =>
    if u.contains n || (from_.lookup n).any u.contains then u.insertMany ns else u) used
  match rows with
  | [f] =>
    let takes := (f.facts.flatMap fun (_, _, ns) => ns).filterMap fun n =>
      if used.contains n then some (n, (places.tys[n]?).elim .bool id) else none
    (clause takes, [takes.map (·.1)])
  | _ =>
    let takes := (tys ++ b.fields.map fun f => (f.1, f.2.1)).filter fun t => used.contains t.1
    let given (i : Nat) (f : Flat) (n : Nat) : Nat := match b.fields.lookup n with
      | some (_, ns) => (ns[i]?).elim 0 id
      | none => ((b.own.find? (·.2.1 == n)).bind fun o => f.binds.lookup o.1).elim 0 id
    (clause takes, rows.zipIdx.map fun (f, i) => takes.map fun t => given i f t.1)

open Pat in
/-- `case` on these, each with its type. -/
def matchOn (at_ : Option Place) (subjects : List (MTy × Any)) (clauses : List Clause) : B Any := do
  -- a name for each value, but for what is no term, which only a name can match
  let tops ← every (fun (t, x) => do
    match x with
    | { shape := .data, val := .code r } =>
      let ty ← B.ty at_ t
      match r with
      | .var n => return (n, some (ty, none), x)
      | r => let n ← B.fresh; return (n, some (ty, some r), Any.code (.var n))
    | x => return (← B.fresh, none, x)) subjects
  let top := tops.map (·.1)
  let places : Places := { tys := .ofList (tops.filterMap fun (n, t, _) => t.map fun t => (n, t.1)) }
  -- what is no term is itself wherever it is named
  let given (n : Nat) : Option Any := (tops.find? (·.1 == n)).bind fun (_, t, x) => if t.isNone then some x else none
  let (flats, places) ← (clauses.mapM fun (c : Clause) => c.rows.mapM fun ps => do
    let f ← flattenAll at_ top ps {}
    return { f with tests := f.tests.reverse, facts := f.facts.reverse }).run places
  -- an arm that no pattern names the fields of has variables for them too, that are nothing else's
  let asked := (flats.flatMap fun rows => rows.flatMap fun f => f.tests.map (·.1)).eraseDups
  let mut fields := places.fields
  for n in asked do
    let ctors : List (Nat × Fields) := match (places.tys[n]? : Option Ty) with
      | some (.data _ cs) => (List.range cs.count).filterMap fun j => (cs.at? j).map (j, ·)
      | _ => []
    for (j, fs) in ctors do
      if !fields.contains (n, j) then fields := fields.insert (n, j) (List.range' (← B.freshes fs.tys.length) fs.tys.length)
  let places := { places with fields }
  let built ← every (fun ((c : Clause), (rows : List Flat)) => do
    let one := match rows with | [f] => some f | _ => none
    -- alternatives have their names in different places, so the clause has variables of its own
    let own ← c.binds.mapM fun (l, t) => do
      match one with
      | some f => return (l, ((f.binds.lookup l).elim 0 id), t)
      | none => return (l, ← B.fresh, t)
    let locals (l : Nat) : Option Any := match own.lookup l, rows.head?.bind (·.binds.lookup l) with
      | some (n, _), some m => some ((given m).elim (.code (.var n)) id)
      | _, _ => none
    let (facts, fields) ← match one with
      | some f => pure (f.facts, [])
      | none =>
        let alike := own.filterMap fun (l, n, _) => do
          let ofRow (f : Flat) : Option (Nat × List Nat) := (f.binds.lookup l).bind fun n => List.lookup n f.facts
          let (k, _) ← (← rows.head?.map ofRow)
          let each ← rows.mapM fun f => (ofRow f).bind fun (j, ns) => if j == k then some ns else none
          return (n, k, each)
        let alike ← alike.mapM fun (n, k, each) => do
          let first := (each.head?).elim [] id
          let ns := List.range' (← B.freshes first.length) first.length
          let tys := first.map fun n => (places.tys[n]?).elim .bool id
          return ((n, k, ns), (ns.zip tys).zipIdx.map fun ((n, t), i) => (n, t, each.map fun ns => (ns[i]?).elim 0 id))
        -- what all of them say of a value that has a name around the `case`
        let common := (rows.head?).elim [] fun f => f.facts.filter fun x => rows.all (·.facts.contains x)
        let same := common.flatMap fun (_, _, ns) => ns.map fun n => (n, (places.tys[n]?).elim Ty.bool id, rows.map fun _ => n)
        pure (common ++ alike.map (·.1), same ++ alike.flatMap (·.2))
    let guard ← match c.guard with
      | none => pure none
      | some g => pure (some (← (← g locals).toCode at_))
    let body ← c.body locals
    return ({ own, guard, facts, fields, body } : Built)) (clauses.zip flats)
  let rows := (flats.zipIdx.flatMap fun (fs, i) => fs.map fun f => (i, f))
  let guarded := built.map (·.guard.isSome)
  let start := rows.zipIdx.map fun ((_, f), i) => ({ tests := f.tests, index := i } : Row)
  let isGuarded (i : Nat) : Bool := ((rows[i]?).bind fun r => guarded[r.1]?) == some true
  let some (_, graph) := (draw places isGuarded start).run {}
    | B.bug at_ "no clause is left for some value"
  let ownTys : List (List (Nat × Ty)) ← every (fun (b : Built) => b.own.mapM fun (_, n, t) => do
    match t with
    | .fn .. => return (n, Ty.bool)
    | t => return (n, ((← attemptTy at_ t)).elim .bool id)) built
  let from_ := tops.filterMap fun (n, t, _) => ((t.bind (·.2)).bind (Rough.gives · |>.path)).map fun p => (n, p.1)
  let finish (bodies : List Rough) : Rough :=
    let made := ((built.zip flats).zip (ownTys.zip bodies)).map fun ((b, rows), (tys, body)) => b.clause places from_ rows tys body
    let gives := (made.zipIdx.flatMap fun ((_, gs), i) => gs.map fun g => ({ clause := i, gives := g } : Row.Gives)).toArray
    let whole := Pat.write places top gives graph.nodes (made.map (·.1)).toArray
    tops.foldr (fun (n, t, _) x => match t with | some (ty, some r) => .let_ n ty r x | _ => x) whole
  Any.join at_ finish (built.map (·.body))
where
  attemptTy (at_ : Option Place) (t : MTy) : B (Option Ty) := attempt (B.ty at_ t)

end Tazuna.Check
