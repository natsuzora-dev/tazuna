import Tazuna.Check.Value

/-! What an input answers with, as a tree: each `case` and `let` around the events goes outside, so that
a leaf holds a refusal or its events one by one.

It is walked from the outside, with what is to be done with a list once it is known. A name for a list
is walked where the name is used, so a list that only some leaves use is in no other one. -/

namespace Tazuna.Check

open Core

inductive Answers where
  | refuse (why : Rough)
  | events (es : List Rough)
  | case (name : String) (cs : Ctors) (of : Rough) (arms : List (List Nat × Answers))
  | ite (c : Rough) (a b : Answers)
  | let_ (n : Nat) (t : Ty) (e : Rough) (body : Answers)
  deriving Inhabited

namespace Answers

/-- What a part of an answer is, as far as it shows in the text. -/
private inductive Made where
  | con (name : String) (cs : Ctors) (k : Nat) (args : List Made)
  | list (item : Ty) (items : List Made)
  /-- something else, and where the author wrote it -/
  | other (at_ : Option Place) (r : Rough)

mutual

private def Made.rough : Made → Rough
  | .con name cs k args => .con name cs k (Made.roughs args)
  | .list a xs => (Made.roughs xs).foldr (.listCons a) (.listNil a)
  | .other _ r => r

private def Made.roughs : List Made → List Rough
  | [] => []
  | x :: xs => x.rough :: Made.roughs xs

end

/-- A walk gives each name that it passes a new number: what is to be done with a list is done once for each place that
it comes to, and a function once for each item, so a name of the text stands in many places of the tree. -/
private abbrev Walk := StateT Nat Found

private abbrev Go := (Made → Walk Answers) → Walk Answers

mutual

/-- Whether a list of events is within a value of this type. -/
private def within (item : Ty) : Ty → Bool
  | .list a => a == item || within item a
  | .data _ cs => withinCtors item cs
  | _ => false

private def withinCtors (item : Ty) : Ctors → Bool
  | .nil => false
  | .cons _ fs r => withinFields item fs || withinCtors item r

private def withinFields (item : Ty) : Fields → Bool
  | .nil => false
  | .cons _ t r => within item t || withinFields item r

end

private def unwritten (at_ : Option Place) : Walk Answers :=
  Found.say .unwrittenEvents at_ "How many events this gives shows only when it runs, and a proof goes through the events of a \
    step one by one. Let one event hold the whole list, such as `LinesAdded(List(Line))`, and let `apply` go through it; \
    or write the events out, such as `[Added(line)]`, and choose between such lists with `case`."

private def asList (x : Made) (k : List Made → Walk Answers) : Walk Answers :=
  match x with
  | .list _ xs => k xs
  | .other at_ _ => unwritten at_
  | .con .. => unwritten none

private structure Around where
  item : Ty
  at_ : Option Place
  /-- what the names of the text are called in the tree -/
  names : Rough.Names := {}
  /-- the names whose lists are walked where they are used -/
  lists : Std.HashMap Nat Go := {}

/-- As it stands in the tree. -/
private def Around.here (s : Around) (r : Rough) : Walk Rough := fun n => return (r.renamed s.names).run n

private def Around.bind (s : Around) (ns : List Nat) : Walk (Around × List Nat) := fun n =>
  let ((names, ns), n) := (s.names.bind ns).run n
  return (({ s with names }, ns), n)

/-- With `n` for this, and the `let` that says so. -/
private def Around.named (s : Around) (n : Nat) (t : Ty) (x : Made) : Walk (Around × (Answers → Answers)) := do
  let (s, ns) ← s.bind [n]
  let s := if within s.item t then { s with lists := s.lists.insert n fun k => k x } else s
  return (s, fun body => ns.foldr (.let_ · t x.rough ·) body)

mutual

private def walk (s : Around) (r : Rough) : Go := fun k => do
  let other := do k (.other s.at_ (← s.here r))
  match r with
  | .var n => (s.lists[n]?).elim other (· k)
  | .here p x => walk { s with at_ := p.or s.at_ } x k
  | .con name cs i args => walkAll s ((cs.at? i).elim [] (·.tys)) args fun args => k (.con name cs i args)
  | .ite c a b => return .ite (← s.here c) (← walk s a k) (← walk s b k)
  | .let_ n t e body =>
    let (inside, ns) ← s.bind [n]
    let inside := if within s.item t then { inside with lists := inside.lists.insert n (walk s e) } else inside
    let body ← walk inside body k
    return ns.foldr (.let_ · t (← s.here e) ·) body
  | .case name cs of arms =>
    if withinCtors s.item cs then
      walk s of fun
        | .con _ _ i args => walkArm s ((cs.at? i).elim [] (·.tys)) args i arms k
        | .other _ of => return .case name cs of (← walkArms s arms k)
        | .list .. => failure
    else return .case name cs (← s.here of) (← walkArms s arms k)
  | .bi b args fs => match b.ofList, args, fs with
    | some (.nil a), _, _ => k (.list a [])
    | some (.cons a), [x, rest], _ => walkAll s [a] [x] fun xs => walk s rest fun ys => asList ys fun ys => k (.list a (xs ++ ys))
    | some (.map a b), [x], [([n], f)] => walk s x fun xs => asList xs fun xs =>
      (xs.foldr (fun x (rest : List Made → Walk Answers) done => do
        let (s, name) ← s.named n a x
        return name (← walkAll s [b] [f] fun ys => rest (done ++ ys))) fun done => k (.list b done)) []
    | _, _, _ => other
  | .append p a x y =>
    let s := { s with at_ := p.or s.at_ }
    walk s x fun xs => asList xs fun xs => walk s y fun ys => asList ys fun ys => k (.list a (xs ++ ys))
  | .reverse p a x => walk { s with at_ := p.or s.at_ } x fun xs => asList xs fun xs => k (.list a xs.reverse)
  | .filter p a x n q => walk { s with at_ := p.or s.at_ } x fun xs => asList xs fun xs =>
      (xs.foldr (fun x (rest : List Made → Walk Answers) kept => do
        let (s, name) ← s.named n a x
        return name (.ite (← s.here q) (← rest (kept ++ [x])) (← rest kept))) fun kept => k (.list a kept)) []
  | .flat p a b x n f =>
    let s := { s with at_ := p.or s.at_ }
    walk s x fun xs => asList xs fun xs =>
      (xs.foldr (fun x (rest : List Made → Walk Answers) done => do
        let (s, name) ← s.named n a x
        return name (← walk s f fun ys => asList ys fun ys => rest (done ++ ys))) fun done => k (.list b done)) []
  | .known _ _ _ x => walk s x k
  | .int _ | .bool _ | .str _ | .newId .. | .field .. => other
termination_by (sizeOf r, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by simp_wf; try omega)

/-- The parts of a value; one with no list of events in it stays as it is. -/
private def walkAll (s : Around) (tys : List Ty) (rs : List Rough) (k : List Made → Walk Answers) : Walk Answers := do
  match tys, rs with
  | t :: ts, r :: rs =>
    if within s.item t then walk s r fun x => walkAll s ts rs fun xs => k (x :: xs)
    else
      let x ← s.here r
      walkAll s ts rs fun xs => k (.other s.at_ x :: xs)
  | _, _ => k []
termination_by (sizeOf rs, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by simp_wf; try omega)

private def walkArms (s : Around) (arms : List (List Nat × Rough)) (k : Made → Walk Answers) :
    Walk (List (List Nat × Answers)) := do
  match arms with
  | [] => return []
  | (ns, x) :: xs =>
    let (inside, ns) ← s.bind ns
    return (ns, ← walk inside x k) :: (← walkArms s xs k)
termination_by (sizeOf arms, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by simp_wf; try omega)

/-- Arm `i` alone, with these for its fields. -/
private def walkArm (s : Around) (tys : List Ty) (args : List Made) (i : Nat) (arms : List (List Nat × Rough))
    (k : Made → Walk Answers) : Walk Answers := do
  match i, arms with
  | _, [] => failure
  | 0, (ns, x) :: _ =>
    let (s, name) ← (ns.zip (tys.zip args)).foldlM (init := (s, id)) fun (s, names) (n, t, x) => do
      let (s, name) ← s.named n t x
      return (s, names ∘ name)
    return name (← walk s x k)
  | i + 1, _ :: arms => walkArm s tys args i arms k
termination_by (sizeOf arms, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by simp_wf; try omega)

end

mutual

private def prune : Answers → Rough.Used Answers
  | .refuse r => return .refuse (← r.prune)
  | .events es => return .events (← Rough.pruneAll es)
  | .case name cs of arms => do let arms ← pruneArms arms; return .case name cs (← of.prune) arms
  | .ite c a b => return .ite (← c.prune) (← prune a) (← prune b)
  | .let_ n t e body => do
    let body ← prune body
    if (← get).contains n then return .let_ n t (← e.prune) body else return body

private def pruneArms : List (List Nat × Answers) → Rough.Used (List (List Nat × Answers))
  | [] => return []
  | (ns, x) :: xs => return (ns, ← prune x) :: (← pruneArms xs)

end

/-- What a leaf is once it is checked. -/
private abbrev Leaf (leaf : List Ty → Type) := (ids : List Nat) → (tys : List Ty) → Answers → Found (leaf tys)

mutual

private def tree {leaf : List Ty → Type} (f : Leaf leaf) (ids : List Nat) (tys : List Ty) : Answers → Found (Tree leaf tys)
  | .case name cs of arms => do
    return .case (← Rough.termAs ids tys of (.data name cs)) (← treeArms f ids tys arms cs)
  | .ite c a b => return .ite (← Rough.termAs ids tys c .bool) (← tree f ids tys a) (← tree f ids tys b)
  | .let_ n t e body => return .let_ (← Rough.termAs ids tys e t) (← tree f (← Rough.under [n] ids) (t :: tys) body)
  | x => return .leaf (← f ids tys x)

private def treeArms {leaf : List Ty → Type} (f : Leaf leaf) (ids : List Nat) (tys : List Ty) :
    List (List Nat × Answers) → (cs : Ctors) → Found (TreeArms leaf tys cs)
  | [], .nil => return .nil
  | (ns, x) :: xs, .cons _ fs rest => return .cons (← tree f (← Rough.under ns ids) (fs.tys ++ tys) x) (← treeArms f ids tys xs rest)
  | _, _ => Rough.bug "a case of the events has another number of arms"

end

private def eventsOf (event : Ty) : Leaf (Events event) := fun ids tys x => do
  match x with
  | .events es => es.mapM fun e => Rough.termAs ids tys e event
  | _ => Rough.bug "a refusal stands where only events do"

/-- The tree of a list of events. The numbers from `next` on are free. -/
def ofList (event : Ty) (at_ : Option Place) (next : Nat) (ids : List Nat) (tys : List Ty) (r : Rough) :
    Found (Tree (Events event) tys) := do
  let (x, _) ← (walk { item := event, at_ } r fun x => asList x fun es => return .events (Made.roughs es)).run next
  tree (eventsOf event) ids tys (prune x |>.run {}).1

/-- The tree of `Ok` of a list of events, or `Error` of a refusal. -/
def ofResult (refusal event : Ty) (at_ : Option Place) (next : Nat) (ids : List Nat) (tys : List Ty) (r : Rough) :
    Found (Tree (Answer refusal event) tys) := do
  let (x, _) ← (walk { item := event, at_ } r fun
    | .con _ _ 0 [x] => asList x fun es => return .events (Made.roughs es)
    | .con _ _ 1 [x] => return .refuse x.rough
    | x => asList x fun _ => unwritten at_).run next
  let leaf : Leaf (Answer refusal event) := fun ids tys x => do
    match x with
    | .refuse r => return .error (← Rough.termAs ids tys r refusal)
    | x => return .ok (← eventsOf event ids tys x)
  tree leaf ids tys (prune x |>.run {}).1

end Answers

end Tazuna.Check
