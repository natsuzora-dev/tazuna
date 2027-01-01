import Tazuna.Prove.Search

/-! Sums in a search. A sum is what the things named add and a rest. That nothing is left is a guess, tried first, so
that a state comes out small; where it cannot be, what is left has a member, and that is named. -/

namespace Tazuna.Prove.Search

open Tazuna.Smt

variable {C : Interp → Asn → Prop}

/-- What a sum reads: the functions of its variable, and the closed parts. -/
structure Reads where
  fns : List FSym := []
  parts : List Nat := []

def reads (W : Work) (i : Nat) : Reads := match W.graph.nodes[i]? with
  | some (.fold _ _ _ _ c a) =>
      (walk W.graph enter a (walk W.graph enter c ({}, (∅ : Std.HashSet Nat)))).1
  | _ => {}
where
  enter (s : Reads × Std.HashSet Nat) (i : Nat) (n : Node) : (Reads × Std.HashSet Nat) × Bool :=
    let (r, seen) := s
    if seen.contains i then (s, false)
    else
      let seen := seen.insert i
      match n, (W.infos.look i).free.isEmpty with
      | .app .., _ | .quant .all .., _ | .quant .ex .., _ | .fold .., false => ((r, seen), true)
      | .at f _, false => (({ r with fns := if r.fns.contains f then r.fns else f :: r.fns }, seen), true)
      | .int _, _ | .bool _, _ | .txt _, _ => ((r, seen), false)
      | .bnd .., _ | .quant .., false => ((r, seen), true)
      | _, true => (({ r with parts := i :: r.parts }, seen), false)

def Reads.within (a b : Reads) : Bool := a.fns.all b.fns.contains && a.parts.all b.parts.contains

/-- Two sums that read the same of their variable, and one all the closed parts that the other does:
the same thing summed before and after a change. -/
def Reads.akin (a b : Reads) : Bool :=
  a.fns.all b.fns.contains && b.fns.all a.fns.contains && (a.parts.all b.parts.contains || b.parts.all a.parts.contains)

structure Rest where
  sum : Nat
  reads : Reads
  place : Nat
  /-- what each thing at the place adds -/
  adds : List Int
  /-- what the sum is and the things named do not add -/
  rest : Int

def rests (s : Search C) (T : Things) (m : Found) : List Rest :=
  (s.told.binders.foldl (init := ([], m)) fun (rs, m) b =>
    match b.kind, m.given[b.node]? with
    | .fold .sum a, some value =>
        if s.alias.contains b.node then (rs, m) else
        let (adds, m) := (T.of s.told b).foldr (init := ([], m)) fun t (ns, m) =>
          let (x, m) := s.at1 b.level b.body t m
          if x.toBool then
            let (y, m) := s.at1 b.level a t m
            (y.toInt :: ns, m)
          else (0 :: ns, m)
        (⟨b.node, reads s.work b.node, s.told.root b.var, adds, value.toInt - adds.sum⟩ :: rs, m)
    | _, _ => (rs, m)).1.reverse

/-- The things that add to a sum, or to one less another. -/
def adding (T : Things) (place : Nat) (adds : List Int) : List Nat :=
  let xs := match T.at_[place]? with | some xs => xs.toList | none => []
  (xs.zip adds).flatMap fun ((_, is), n) => if n == 0 then [] else is.take 1

/-- A number as so many times each of the parts no operator makes, in the state found. -/
def linear (s : Search C) (i : Nat) (times : Int) (m : Found) (acc : List (Int × Nat)) :
    List (Int × Nat) × Found :=
  if h : i < s.work.graph.size then
    let n := s.work.graph.nodes[i]
    have below : ∀ j, j ∈ n.kids → j < i := s.work.graph.below i n (Layers.getElem?_eq_getElem h)
    match hn : n with
    | .app .add [a, b] =>
        have := below a (by simp [Node.kids])
        have := below b (by simp [Node.kids])
        let (acc, m) := s.linear a times m acc
        s.linear b times m acc
    | .app .sub [a, b] =>
        have := below a (by simp [Node.kids])
        have := below b (by simp [Node.kids])
        let (acc, m) := s.linear a times m acc
        s.linear b (-times) m acc
    | .app .ite [c, a, b] =>
        have := below a (by simp [Node.kids])
        have := below b (by simp [Node.kids])
        let (x, m) := worth s.work s.told.number c [] m
        if x.toBool then s.linear a times m acc else s.linear b times m acc
    | .app .mul [a, b] =>
        have := below a (by simp [Node.kids])
        have := below b (by simp [Node.kids])
        match s.work.graph.nodes[a]?, s.work.graph.nodes[b]? with
        | some (.int k), _ => s.linear b (k * times) m acc
        | _, some (.int k) => s.linear a (k * times) m acc
        | _, _ => (acc, m)
    | _ =>
        let j := goesBy s 8 i
        (match acc.find? (·.2 == j) with
          | some _ => acc.map fun (k, i) => (if i == j then k + times else k, i)
          | none => (times, j) :: acc, m)
  else (acc, m)
  termination_by i
where
  goesBy (s : Search C) : Nat → Nat → Nat
    | 0, i => i
    | fuel + 1, i => match s.alias[i]? with
      | some j => goesBy s fuel j
      | none => i

/-- Sums, each so many times, and what these add and leave together. -/
structure Mix where
  sums : List (Int × Rest)
  place : Nat

def Mix.adds (x : Mix) : List Int := match x.sums with
  | [] => []
  | (k, r) :: rs => rs.foldl (fun ns (k, r) => ns.zipWith (· + k * ·) r.adds) (r.adds.map (k * ·))

def Mix.rest (x : Mix) : Int := (x.sums.map fun (k, r) => k * r.rest).sum

/-- The sums that something said compares, as it compares them. -/
def compared (s : Search C) (T : Things) (rs : List Rest) (m : Found) : List Mix :=
  (T.numbers.foldl (init := ([], m)) fun (xs, m) (a, b) =>
    let (l, m) := s.linear a 1 m []
    let (l, m) := s.linear b (-1) m l
    let found := l.reverse.filterMap fun (k, i) =>
      if k == 0 then none else (rs.find? (·.sum == i)).map ((k, ·))
    let places := found.foldl (init := ([] : List Nat)) fun ps (_, r) =>
      if ps.contains r.place then ps else ps ++ [r.place]
    (xs ++ places.filterMap fun p =>
      let sums := found.filter (·.2.place == p)
      if sums.length < 2 then none else some ⟨sums, p⟩, m)).1

/-- Says when sums together are not what the things named add, that there is one more thing then, and
guesses that they are. -/
def hold (T : Things) (s : Search C) (x : Mix) : Search C :=
  let g : Guess := ⟨x.sums.map fun (k, r) => (k, r.sum), adding T x.place x.adds⟩
  if s.tried.contains g then s
  else
    let n := s.tried.size
    let s := { s with tried := s.tried.insert g }
    let (s, less) := s.picked (.differ g.sums g.values)
    let (s, more) := s.picked (.differ (g.sums.map fun (k, i) => (-k, i)) g.values)
    match less, more with
    | [x], [y] =>
        { s with
          guesses := (n, g) :: s.guesses.filter (·.2.sums != g.sums)
          told := (s.told.line s!"(declare-const g{n} Bool)").line s!"(assert (=> g{n} (not (or s{x} s{y}))))" }
    | _, _ => s

/-- The sums whose rests differ, two and two: those that are akin, and those the solver cannot have
whole together. Each goes with the one the things add most alike to. -/
def pairs (s : Search C) (rs : List Rest) : List Mix :=
  rs.filterMap fun a =>
    let best := rs.foldl (init := (none : Option (Nat × Rest))) fun best b =>
      if b.sum ≥ a.sum || a.place != b.place || a.rest == b.rest then best
      else
        let far := (a.adds.zip b.adds).countP fun (x, y) => x != y
        let alike := far ≤ 1 && a.reads.akin b.reads &&
          (a.adds.zip b.adds).any fun (x, y) => x == y && x != 0
        if alike || (s.clash.contains a.sum && s.clash.contains b.sum) then
          match best with
          | some (n, _) => if far < n then some (far, b) else best
          | none => some (far, b)
        else best
    best.map fun (_, b) => ⟨[(1, a), (-1, b)], a.place⟩

/-- The sums inside a part that read the variable of the outermost level alone. -/
def inside (W : Work) (i : Nat) : List Nat := (walk W.graph enter i ([], (∅ : Std.HashSet Nat))).1.reverse
where
  enter (s : List Nat × Std.HashSet Nat) (i : Nat) (n : Node) : (List Nat × Std.HashSet Nat) × Bool :=
    if s.2.contains i || (W.infos.look i).free.isEmpty then (s, false)
    else ((if n matches .fold .sum .. && (W.infos.look i).free == [0] then i :: s.1 else s.1, s.2.insert i), true)

/-- The sums that something said of all things compares with this part of each. -/
def comparedWith (W : Work) (i of : Nat) : List Nat :=
  (walk W.graph (fun (s : List Nat × Std.HashSet Nat) i n =>
    if s.2.contains i then (s, false)
    else
      let s := (s.1, s.2.insert i)
      match n with
      | .app .eq [a, b] | .app .le [a, b] | .app .lt [a, b] =>
          let found := if holds a then inside W b else if holds b then inside W a else []
          ((s.1 ++ found, s.2), found.isEmpty)
      | _ => (s, n matches .app ..)) i ([], (∅ : Std.HashSet Nat))).1
where
  holds (i : Nat) : Bool := (walk W.graph (fun (s : Bool × Std.HashSet Nat) i _ =>
    if s.1 || i == of then ((true, s.2), false)
    else if s.2.contains i then (s, false) else ((false, s.2.insert i), true)) i (false, (∅ : Std.HashSet Nat))).1

/-- **A sum of sums is summed the other way round**, once: one that cannot be whole, with the sums inside it, or
with those that something said of all its things compares what it adds up with. Without it no thing named is the
last: each has a sum of its own, and what that adds up names the next. What is said of all things tells much that
is not needed, so there the other ways come first, until the sum was not whole four times. -/
def swaps (s : Search C) (rs : List Rest) : Search C :=
  rs.foldl (init := s) fun (s : Search C) (r : Rest) => match (s.work.graph.nodes[r.sum]? : Option Node) with
    | some (.fold .sum 0 _ _ _ a) =>
        if !s.doubted.contains r.sum || r.rest == (0 : Int) || s.swapped.any (fun w => w.one == r.sum || w.two == r.sum)
        then s
        else
          let own := inside s.work a
          let others := own.isEmpty && !(s.work.infos.look a).free.isEmpty && 4 ≤ (s.doubted[r.sum]?).elim 0 id
          let inner := if !others then own else s.told.binders.toList.flatMap fun b =>
            if b.kind matches .quant .all && b.level == 0 && s.told.root b.var == r.place &&
              (s.work.infos.look b.node).free.isEmpty then comparedWith s.work b.body a else []
          inner.foldl (init := s) fun s i =>
            if s.swapped.any fun w => w.sum == r.sum && w.inner == i then s
            else match s.picked (.swap r.sum i) with
              | (s, [one, two]) => { s with swapped := ⟨r.sum, i, one, two⟩ :: s.swapped }
              | _ => s
    | _ => s

/-- What a sum that was summed the other way round is held against: before, another one that the inner sums make it
of; and after, one over the same. -/
def held (s : Search C) (rs : List Rest) : List Mix :=
  s.swapped.flatMap fun w =>
    let of := fun (i : Nat) => rs.find? (·.sum == i)
    let against := fun (a : Rest) (more : List (Int × Rest)) => rs.filterMap fun b =>
      let x : Mix := ⟨[(1, a), (-1, b)] ++ more, a.place⟩
      if b.place == a.place && b.sum != a.sum && more.all (·.2.sum != b.sum) && b.reads.within a.reads &&
        x.rest != 0 && x.adds.all (· == 0) then some x else none
    (match of w.sum, of w.one with
      | some a, some c => if a.place != c.place || c.adds.all (· == 0) then []
          else against a [(1, c)] ++ against a [(-1, c)]
      | _, _ => []) ++ (match of w.two with
      | some a => against a []
      | none => [])

/-- Whether a condition holds for one value of a level at most: that of a closed part. -/
def one (W : Work) (l : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, c => match (W.graph.nodes[c]? : Option Node) with
    | some (.app .and [a, b]) => one W l fuel a || one W l fuel b
    | some (.app .eq [a, b]) =>
        (Told.isVar W l a && (W.infos.look b).free.isEmpty) || (Told.isVar W l b && (W.infos.look a).free.isEmpty)
    | _ => false

/-- A sum to which one value adds at most. -/
def single (W : Work) (i : Nat) : Bool := match (W.graph.nodes[i]? : Option Node) with
  | some (.fold .sum l _ _ c a) => one W l 8 c || match (W.graph.nodes[a]? : Option Node) with
      | some (.app .ite [c, _, z]) => one W l 8 c && W.graph.nodes[z]? == some (.int 0)
      | _ => false
  | _ => false

end Tazuna.Prove.Search
