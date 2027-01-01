import Tazuna.Prove.Answer
import Tazuna.Smt.Clash
import Tazuna.Prove.State
import Tazuna.Prove.Talk
import Tazuna.Prove.Told

/-! The search. The solver fills in the things named so far. Every binder is read over just those;
where one is broken, one more thing is said of it, and a new thing gets a name only where none that is
there will do. Then the solver is asked again.

A sum is what the things named add and a rest. That nothing is left is a guess, tried first, so that a
state comes out small; where it cannot be, what is left has a member, and that is named.

Nothing here is trusted. A proof is the solver's answer to the script of the picks, and a state is run
before it is shown. -/

namespace Tazuna.Prove

open Tazuna.Core Tazuna.Smt Tazuna.Ask

/-- Where the search stops. They count what is done and not how long it takes, so every machine stops
at the same place. -/
structure Limits where
  rounds : Nat := 100
  picks : Nat := 2000
  /-- the most items a list or a bag of a state may have -/
  items : Nat := 50
  /-- how much the solver may work on one answer, by its own count -/
  work : Nat := 10000000
  deriving Repr

/-- Why there is neither a proof nor a state, with the limit that was reached. -/
inductive Why where
  /-- so many times was more said and the solver asked again -/
  | rounds (most : Nat)
  /-- so many things were said -/
  | things (most : Nat)
  /-- every state has a list or a bag with more items than this -/
  | items (most : Nat)
  /-- the solver says that it does not know, which it does after so much work of its own -/
  | noAnswer (work : Nat)
  /-- the solver says something else than it was asked -/
  | unread
  /-- the solver has a state in which nothing is broken, and run it is none -/
  | unconfirmed
  deriving Repr, BEq

/-- Where this is no answer to go on with. -/
def Why.of (limits : Limits) : Option Verdict → Why
  | some .unknown => .noAnswer limits.work
  | _ => .unread

/-- What is guessed so that a state is small, and never part of a proof: that these sums, each so many
times, are together what they add at these values. With no sums it is that the lists of these lengths are short. -/
structure Guess where
  sums : List (Int × Nat)
  values : List Nat
  deriving BEq, Hashable

/-- A sum that was summed the other way round. -/
structure Swapped where
  sum : Nat
  inner : Nat
  /-- the inner sum, summed over the values of the outer one -/
  one : Nat
  /-- the same the other way round -/
  two : Nat

structure Search (C : Interp → Asn → Prop) where
  said : Said C
  picks : Array Pick := #[]
  told : Told := {}
  /-- the binders said at a part -/
  done : Std.HashSet (Nat × Nat) := ∅
  reached : Std.HashSet Nat := ∅
  /-- the binders that go by another, and the lengths that go by a sum -/
  alias : Std.HashMap Nat Nat := ∅
  /-- the sums that cannot all be whole, as the solver said last -/
  clash : List Nat := []
  /-- the sums that could not be whole, and how often -/
  doubted : Std.HashMap Nat Nat := ∅
  swapped : List Swapped := []
  guesses : List (Nat × Guess) := []
  tried : Std.HashSet Guess := ∅
  rounds : Nat := 0
  /-- each body that was said at a part, and what it became -/
  images : Std.HashMap (Nat × Nat) Nat := ∅

namespace Search

variable {C : Interp → Asn → Prop}

def work (s : Search C) : Work := s.said.work

/-- A pick that says that a part is another one, left out where it says nothing. -/
def rename (s : Search C) (p : Pick) (i : Nat) : Search C :=
  let said := s.said.pick p
  if said.said.length == s.said.said.length then s
  else
    let s := { s with said, picks := s.picks.push p }
    match (said.said.head?.bind (s.work.graph.nodes[·]?) : Option Node), p with
    | some (.app .eq [j, _]), .count _ | some (.app .eq [_, j]), _ =>
        { s with alias := s.alias.insert i j }
    | _, _ => s

/-- Says what is new of what is said. A closed binder further in goes by the name of the same one at the
outermost level, so that sums can be held against each other. -/
def tell (s : Search C) (old : Nat) : Search C := go 100 old s
where
  go : Nat → Nat → Search C → Search C
    | 0, _, s => s
    | fuel + 1, old, s =>
      let W := s.work
      let bs := s.told.binders.size
      let new := s.said.said.take (s.said.said.length - old)
      let s := { s with told := new.reverse.foldl (·.say W) s.told }
      let inner := (s.told.binders.extract bs s.told.binders.size).toList.filterMap fun b =>
        if b.level != 0 && (W.infos.look b.node).free.isEmpty &&
          !(b.kind matches .quant .that) then some b.node else none
      if inner.isEmpty then s
      else
        let old := s.said.said.length
        go fuel old (inner.foldl (fun s i => s.rename (.outermost i) i) s)

def start (said : Said C) : Search C := tell { said } 0

/-- One more pick. -/
def pick (s : Search C) (p : Pick) : Search C :=
  let old := s.said.said.length
  tell { s with said := s.said.pick p, picks := s.picks.push p } old

/-- One more pick, which says that a part is another one. -/
def renamed (s : Search C) (p : Pick) (i : Nat) : Search C :=
  tell (s.rename p i) s.said.said.length

/-! ## The state found -/

/-- The values that stand at each place, each with the parts that are worth it. -/
structure Things where
  at_ : Std.HashMap Nat (Array (SVal × List Nat)) := ∅
  /-- the numbers that are compared, two and two -/
  numbers : Array (Nat × Nat) := #[]
  found : Found

def Things.of (T : Things) (t : Told) (b : Binder) : Array (SVal × List Nat) :=
  match T.at_[t.root b.var]? with
  | some xs => xs
  | none => #[]

private def another (k : SVal) : Option (List SVal) → Option (List SVal)
  | none => some [k]
  | some ks => some (if ks.contains k then ks else ks ++ [k])

private def worthOf (v : SVal) (i : Nat) (xs : Option (Array (SVal × List Nat))) :
    Option (Array (SVal × List Nat)) :=
  let xs := xs.elim #[] id
  some <| match xs.findIdx? (·.1 == v) with
    | some k => xs.modify k fun (v, is) => (v, if is.contains i then is else is ++ [i])
    | none => xs.push (v, [i])

def things (s : Search C) (vals : List (Nat × SVal)) : Things :=
  let t := s.told
  let W := s.work
  let N := s.said.said.reverse.foldl (init := { found := { given := .ofList vals } })
    fun N i => need W t.number i N
  let given := N.parts.foldl (init := (∅ : Std.HashMap Nat SVal)) fun m i =>
    match N.found.given[i]? with | some v => m.insert i v | none => m
  let valueOf := fun (i : Nat) (m : Found) => worth W t.number i [] m
  let start := (List.range t.terms.size).foldl (init := ((∅ : Std.HashMap Nat (Array (SVal × List Nat))), N.found))
    fun s p => ((t.terms[p]?).elim #[] id).foldl (init := s) fun (at_, m) i =>
      let (v, m) := valueOf i m
      (at_.alter (t.root p) (worthOf v i), m)
  -- what the solver took for a value that a condition holds for
  let start := t.binders.foldl (init := start) fun (at_, m) b =>
    if (b.kind matches .quant .that) && N.marks.contains b.node then
      let (v, m) := valueOf b.node m
      (at_.alter (t.root b.var) (worthOf v b.node), m)
    else (at_, m)
  let (at_, _, fresh) := N.parts.foldl (init := (start.1, start.2, ({ given } : Found)))
    fun (at_, m, fresh) i => match W.graph.nodes[i]? with
      | some (.at f as) =>
          let n := (t.number[f]?).elim 0 id
          let (vs, at_, m) := as.zipIdx.foldr (init := ([], at_, m)) fun (a, j) (vs, at_, m) =>
            let (v, m) := valueOf a m
            (v :: vs, match t.argument[(n, j)]? with
              | some p => at_.alter (t.root p) (worthOf v a)
              | none => at_, m)
          let (v, m) := valueOf i m
          let fresh := { fresh with
            rows := fresh.rows.insertIfNew (n, vs) v, rest := fresh.rest.insertIfNew (n, vs.dropLast) v }
          (at_, m, match f, vs.getLast? with
            | .keys .., some k => if v.toBool then
                { fresh with keys := fresh.keys.alter (n, vs.dropLast) (another k) }
              else fresh
            | _, _ => fresh)
      | _ => (at_, m, fresh)
  -- a thing is made of what the solver says of these, also where nothing said hangs on them
  let fresh := t.terms.foldl (init := fresh) fun m is => is.foldl (init := m) fun m i =>
    (Told.leaves W i).foldl (init := m) fun m j => match (W.graph.nodes[j]? : Option Node), N.found.given[j]? with
      | some (.at f []), some v =>
          let n := (t.number[f]?).elim 0 id
          { m with given := m.given.insert j v, rows := m.rows.insertIfNew (n, []) v }
      | _, _ => m
  let isNumber := fun (i : Nat) => (W.infos.look i).srt == some .int
  let numbers := N.parts.filterMap fun i => match (W.graph.nodes[i]? : Option Node) with
    | some (.app .eq [a, b]) | some (.app .le [a, b]) | some (.app .lt [a, b]) =>
        if isNumber a && isNumber b then some (a, b) else none
    | _ => none
  let T : Things := { at_, numbers, found := fresh }
  { T with found.things := t.binders.foldl (init := ∅) fun m b =>
      m.insert b.node ((T.of t b).map (·.1)) }

/-- Finds the bodies that were said at a thing since they were last looked for. -/
def look (s : Search C) (T : Things) : Search C :=
  s.told.binders.foldl (init := s) fun s b =>
    if s.alias.contains b.node then s
    else
      let bodies := b.body :: match b.kind with | .fold _ a => [a] | .quant _ => []
      (T.of s.told b).foldl (init := s) fun s (_, is) =>
        is.foldl (init := s) fun s t =>
          if bodies.all fun i => s.images.contains (i, t) then s
          else match bodies.foldlM (init := ([], (∅ : Std.HashMap Nat Nat))) fun (js, m) i =>
              (image s.work b.level t i m).map fun (j, m) => ((i, j) :: js, m) with
            | some (js, _) => { s with images := js.foldl (fun m (i, j) => m.insert (i, t) j) s.images }
            | none => s

/-- What a body is worth at a thing: as the solver has it where it was said there. -/
def at1 (s : Search C) (level body : Nat) (thing : SVal × List Nat) (m : Found) : SVal × Found :=
  match thing.2.findSome? fun t => s.images[(body, t)]? with
  | some i => worth s.work s.told.number i [] m
  | none => worth s.work s.told.number body [(level, thing.1)] m

/-! ## What is broken -/

structure Review (C : Interp → Asn → Prop) where
  search : Search C
  found : Found
  /-- what to pick, from the last -/
  picks : List Pick := []

/-- Reads a binder the solver gave a value to over the things. -/
def review (T : Things) (r : Review C) (b : Binder) : Review C :=
  let s := r.search
  let xs := T.of s.told b
  match r.found.given[b.node]? with
  | none => r
  | some value =>
    if s.alias.contains b.node then r
    else match b.kind with
      | .quant .that => r
      | .quant q =>
        let every := q matches .all
        let ((some_, fresh), m) := xs.foldl (init := ((false, []), r.found)) fun ((some_, new), m) x =>
          let old := x.2.any fun i => s.done.contains (b.node, i)
          if some_ && old then ((some_, new), m)
          else
            let (y, m) := s.at1 b.level b.body x m
            if y.toBool == every then ((some_, new), m)
            else ((true, if old || !new.isEmpty then new else x.2.take 1), m)
        if value.toBool == every then
          { search := { s with done := fresh.foldl (fun d i => d.insert (b.node, i)) s.done }
            found := m, picks := (fresh.map (.at b.node)) ++ r.picks }
        else if some_ || s.reached.contains b.node then { r with found := m }
        else { search := { s with reached := s.reached.insert b.node }, found := m,
               picks := .reached b.node :: r.picks }
      | .fold .least a =>
        let ((least, below), m) := xs.foldl (init := (((none : Option Int), []), r.found))
          fun ((least, below), m) t =>
            let (x, m) := s.at1 b.level b.body t m
            if x.toBool then
              let (k, m) := s.at1 b.level a t m
              let below := if k.toInt < value.toInt && below.isEmpty then t.2.take 1 else below
              ((some (least.elim k.toInt (min k.toInt)), below), m)
            else ((least, below), m)
        let new := below.filter fun i => !s.done.contains (b.node, i)
        if !new.isEmpty then
          { search := { s with done := new.foldl (fun d i => d.insert (b.node, i)) s.done }
            found := m, picks := (new.map (.at b.node)) ++ r.picks }
        else if value.toInt == least.elim 0 id || s.reached.contains b.node then { r with found := m }
        else { search := { s with reached := s.reached.insert b.node }, found := m,
               picks := .reached b.node :: r.picks }
      | .fold .sum _ => r

/-! ## Sums -/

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

/-- The condition a `differ` holds its other value for: that the sums are less. -/
def lessOf (s : Search C) : Option Nat := match s.said.said.head?.bind (s.work.graph.nodes[·]?) with
  | some (.app .imp [x, _]) => some x
  | _ => none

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
def compared (s : Search C) (T : Things) (rs : List Rest) (m : Found) : List Mix × Found :=
  T.numbers.foldl (init := ([], m)) fun (xs, m) (a, b) =>
    let (l, m) := s.linear a 1 m []
    let (l, m) := s.linear b (-1) m l
    let found := l.reverse.filterMap fun (k, i) =>
      if k == 0 then none else (rs.find? (·.sum == i)).map ((k, ·))
    let places := found.foldl (init := ([] : List Nat)) fun ps (_, r) =>
      if ps.contains r.place then ps else ps ++ [r.place]
    (xs ++ places.filterMap fun p =>
      let sums := found.filter (·.2.place == p)
      if sums.length < 2 then none else some ⟨sums, p⟩, m)

/-- Says when sums together are not what the things named add, that there is one more thing then, and
guesses that they are. -/
def hold (T : Things) (s : Search C) (x : Mix) : Search C :=
  let g : Guess := ⟨x.sums.map fun (k, r) => (k, r.sum), adding T x.place x.adds⟩
  if s.tried.contains g then s
  else
    let n := s.tried.size
    let s := { s with tried := s.tried.insert g }
    let s := s.pick (.differ g.sums g.values)
    let less := s.lessOf
    let s := s.pick (.differ (g.sums.map fun (k, i) => (-k, i)) g.values)
    match less, s.lessOf with
    | some x, some y =>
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
            else
              let said := s.said.pick (.swap r.sum i)
              if said.said.length == s.said.said.length then s
              else match (said.said.head?.bind (said.work.graph.nodes[·]?) : Option Node) with
                | some (.app .eq [one, two]) =>
                    { s.pick (.swap r.sum i) with swapped := ⟨r.sum, i, one, two⟩ :: s.swapped }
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

/-- What is said of lengths and of sums over indexes, once, where the things named are not all. -/
def lengths (s : Search C) (T : Things) (rs : List Rest) (m : Found) : Search C :=
  let s := rs.foldl (init := s) fun s r =>
    if r.rest != 0 && s.told.behind.contains r.sum then s.renamed (.shift r.sum) r.sum else s
  s.told.bounds.foldl (init := s) fun s b =>
    let n := (worth s.work s.told.number b.upto [] m).1.toInt
    let xs := match T.at_[s.told.root b.var]? with | some xs => xs | none => #[]
    if s.alias.contains b.upto || n ≤ (xs.filter fun (v, _) => 0 ≤ v.toInt && v.toInt < n).size then s
    else s.renamed (.count b.upto) b.upto

/-! ## Where nothing is broken and the state is none -/

/-- A value the solver took for one that a condition holds for, and that is not, where a thing named
is; and an index or a key for a binder that has none. -/
def last (T : Things) (r : Review C) (b : Binder) : Review C :=
  let s := r.search
  match b.kind, r.found.given[b.node]? with
  | .quant .that, some w =>
      let (x, m) := worth s.work s.told.number b.body [(b.level, w)] r.found
      if x.toBool then { r with found := m }
      else
        let (new, m) := (T.of s.told b).foldl (init := ([], m)) fun (new, m) (v, is) =>
          if is.any fun i => s.done.contains (b.node, i) then (new, m)
          else
            let (x, m) := s.at1 b.level b.body (v, is) m
            (if x.toBool then is.take 1 ++ new else new, m)
        { search := { s with done := new.foldl (fun d i => d.insert (b.node, i)) s.done }
          found := m, picks := (new.map (.at b.node)) ++ r.picks }
  | .quant _, some _ =>
      if s.reached.contains b.node || s.alias.contains b.node || !(T.of s.told b).isEmpty then r
      else { r with search := { s with reached := s.reached.insert b.node },
                    picks := .reached b.node :: r.picks }
  | _, _ => r

def made (r : Review C) : Search C := r.picks.reverse.foldl pick r.search

end Search

/-! ## The rounds -/

/-- A state of the unknowns that Lean ran, and it breaks what is asked. -/
def Breaks (us : Unknowns) (breaks : Env Run us.tys → Bool) (e : Env Run us.tys) : Prop := EnvHas e ∧ breaks e = true

def breaks? (us : Unknowns) (breaks : Env Run us.tys → Bool) (e : Env Run us.tys) : Option (PLift (Breaks us breaks e)) :=
  if h : allBelong e = true ∧ breaks e = true then some ⟨has_of_allBelong h.1, h.2⟩ else none

/-- An answer that is no proof. -/
inductive NoProof (us : Unknowns) (breaks : Env Run us.tys → Bool) where
  | «open» (state : Env Run us.tys) (h : Breaks us breaks state)
  | gaveUp (why : Why)

inductive End (us : Unknowns) (breaks : Env Run us.tys → Bool) where
  /-- the solver says `unsat` with these picks -/
  | unsat
  | noProof (how : NoProof us breaks)

/-- How much it took. -/
structure Cost where
  rounds : Nat := 0
  picks : List Pick := []
  parts : Nat := 0

structure Ended (us : Unknowns) (breaks : Env Run us.tys → Bool) where
  how : End us breaks
  said : Said (us.question breaks)
  cost : Cost

section

variable (limits : Limits) (us : Unknowns) (breaks : Env Run us.tys → Bool)

/-- Asks for a verdict under the guesses that are not known to be wrong. -/
def verdict {C : Interp → Asn → Prop} : Nat → Search C → Talk (Search C × Option Verdict)
  | 0, s => return (s, none)
  | fuel + 1, s => do
      let names := " ".intercalate (s.guesses.map fun (n, _) => s!"g{n}")
      let (lines, told) := s.told.flush
      let s := { s with told, rounds := s.rounds + 1 }
      match verdict? (← .ask s!"{lines}(check-sat-assuming ({names}))\n" .done) with
      | some .unsat =>
          if s.guesses.isEmpty then return (s, some .unsat)
          match guesses? (← .ask "(get-unsat-assumptions)\n" .done) with
          | some [] => return (s, some .unsat)
          | some wrong =>
              let (bad, good) := s.guesses.partition fun (n, _) => wrong.contains n
              -- that the lists are short is the last to go
              let (short, bad) := bad.partition (·.2.sums.isEmpty)
              let good := if bad.isEmpty then good else short ++ good
              let clash := bad.flatMap fun (_, g) => g.sums.map (·.2)
              verdict fuel { s with
                guesses := (bad.drop 1) ++ good, clash := clash ++ s.clash
                doubted := clash.foldl (fun m i => m.alter i fun n => some (n.elim 1 (· + 1))) s.doubted }
          | none => return (s, none)
      | v => return (s, v)

/-- Guesses that each list has two items at most, where a search goes on for long. The solver may take a list for
as long as it likes, and then no guess about what is left of a sum over it holds. -/
def Search.short {C : Interp → Asn → Prop} (s : Search C) : Search C :=
  if s.rounds < 60 then s
  else s.told.bounds.foldl (init := s) fun s b =>
    let g : Guess := ⟨[], [b.upto]⟩
    if s.tried.contains g || s.told.written[b.upto]? != some true ||
      (s.work.graph.nodes[b.upto]? matches some (.int _)) then s
    else
      let n := s.tried.size
      { s with
        tried := s.tried.insert g, guesses := (n, g) :: s.guesses
        told := (s.told.line s!"(declare-const g{n} Bool)").line s!"(assert (=> g{n} (<= s{b.upto} 2)))" }

/-- What to say next, in a state where something is broken: none where nothing is left to say. -/
def next {C : Interp → Asn → Prop} (s : Search C) (T : Search.Things) : Option (Search C) :=
  let s := s.look T
  let bs := s.told.binders
  let r := bs.foldl (Search.review T) ⟨s, T.found, []⟩
  if !r.picks.isEmpty then some (Search.made r)
  else
    let rs := r.search.rests T r.found
    let s := r.search.lengths T rs r.found
    let n := s.picks.size
    if n != r.search.picks.size then some s
    else
      let ones := (rs.filter (·.rest != 0)).map fun r => (⟨[(1, r)], r.place⟩ : Search.Mix)
      let s := (ones.filter fun x => x.sums.any (Search.single s.work ·.2.sum)).foldl (Search.hold T) s
      if s.picks.size != n then some s else
      let (xs, m) := s.compared T rs r.found
      let xs := xs.filter fun x => x.rest != 0 && x.sums.all fun (_, r) => s.doubted.contains r.sum
      let s := s.swaps rs
      if s.picks.size != n then some s else
      let s := (s.held rs).foldl (Search.hold T) s
      if s.picks.size != n then some s else
      let s := { (xs ++ s.pairs rs).foldl (Search.hold T) s with clash := [] }
      if s.picks.size != n then some s
      else
        let s := ones.foldl (Search.hold T) s
        if s.picks.size != n then some s
        else
          let r := bs.foldl (Search.last T) ⟨s, m, []⟩
          if r.picks.isEmpty then none else some (Search.made r)

def rounds : Nat → Search (us.question breaks) → Talk (Ended us breaks)
  | 0, s => return ended s (.noProof <| .gaveUp (.rounds limits.rounds))
  | fuel + 1, s => do
      if s.picks.size > limits.picks then return ended s (.noProof <| .gaveUp (.things limits.picks))
      let s := s.short
      let (s, v) ← verdict (s.guesses.length + 1) s
      match v with
      | some .unsat => return ended s .unsat
      | some .sat =>
          let names := " ".intercalate (s.told.shown.toList.map fun i => s!"s{i}")
          let printed ← .ask (if names.isEmpty then "" else s!"(get-value ({names}))\n") .done
          let some vals := if names.isEmpty then some [] else values? printed
            | return ended s (.noProof <| .gaveUp .unread)
          let T := s.things vals
          let state := stateOf s.told.number T.found limits.items us
          match state.bind fun e =>
              (breaks? us breaks e).map fun h => (⟨e, h⟩ : Σ e, PLift (Breaks us breaks e)) with
          | some ⟨e, h⟩ => return ended s (.noProof <| .open e h.down)
          | none => match next s T with
            | some s' => rounds fuel s'
            | none => return ended s (.noProof <| .gaveUp (if state.isSome then .unconfirmed else .items limits.items))
      | v => return ended s (.noProof <| .gaveUp (.of limits v))
where
  ended (s : Search (us.question breaks)) (how : End us breaks) : Ended us breaks :=
    ⟨how, s.said, ⟨s.rounds, s.picks.toList, s.work.graph.size⟩⟩

end

/-- How a question ends. -/
inductive Outcome (us : Unknowns) (breaks : Env Run us.tys → Bool) where
  | proved
  | noProof (how : NoProof us breaks)

/-- Asks the script of all that is said, alone. -/
@[irreducible] def settle {us : Unknowns} {breaks : Env Run us.tys → Bool} (said : Said (us.question breaks)) (cost : Cost)
    (otherwise : Option Verdict → Talk (Outcome us breaks × Cost)) :
    Talk (Outcome us breaks × Cost) :=
  match h : text said.script with
  | none => otherwise none
  | some t => .settle _ t h fun
    | some .unsat => return (.proved, cost)
    | v => otherwise v

def looked (limits : Limits) (us : Unknowns) (breaks : Env Run us.tys → Bool) (said : Said (us.question breaks)) :
    Talk (Outcome us breaks × Cost) := do
  let e ← rounds limits us breaks limits.rounds (Search.start said)
  match e.how with
  | .noProof how => return (.noProof how, e.cost)
  | .unsat => settle e.said e.cost fun v => return (.noProof <| .gaveUp (.of limits v), e.cost)

/-- **The answer to a question**, as a function of what the solver says. Where it is `led`, what is said is most often
enough, and is settled before anything is looked for. -/
def prove (limits : Limits) (us : Unknowns) (breaks : Env Run us.tys → Bool) (said : Said (us.question breaks))
    (led : Bool := false) : Talk (Outcome us breaks × Cost) :=
  if said.clash then return (.proved, {})
  else if led then settle said {} fun _ => looked limits us breaks said
  else looked limits us breaks said

end Tazuna.Prove
