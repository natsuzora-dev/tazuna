import Tazuna.Prove.Answer
import Tazuna.Prove.State
import Tazuna.Prove.Talk
import Tazuna.Prove.Told

/-! What a search knows, and how it reads the values that the solver gives: every binder over just the things named so
far. Where one is broken, one more thing is said of it, and a new thing gets a name only where none that is there will
do. -/

namespace Tazuna.Prove

open Tazuna.Core Tazuna.Smt Tazuna.Ask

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
def rename (s : Search C) (p : Pick) (i : Nat) : Search C := match s.said.picked p with
  | none => s
  | some (said, parts) => { s with said, picks := s.picks.push p, alias := parts.foldl (·.insert i) s.alias }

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

/-- One more pick, and the parts that it is about. -/
def picked (s : Search C) (p : Pick) : Search C × List Nat :=
  let (said, parts) := (s.said.picked p).elim (s.said, []) id
  (tell { s with said, picks := s.picks.push p } s.said.said.length, parts)

def pick (s : Search C) (p : Pick) : Search C := (s.picked p).1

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

def made (r : Review C) : Search C := r.picks.reverse.foldl pick r.search

end Search

end Tazuna.Prove
