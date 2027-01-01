import Tazuna.Prove.Sums
import Tazuna.Smt.Clash

/-! The rounds of a search: the solver gives values to the things named so far, and where they make no state that breaks
what is asked, something more is said and it is asked again.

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

/-- A state of the unknowns that Lean ran, and it breaks what is asked. -/
def Breaks (us : Unknowns) (breaks : Env Run us.tys → Bool) (e : Env Run us.tys) : Prop := EnvHas e ∧ breaks e = true

def breaks? (us : Unknowns) (breaks : Env Run us.tys → Bool) (e : Env Run us.tys) : Option (PLift (Breaks us breaks e)) :=
  if h : allBelong e = true ∧ breaks e = true then some ⟨has_of_allBelong h.1, h.2⟩ else none

/-- An answer that is no proof. -/
inductive NoProof (us : Unknowns) (breaks : Env Run us.tys → Bool) where
  | «open» (state : Env Run us.tys) (h : Breaks us breaks state)
  | gaveUp (why : Why)

/-- How a question ends. -/
inductive Outcome (us : Unknowns) (breaks : Env Run us.tys → Bool) where
  /-- with what was picked for it -/
  | proved (picks : List Pick)
  | noProof (how : NoProof us breaks)

/-- How much it took. -/
structure Cost where
  rounds : Nat := 0
  picks : Nat := 0
  parts : Nat := 0

def Search.cost {C : Interp → Asn → Prop} (s : Search C) : Cost := ⟨s.rounds, s.picks.size, s.work.graph.size⟩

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

/-- A state that the solver gave, in which nothing that was said is broken, and what is left of each sum there. -/
structure Calm (C : Interp → Asn → Prop) where
  search : Search C
  things : Search.Things
  found : Found
  rests : List Search.Rest

namespace Calm

variable {C : Interp → Asn → Prop}

/-- What is said of lengths and of sums over indexes, once, where the things named are not all. -/
def lengths (c : Calm C) : Search C :=
  let s := c.rests.foldl (init := c.search) fun s r =>
    if r.rest != 0 && s.told.behind.contains r.sum then s.renamed (.shift r.sum) r.sum else s
  s.told.bounds.foldl (init := s) fun s b =>
    let n := (worth s.work s.told.number b.upto [] c.found).1.toInt
    let xs := match c.things.at_[s.told.root b.var]? with | some xs => xs | none => #[]
    if s.alias.contains b.upto || n ≤ (xs.filter fun (v, _) => 0 ≤ v.toInt && v.toInt < n).size then s
    else s.renamed (.count b.upto) b.upto

/-- Each sum that is not whole, held alone. -/
private def alone (c : Calm C) : List Search.Mix := (c.rests.filter (·.rest != 0)).map fun r => ⟨[(1, r)], r.place⟩

private def hold (c : Calm C) (xs : List Search.Mix) (s : Search C := c.search) : Search C := xs.foldl (Search.hold c.things) s

/-- Those to which one value adds at most: nothing is to be had from others. -/
def single (c : Calm C) : Search C :=
  c.hold (c.alone.filter fun x => x.sums.any (Search.single c.search.work ·.2.sum))

def swaps (c : Calm C) : Search C := c.search.swaps c.rests

/-- Those that were summed the other way round, against others. -/
def swapped (c : Calm C) : Search C := c.hold (c.search.held c.rests)

/-- Sums together: as something said compares them, and two and two. -/
def together (c : Calm C) : Search C :=
  let xs := c.search.compared c.things c.rests c.found
  c.hold (xs.filter (fun x => x.rest != 0 && x.sums.all fun (_, r) => c.search.doubted.contains r.sum) ++ c.search.pairs c.rests)

def each (c : Calm C) : Search C := c.hold c.alone

/-- A value the solver took for one that a condition holds for, and that is not, where a thing named
is; and an index or a key for a binder that has none. -/
private def missed (T : Search.Things) (r : Search.Review C) (b : Binder) : Search.Review C :=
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

/-- What the state lacks where no sum is broken either. -/
def last (c : Calm C) : Search C :=
  Search.made (c.search.told.binders.foldl (missed c.things) ⟨c.search, c.found, []⟩)

/-- **What may be said next, in this order**: the first that says something is what is said. -/
def ways : List (Calm C → Search C) := [lengths, single, swaps, swapped] ++
  -- which sums clash is asked by `together`, and is out of date after it
  [together, each, last].map fun way c => { way c with clash := [] }

end Calm

/-- What to say next, in a state where something is broken: none where nothing is left to say. -/
def next {C : Interp → Asn → Prop} (s : Search C) (T : Search.Things) : Option (Search C) :=
  let s := s.look T
  let r := s.told.binders.foldl (Search.review T) ⟨s, T.found, []⟩
  if !r.picks.isEmpty then some (Search.made r)
  else
    let c : Calm C := ⟨r.search, T, r.found, r.search.rests T r.found⟩
    Calm.ways.findSome? fun way =>
      let s := way c
      if s.picks.size == c.search.picks.size then none else some s

/-- Round after round. With no answer the solver says `unsat` of all that is said then. -/
def rounds : Nat → Search (us.question breaks) → Talk (Search (us.question breaks) × Option (NoProof us breaks))
  | 0, s => return (s, some <| .gaveUp (.rounds limits.rounds))
  | fuel + 1, s => do
      if s.picks.size > limits.picks then return (s, some <| .gaveUp (.things limits.picks))
      let s := s.short
      let (s, v) ← verdict (s.guesses.length + 1) s
      match v with
      | some .unsat => return (s, none)
      | some .sat =>
          let names := " ".intercalate (s.told.shown.toList.map fun i => s!"s{i}")
          let printed ← .ask (if names.isEmpty then "" else s!"(get-value ({names}))\n") .done
          let some vals := if names.isEmpty then some [] else values? printed
            | return (s, some <| .gaveUp .unread)
          let T := s.things vals
          let state := stateOf s.told.number T.found limits.items us
          match state.bind fun e =>
              (breaks? us breaks e).map fun h => (⟨e, h⟩ : Σ e, PLift (Breaks us breaks e)) with
          | some ⟨e, h⟩ => return (s, some <| .open e h.down)
          | none => match next s T with
            | some s' => rounds fuel s'
            | none => return (s, some <| .gaveUp (if state.isSome then .unconfirmed else .items limits.items))
      | v => return (s, some <| .gaveUp (.of limits v))

end

section

variable {us : Unknowns} {breaks : Env Run us.tys → Bool}

/-- Asks the script of all that is said, alone. -/
@[irreducible] def settle (said : Said (us.question breaks)) (picks : List Pick) (cost : Cost)
    (otherwise : Option Verdict → Talk (Outcome us breaks × Cost)) : Talk (Outcome us breaks × Cost) :=
  match h : text said.script with
  | none => otherwise none
  | some t => .settle _ t h fun
    | some .unsat => return (.proved picks, cost)
    | v => otherwise v

/-- What the solver is not needed for. -/
def glance? (said : Said (us.question breaks)) : Option (Outcome us breaks) :=
  if said.clash then some (.proved []) else none

def looked (limits : Limits) (us : Unknowns) (breaks : Env Run us.tys → Bool) (said : Said (us.question breaks)) :
    Talk (Outcome us breaks × Cost) := do
  let (s, how) ← rounds limits us breaks limits.rounds (Search.start said)
  match how with
  | some how => return (.noProof how, s.cost)
  | none => settle s.said s.picks.toList s.cost fun v => return (.noProof <| .gaveUp (.of limits v), s.cost)

/-- **The answer to a question**, as a function of what the solver says. Where it is `led`, what is said is most often
enough, and is settled before anything is looked for. -/
def prove (limits : Limits) (us : Unknowns) (breaks : Env Run us.tys → Bool) (said : Said (us.question breaks))
    (led : Bool := false) : Talk (Outcome us breaks × Cost) :=
  if led then settle said [] {} fun _ => looked limits us breaks said
  else looked limits us breaks said

end

end Tazuna.Prove
