import Tazuna.Smt.Script
import Tazuna.Smt.Text
import Std.Data.HashSet
import Tazuna.Prove.Model

/-! What the solver has been told so far, and what is known of each binder.

The script grows with the picks, and only what is new is written. The names are those of the script
`Said.script` makes; the final question is that script itself, asked anew. -/

namespace Tazuna.Prove

open Tazuna.Smt

/-- Walks what a part is made of. `enter` says whether to go on to the parts it names. -/
def walk {σ : Type} (G : Graph) (enter : σ → Nat → Node → σ × Bool) (i : Nat) (s : σ) : σ :=
  if h : i < G.size then
    let n := G.nodes[i]
    let (s, on) := enter s i n
    if on then
      n.kids.attach.foldl (init := s) fun s ⟨j, hj⟩ =>
        have := G.below i n (Layers.getElem?_eq_getElem h) j hj
        walk G enter j s
    else s
  else s
  termination_by i

inductive BinderKind where
  | quant (q : Quant)
  | fold (g : Fold) (amount : Nat)

structure Binder where
  node : Nat
  kind : BinderKind
  level : Nat
  srt : Srt
  /-- the condition, or what a quantifier is over -/
  body : Nat
  /-- its variable, among the places a value may stand -/
  var : Nat

/-- A variable that is an index: from zero up to this part. -/
structure Bound where
  upto : Nat
  var : Nat
  deriving BEq

structure Told where
  /-- the parts that are read from what is said, under binders as well -/
  live : Array Bool := #[]
  written : Array Bool := #[]
  fns : Array FSym := #[]
  number : Std.HashMap FSym Nat := ∅
  dts : Std.HashMap Alts Nat := ∅
  /-- lines not sent yet -/
  lines : Array String := #[]
  /-- the parts whose values are asked for -/
  shown : Array Nat := #[]
  isShown : Std.HashSet Nat := ∅
  /-- Places where a value may stand: each variable, each argument of each function. Those a variable
  stands in are one, each pointing to an earlier one of its own. -/
  up : Array Nat := #[]
  argument : Std.HashMap (Nat × Nat) Nat := ∅
  /-- the closed parts that the variable at a place is held against -/
  terms : Array (Array Nat) := #[]
  /-- the place of the indexes below a number, by each thing the number is made of: where that is a function, such
  as the length of the list in a row, its number, whatever it is given -/
  indexes : Std.HashMap (Bool × Nat) Nat := ∅
  binders : Array Binder := #[]
  bounds : Array Bound := #[]
  /-- the sums over indexes that read an item further to the front -/
  behind : Std.HashSet Nat := ∅

namespace Told

/-! ## Places -/

def root (t : Told) (p : Nat) : Nat := go t p p
where
  go (t : Told) : Nat → Nat → Nat
    | 0, p => p
    | fuel + 1, p => match t.up[p]? with
      | some q => if q = p then p else go t fuel q
      | none => p

def join (t : Told) (p q : Nat) : Told :=
  let (p, q) := (t.root p, t.root q)
  { t with up := t.up.setIfInBounds (max p q) (min p q) }

def place (t : Told) : Nat × Told :=
  (t.up.size, { t with up := t.up.push t.up.size, terms := t.terms.push #[] })

def stand (t : Told) (p i : Nat) : Told :=
  { t with terms := t.terms.modify p fun is => if is.contains i then is else is.push i }

def argPlace (t : Told) (f j : Nat) : Nat × Told :=
  match t.argument[(f, j)]? with
  | some p => (p, t)
  | none =>
    let (p, t) := t.place
    (p, { t with argument := t.argument.insert (f, j) p })

/-! ## Names -/

def line (t : Told) (s : String) : Told := { t with lines := t.lines.push s }

def needSort (t : Told) (s : Srt) : Told := match s with
  | .dt cs =>
      if t.dts.contains cs then t
      else
        let all := s.datatypes (t.dts.toList.map (·.1))
        (all.take (all.length - t.dts.size)).reverse.foldl (init := t) fun t cs =>
          { t.line (Text.writeCommand t.dts (.datatype cs)) with dts := t.dts.insert cs t.dts.size }
  | _ => t

def needFunction (t : Told) (f : FSym) : Nat × Told := match t.number[f]? with
  | some n => (n, t)
  | none =>
    let n := t.fns.size
    let t := (f.cod :: f.dom).foldl needSort t
    let t := t.line (Text.writeCommand t.dts (.function n f.dom f.cod))
    (n, { t with fns := t.fns.push f, number := t.number.insert f n })

/-! ## What is live -/

variable (W : Work)

def isVar (l i : Nat) : Bool := match W.graph.nodes[i]? with
  | some (.bnd k _) => k == l
  | _ => false

/-- What is added to the variable of a level, where the part is just that. -/
def offset (l i : Nat) : Option Int :=
  if h : i < W.graph.size then
    let n := W.graph.nodes[i]
    have below : ∀ j, j ∈ n.kids → j < i := W.graph.below i n (Layers.getElem?_eq_getElem h)
    let number := fun (j : Nat) => match W.graph.nodes[j]? with
      | some (.int k) => some k
      | _ => none
    match hn : n with
    | .bnd k _ => if k == l then some 0 else none
    | .app .add [a, b] =>
        have := below a (by simp [Node.kids])
        have := below b (by simp [Node.kids])
        match offset l a, number b with
        | some x, some y => some (x + y)
        | _, _ => match number a, offset l b with
          | some x, some y => some (x + y)
          | _, _ => none
    | .app .sub [a, b] =>
        have := below a (by simp [Node.kids])
        match offset l a, number b with
        | some x, some y => some (x - y)
        | _, _ => none
    | _ => none
  else none

/-- The parts of a part that no operator makes. -/
def leaves (i : Nat) : List Nat :=
  (walk W.graph enter i ([], (∅ : Std.HashSet Nat))).1
where
  enter (s : List Nat × Std.HashSet Nat) (i : Nat) (n : Node) : (List Nat × Std.HashSet Nat) × Bool :=
    if s.2.contains i then (s, false)
    else match n with
      | .app .. => ((s.1, s.2.insert i), true)
      | .int _ | .bool _ | .txt _ => (s, false)
      | _ => ((i :: s.1, s.2.insert i), false)

private def pad (xs : Array Bool) (n : Nat) : Array Bool := xs ++ Array.replicate (n - xs.size) false

/-- Finds out where the variable of a binder stands. -/
def tie (t : Told) (b : Binder) : Told :=
  let roots := b.body :: match b.kind with | .fold _ a => [a] | .quant _ => []
  (roots.foldl (init := (t, (∅ : Std.HashSet Nat))) fun s r => walk W.graph enter r s).1
where
  closed (i : Nat) : Bool := (W.infos.look i).free.isEmpty
  enter (s : Told × Std.HashSet Nat) (i : Nat) (n : Node) : (Told × Std.HashSet Nat) × Bool :=
    let (t, seen) := s
    if seen.contains i || !(W.infos.look i).free.contains b.level then (s, false)
    else
      let t := match n with
        | .at f as => (as.zipIdx).foldl (init := t) fun t (a, j) =>
            match offset W b.level a with
              | some k =>
                let (f, t) := t.needFunction f
                let (p, t) := t.argPlace f j
                let t := t.join p b.var
                if k < 0 && (b.kind matches .fold .sum _) then { t with behind := t.behind.insert b.node } else t
              | none => t
        | .app .eq [x, y] =>
            let t := if isVar W b.level x && closed y then t.stand b.var y else t
            if isVar W b.level y && closed x then t.stand b.var x else t
        | .app .and [x, y] => match W.graph.nodes[x]?, W.graph.nodes[y]? with
            | some (.app .le [lo, v]), some (.app .lt [v', n]) =>
                if v == v' && (offset W b.level v).isSome then
                  -- before the first index stands what was put in front of a list
                  let front := isVar W b.level v && closed lo && W.graph.nodes[lo]? != some (.int 0)
                  let t := if front then t.stand b.var lo else t
                  let bounds := if isVar W b.level v && closed n then t.bounds.push ⟨n, b.var⟩ else t.bounds
                  (leaves W n).foldl (init := { t with bounds }) fun t i =>
                    let (of, t) := match W.graph.nodes[i]? with
                      | some (.at f _) => let (f, t) := t.needFunction f; ((true, f), t)
                      | _ => ((false, i), t)
                    match t.indexes[of]? with
                    | some p => t.join p b.var
                    | none => { t with indexes := t.indexes.insert of b.var }
                else t
            | _, _ => t
        | _ => t
      ((t, seen.insert i), true)

/-- Takes note of all that a part is made of. -/
def learn (t : Told) (i : Nat) : Told :=
  let old := t.binders.size
  let t := walk W.graph enter i { t with live := pad t.live W.graph.size }
  let t := (t.binders.extract old t.binders.size).foldl (tie W) t
  { t with bounds := (t.bounds.foldl (init := (#[] : Array Bound)) fun bs b =>
      let b := { b with var := t.root b.var }
      if bs.contains b then bs else bs.push b) }
where
  enter (t : Told) (i : Nat) (n : Node) : Told × Bool :=
    if t.live[i]? == some true then (t, false)
    else
      let t := { t with live := t.live.setIfInBounds i true }
      let bind := fun (kind : BinderKind) (l : Nat) (s : Srt) (b : Nat) =>
        let (p, t) := t.place
        { t with binders := t.binders.push ⟨i, kind, l, s, b, p⟩ }
      (match n with
        | .at f _ => (t.needFunction f).2
        | .quant q l s _ b => bind (.quant q) l s b
        | .fold g l s _ c a => bind (.fold g a) l s c
        | _ => t, true)

/-! ## Writing -/

def show_ (t : Told) (i : Nat) : Told :=
  if t.isShown.contains i then t else { t with shown := t.shown.push i, isShown := t.isShown.insert i }

private def isLiteral (i : Nat) : Bool := match W.graph.nodes[i]? with
  | some (.int _) | some (.bool _) | some (.txt _) => true
  | _ => false

/-- Writes what these closed parts are made of, each part once. -/
def write (t : Told) (is : List Nat) : Told :=
  let (marks, new) := is.foldl (init := (pad t.written W.graph.size, #[])) fun s i =>
    walk W.graph enter i s
  let t := { t with written := marks }
  (new.qsort (· < ·)).foldl (init := t) fun t i =>
    let t := match (W.infos.look i).srt with
      | some s => t.needSort s
      | none => t
    let t := match W.command t.fns t.number i with
      | some c => t.line (Text.writeCommand t.dts c)
      | none => t
    match W.graph.nodes[i]? with
    | some (.at _ as) => (i :: as.filter fun a => !isLiteral W a).foldl show_ t
    | some (.quant ..) | some (.fold ..) | some (.app (.fld ..) _) | some (.app .div _)
    | some (.app .mod _) => t.show_ i
    | _ => t
where
  enter (s : Array Bool × Array Nat) (i : Nat) (n : Node) : (Array Bool × Array Nat) × Bool :=
    if s.1[i]? == some true then (s, false)
    else ((s.1.setIfInBounds i true, s.2.push i), !(n matches .quant .. | .fold ..))

/-- Says that this part is true. -/
def say (t : Told) (i : Nat) : Told :=
  let t := (t.learn W i).write W [i]
  match W.assertion i with
  | some c => t.line (Text.writeCommand t.dts c)
  | none => t

/-- The lines not sent yet. -/
def flush (t : Told) : String × Told :=
  (t.lines.foldl (init := "") fun s l => s ++ l ++ "\n", { t with lines := #[] })

end Told

end Tazuna.Prove
