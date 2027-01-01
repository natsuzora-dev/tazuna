import Std.Data.HashMap
import Tazuna.Smt.Script
import Tazuna.Smt.Text

/-! What a formula is worth in the state a solver found.

The solver gives a value to each name it was told of. From them come the functions, each known at the
arguments it was asked at and one value elsewhere, and a binder is read over the values that stand
where its variable does. That is a guess at a reading and nothing rests on it: it says what to pick
next, and which state to run. -/

namespace Tazuna.Prove

open Tazuna.Smt

mutual

def hashVal : SVal → UInt64
  | .num n => mixHash 3 (hash n)
  | .tf b => mixHash 5 (hash b)
  | .txt s => mixHash 7 (hash s.1)
  | .dat k fs => mixHash (hash k) (hashVals fs)

def hashVals : List SVal → UInt64
  | [] => 11
  | v :: vs => mixHash (hashVal v) (hashVals vs)

end

instance : Hashable SVal := ⟨hashVal⟩

/-- What was found, and what has been worked out from it. -/
structure Found where
  /-- the value of each part the solver gave one -/
  given : Std.HashMap Nat SVal := ∅
  /-- each function, by its number, at the arguments it was asked at -/
  rows : Std.HashMap (Nat × List SVal) SVal := ∅
  /-- the same with the last argument left out: what stands for every argument that was not asked at -/
  rest : Std.HashMap (Nat × List SVal) SVal := ∅
  /-- the keys of each table, by its number and what leads to it -/
  keys : Std.HashMap (Nat × List SVal) (List SVal) := ∅
  /-- the values each binder is read over -/
  things : Std.HashMap Nat (Array SVal) := ∅
  worked : Std.HashMap (Nat × List SVal) SVal := ∅

/-- A function at arguments. A table holds no key but those it was asked for. -/
def Found.call (m : Found) (f : FSym) (n : Nat) (xs : List SVal) : SVal :=
  match m.rows[(n, xs)]? with
  | some v => v
  | none => match f with
    | .keys .. => .tf false
    | .fn _ _ s => match m.rest[(n, xs.dropLast)]? with
      | some v => v
      | none => s.junk

/-- What each variable holds, by its level. -/
abbrev Holding := List (Nat × SVal)

def Holding.get (ρ : Holding) (l : Nat) : SVal := match ρ.lookup l with
  | some v => v
  | none => default

variable (W : Work) (number : Std.HashMap FSym Nat)

/-- What a part is worth. -/
def worth (i : Nat) (ρ : Holding) (m : Found) : SVal × Found :=
  if h : i < W.graph.size then
    let free := (W.infos.look i).free
    match if free.isEmpty then m.given[i]? else none with
    | some v => (v, m)
    | none =>
      let key := (i, free.map ρ.get)
      match m.worked[key]? with
      | some v => (v, m)
      | none =>
        let n := W.graph.nodes[i]
        have below : ∀ j, j ∈ n.kids → j < i := W.graph.below i n (Layers.getElem?_eq_getElem h)
        let (v, m) : SVal × Found := match hn : n with
          | .bnd l _ => (ρ.get l, m)
          | .int k => (.num k, m)
          | .bool b => (.tf b, m)
          | .txt s => (.txt s, m)
          | .at f as =>
              let (vs, m) := all as (fun j hj => below j hj) ρ m
              ((number[f]?).elim default (m.call f · vs), m)
          | .app o as => match ho : o, ha : as with
            | .ite, [c, a, b] =>
                have := below c (by simp [Node.kids])
                have := below a (by simp [Node.kids])
                have := below b (by simp [Node.kids])
                let (x, m) := worth c ρ m
                if x.toBool then worth a ρ m else worth b ρ m
            | .and, [a, b] =>
                have := below a (by simp [Node.kids])
                have := below b (by simp [Node.kids])
                let (x, m) := worth a ρ m
                if x.toBool then worth b ρ m else (x, m)
            | .or, [a, b] =>
                have := below a (by simp [Node.kids])
                have := below b (by simp [Node.kids])
                let (x, m) := worth a ρ m
                if x.toBool then (x, m) else worth b ρ m
            | .imp, [a, b] =>
                have := below a (by simp [Node.kids])
                have := below b (by simp [Node.kids])
                let (x, m) := worth a ρ m
                if x.toBool then worth b ρ m else (.tf true, m)
            | _, _ =>
                let (vs, m) := all as (fun j hj => below j (by simpa [Node.kids, ha] using hj)) ρ m
                (sop o vs, m)
          | .quant q l s _ b =>
              have := below b (by simp [Node.kids])
              let hit := fun (r : Option SVal × Found) (v : SVal) => match r.1 with
                | some _ => r
                | none =>
                  let (x, m) := worth b ((l, v) :: ρ) r.2
                  (if x.toBool == !(q matches .all) then some v else none, m)
              let (r, m) := ((m.things[i]?).elim #[] id).foldl hit (none, m)
              (match q with
                | .all => .tf r.isNone
                | .ex => .tf r.isSome
                | .that => r.elim s.junk id, m)
          | .fold g l _ _ c a =>
              have := below c (by simp [Node.kids])
              have := below a (by simp [Node.kids])
              let more := fun (r : Option Int × Found) (v : SVal) =>
                let (x, m) := worth c ((l, v) :: ρ) r.2
                if x.toBool then
                  let (y, m) := worth a ((l, v) :: ρ) m
                  (some (match g, r.1 with
                    | .sum, some z => z + y.toInt
                    | .least, some z => min z y.toInt
                    | _, none => y.toInt), m)
                else (r.1, m)
              let (r, m) := ((m.things[i]?).elim #[] id).foldl more (none, m)
              (.num (r.elim 0 id), m)
        (v, { m with worked := m.worked.insert key v })
  else (default, m)
  termination_by (i, 1, 0)
where
  all (as : List Nat) (h : ∀ j, j ∈ as → j < i) (ρ : Holding) (m : Found) : List SVal × Found :=
    match as with
    | [] => ([], m)
    | a :: as =>
        have := h a (List.mem_cons_self ..)
        let (v, m) := worth a ρ m
        let (vs, m) := all as (fun j hj => h j (List.mem_cons_of_mem _ hj)) ρ m
        (v :: vs, m)
  termination_by (i, 0, as.length)

/-! ## What the state is needed for

A solver gives a value to every name, also where what is said holds whatever the value is. Counting
those in would fill the state with rows nobody asked for. So only what makes the facts true is kept. -/

/-- The closed parts whose values make what is said true, each once. -/
structure Needed where
  found : Found
  marks : Std.HashSet Nat := ∅
  parts : Array Nat := #[]

def need (i : Nat) (N : Needed) : Needed :=
  if h : i < W.graph.size then
    if N.marks.contains i then N
    else
      let n := W.graph.nodes[i]
      have below : ∀ j, j ∈ n.kids → j < i := W.graph.below i n (Layers.getElem?_eq_getElem h)
      let N := { N with marks := N.marks.insert i, parts := N.parts.push i }
      let is := fun (i : Nat) (N : Needed) =>
        let (v, m) := worth W number i [] N.found
        (v.toBool, { N with found := m })
      match hn : n with
      | .at _ as => all as (fun j hj => below j hj) N
      | .app o as => match ho : o, ha : as with
        | .ite, [c, a, b] =>
            have := below c (by simp [Node.kids])
            have := below a (by simp [Node.kids])
            have := below b (by simp [Node.kids])
            let (x, N) := is c N
            if x then need a (need c N) else need b (need c N)
        | .and, [a, b] =>
            have := below a (by simp [Node.kids])
            have := below b (by simp [Node.kids])
            let (x, N) := is a N
            let (y, N) := is b N
            if !x then need a N else if !y then need b N else need b (need a N)
        | .or, [a, b] =>
            have := below a (by simp [Node.kids])
            have := below b (by simp [Node.kids])
            let (x, N) := is a N
            let (y, N) := is b N
            if x then need a N else if y then need b N else need b (need a N)
        | .imp, [a, b] =>
            have := below a (by simp [Node.kids])
            have := below b (by simp [Node.kids])
            let (x, N) := is a N
            let (y, N) := is b N
            if !x then need a N else if y then need b N else need b (need a N)
        | _, _ => all as (fun j hj => below j (by simpa [Node.kids, ha] using hj)) N
      | _ => N
  else N
  termination_by (i, 1, 0)
where
  all (as : List Nat) (h : ∀ j, j ∈ as → j < i) (N : Needed) : Needed :=
    match as with
    | [] => N
    | a :: as =>
        have := h a (List.mem_cons_self ..)
        all as (fun j hj => h j (List.mem_cons_of_mem _ hj)) (need a N)
  termination_by (i, 0, as.length)

/-! ## A body at a part

Where a pick has said a body at a part, the solver knows it by a name of its own and gives it a value.
That is what counts: read over the things, a sum inside would miss what is left of it. -/

/-- The part a pick made of `i` with `t` for the variable of level `l`, where one did. -/
def image (l t i : Nat) (seen : Std.HashMap Nat Nat) : Option (Nat × Std.HashMap Nat Nat) :=
  if h : i < W.graph.size then
    if (W.infos.look i).free.isEmpty then some (i, seen)
    else match seen[i]? with
      | some j => some (j, seen)
      | none =>
        let n := W.graph.nodes[i]
        have below : ∀ j, j ∈ n.kids → j < i := W.graph.below i n (Layers.getElem?_eq_getElem h)
        let made : Option (Node × Std.HashMap Nat Nat) := match hn : n with
          | .bnd k s => some (.bnd (k - (l + 1)) s, seen)
          | .at f as => (images as (fun j hj => below j hj) seen).map fun (js, m) => (.at f js, m)
          | .app o as => (images as (fun j hj => below j hj) seen).map fun (js, m) => (.app o js, m)
          | .quant q k s p b =>
              have := below b (by simp [Node.kids])
              (image l t b seen).map fun (j, m) => (.quant q (k - (l + 1)) s p j, m)
          | .fold g k s p c a =>
              have := below c (by simp [Node.kids])
              have := below a (by simp [Node.kids])
              (image l t c seen).bind fun (c, m) => (image l t a m).map fun (a, m) =>
                (.fold g (k - (l + 1)) s p c a, m)
          | n => some (n, seen)
        match n with
        | .bnd k _ => if k = l then some (t, seen) else (made.bind fun (n, m) => found i n m)
        | _ => made.bind fun (n, m) => found i n m
  else none
  termination_by (i, 1, 0)
where
  found (i : Nat) (n : Node) (m : Std.HashMap Nat Nat) : Option (Nat × Std.HashMap Nat Nat) :=
    (W.graph.place.get? n).map fun j => (j, m.insert i j)
  images (as : List Nat) (h : ∀ j, j ∈ as → j < i) (seen : Std.HashMap Nat Nat) :
      Option (List Nat × Std.HashMap Nat Nat) :=
    match as with
    | [] => some ([], seen)
    | a :: as =>
        have := h a (List.mem_cons_self ..)
        (image l t a seen).bind fun (j, m) =>
          (images as (fun j hj => h j (List.mem_cons_of_mem _ hj)) m).map fun (js, m) => (j :: js, m)
  termination_by (i, 0, as.length)

end Tazuna.Prove
