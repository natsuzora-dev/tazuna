import Std.Data.HashSet.Lemmas
import Tazuna.Smt.Differ
import Tazuna.Smt.Count
import Tazuna.Smt.Shift
import Tazuna.Smt.Swap
import Tazuna.Smt.Exp

/-! The script a solver is asked, and what its answer says.

A script has no quantifier and no sum. Each closed binder of the formulas is a name of its sort, of which nothing is
known but what the picks say. The one theorem, `script_sound`, holds for every list of picks: were the formulas true in
some reading, that reading would give every name of the script a value that makes all of it true. -/

namespace Tazuna.Smt

open Gleam (Str)

inductive Arg where
  | int (n : Int)
  | bool (b : Bool)
  | txt (s : Str)
  | name (n : Nat)
  deriving DecidableEq

inductive Body where
  | app (o : SOp Alts) (args : List Arg)
  | call (f : Nat) (args : List Arg)
  deriving DecidableEq

inductive Command where
  | datatype (cs : Alts)
  | function (f : Nat) (dom : List Srt) (cod : Srt)
  | const (n : Nat) (s : Srt)
  | define (n : Nat) (s : Srt) (body : Body)
  | assert (a : Arg)
  deriving DecidableEq

structure Model where
  name : Nat → SVal
  function : Nat → List SVal → SVal

def Arg.worth (M : Model) : Arg → SVal
  | int n => .num n
  | bool b => .tf b
  | txt s => .txt s
  | name n => M.name n

def Body.worth (M : Model) : Body → SVal
  | app o as => sop o (as.map (·.worth M))
  | call f as => M.function f (as.map (·.worth M))

/-- What a command asks of a model. A sort is its constructors, so to declare one asks nothing. -/
def Command.Ok (M : Model) : Command → Prop
  | datatype _ => True
  | function f _ cod => ∀ xs, (M.function f xs).Has cod
  | const n s => (M.name n).Has s
  | define n s b => (M.name n).Has s ∧ M.name n = b.worth M
  | assert a => (a.worth M).toBool = true

/-- **What a solver's `unsat` says**: no model satisfies the script. A solver may take a division by
zero, or a field of another constructor, for any value at all, and a model here has one of those; so
where it finds none among all of them, there is none here. -/
def Unsat (cs : List Command) : Prop := ¬ ∃ M : Model, ∀ c, c ∈ cs → c.Ok M

def Work.fact (W : Work) : Pick → Option (Fact W.graph)
  | .at i t => W.atPick i t
  | .reached i => W.reachedPick i
  | .outermost i => W.outermostPick i
  | .differ sums ts => W.differPick sums ts
  | .count hi => W.countPick hi
  | .shift i => W.shiftPick i
  | .swap i j => W.swapPick i j

structure Work.With (W : Work) (es : List Exp) where
  work : Work
  ext : W.graph.Ext work.graph
  parts : List Nat
  lt : ∀ i, i ∈ parts → i < work.graph.size
  eval : ∀ I ρ, (parts.map fun i => work.graph.worth I i ρ) = evalEL I ρ es

/-- One after the other, each onto a graph that nothing else holds, so that it is not copied. -/
def Work.With.also {W : Work} {es : List Exp} (e : Exp) : W.With es → W.With (e :: es)
  | ⟨⟨G, told⟩, ext, parts, lt, eval⟩ =>
    let c := e.graph.copyTo G
    { work := ⟨c.graph, told.onto c.ext⟩
      ext := ext.trans c.ext
      parts := c.at_ e.root :: parts
      lt := fun i hi => by
        rcases List.mem_cons.1 hi with rfl | hi
        · exact c.lt e.inside
        · exact c.ext.size (lt i hi)
      eval := fun I ρ => by
        show c.graph.worth I _ ρ :: (parts.map fun i => c.graph.worth I i ρ) = _
        rw [evalEL, List.map_cons, ← evalEL, ← eval I ρ, evalE, c.worth e.inside]
        congr 1
        exact List.map_congr_left fun i hi => congrFun (c.ext.worth (lt i hi)) ρ }

def Work.with_ (W : Work) : (es : List Exp) → W.With es
  | [] => ⟨W, .refl _, [], nofun, fun _ _ => rfl⟩
  | e :: es => (W.with_ es).also e

def All (fs : List Exp) (I : Interp) (ρ : Asn) : Prop := ∀ f, f ∈ fs → Holds I ρ f

/-- What is said, `T`, and the picks so far, in one graph, and which parts of it are said. A part with a label may be
left out: `T` tells what is said where these labels are kept. It is a proposition, so that a run carries no formula
beside the graph. -/
structure Said {L : Type} (T : (L → Bool) → Interp → Asn → Prop) where
  work : Work
  said : List (Nat × Option L)
  lt : ∀ x, x ∈ said → x.1 < work.graph.size
  holds : ∀ K I ρ, T K I ρ → ∀ x, x ∈ said → x.2.all K = true → (work.graph.worth I x.1 ρ).toBool = true

namespace Said

variable {L : Type} {T : (L → Bool) → Interp → Asn → Prop}

def start (fs : List Exp) : Said fun _ : Empty → Bool => All fs :=
  let j := join fs
  { work := ⟨j.graph, .of j.graph⟩
    said := j.roots.map (·, none)
    lt := fun _ hx => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact j.lt i hi
    holds := fun _ I ρ h _ hx _ => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have := List.mem_map_of_mem (f := fun r => j.graph.worth I r ρ) hi
      rw [j.eval I ρ] at this
      obtain ⟨f, hf, he⟩ := List.mem_map.1 this
      exact he ▸ h f hf }

def of {T' : (L → Bool) → Interp → Asn → Prop} (s : Said T) (h : ∀ K I ρ, T' K I ρ → T K I ρ) : Said T' :=
  { s with holds := fun K I ρ t => s.holds K I ρ (h K I ρ t) }

def without (s : Said T) (leftOut : L → Bool) : Said T :=
  { s with
    said := s.said.filter fun x => !x.2.any leftOut
    lt := fun x hx => s.lt x (List.mem_filter.1 hx).1
    holds := fun K I ρ t x hx => s.holds K I ρ t x (List.mem_filter.1 hx).1 }

/-- What has no label, or one of these. -/
def only [BEq L] (s : Said T) (uses : List L) : Said T := s.without (!uses.contains ·)

/-- The order counts: a label is written as its place here. -/
def labels [BEq L] (s : Said T) : List L := (s.said.filterMap (·.2)).eraseDups

def also (s : Said T) (e : Exp) : Said fun K I ρ => T K I ρ ∧ Holds I ρ e :=
  let c := e.graph.copyTo s.work.graph
  { work := s.work.onto c.ext
    said := (c.at_ e.root, none) :: s.said
    lt := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact c.lt e.inside
      · exact c.ext.size (s.lt x hx)
    holds := fun K I ρ h x hx hk => by
      rcases List.mem_cons.1 hx with rfl | hx
      · show (c.graph.worth I _ ρ).toBool = true
        rw [c.worth e.inside]; exact h.2
      · show (c.graph.worth I x.1 ρ).toBool = true
        rw [c.ext.worth (s.lt x hx)]
        exact s.holds K I ρ h.1 x hx hk }

/-- What one pick adds, and the parts that it is about. `none` where it does not fit. -/
def picked (s : Said T) (p : Pick) : Option (Said T × List Nat) :=
  (s.work.fact p).map fun f =>
    ({ work := s.work.onto f.ext
       said := (f.place, none) :: s.said
       lt := fun x hx => by
         rcases List.mem_cons.1 hx with rfl | hx
         · exact f.lt
         · exact f.ext.size (s.lt x hx)
       holds := fun K I ρ h x hx hk => by
         rcases List.mem_cons.1 hx with rfl | hx
         · exact f.holds I ρ
         · show (f.graph.worth I x.1 ρ).toBool = true
           rw [f.ext.worth (s.lt x hx)]; exact s.holds K I ρ h x hx hk }, f.parts)

def pick (s : Said T) (p : Pick) : Said T := (s.picked p).elim s (·.1)

end Said

namespace Work

variable (W : Work)

/-- The parts a definition uses. A binder is a name, and nothing below it is written. -/
def uses (i : Nat) : List Nat := match W.graph.nodes[i]? with
  | some (.at _ as) | some (.app _ as) => as
  | _ => []

/-- Marks what is used by what is marked, from the last part down, so each part is seen once. -/
def mark : Nat → Array Bool → Array Bool
  | 0, ms => ms
  | i + 1, ms => mark i <| if ms[i]? == some true then (W.uses i).foldl (·.setIfInBounds · true) ms else ms

def written (said : List Nat) : List Nat :=
  let ms := W.mark W.graph.size
    (said.foldl (·.setIfInBounds · true) (Array.replicate W.graph.size false))
  (List.range W.graph.size).filter (ms[·]? == some true)

def arg (i : Nat) : Arg := match W.graph.nodes[i]? with
  | some (.int n) => .int n
  | some (.bool b) => .bool b
  | some (.txt s) => .txt s
  | _ => .name i

def command (fs : Array FSym) (number : Std.HashMap FSym Nat) (i : Nat) : Option Command :=
  if W.closed i then
    match (W.infos.look i).srt, W.graph.nodes[i]? with
    | some s, some (.app o as) => some (.define i s (.app o (as.map W.arg)))
    | some s, some (.at f as) => (number[f]?).bind fun n =>
        if fs[n]? = some f then some (.define i s (.call n (as.map W.arg))) else none
    | some s, some (.quant ..) | some s, some (.fold ..) => some (.const i s)
    | _, _ => none
  else none

def assertion (i : Nat) : Option Command :=
  if W.closed i ∧ (W.infos.look i).srt = some .bool then some (.assert (W.arg i)) else none

end Work

mutual

/-- The datatypes a sort is made of, the last needed first, after those that are there. -/
def Srt.datatypes (acc : List Alts) : Srt → List Alts
  | .int | .bool | .str => acc
  | .dt cs => if acc.contains cs then acc else cs :: cs.datatypes acc

def Alts.datatypes (acc : List Alts) : Alts → List Alts
  | .one fs => fs.datatypes acc
  | .more fs r => r.datatypes (fs.datatypes acc)

def Srts.datatypes (acc : List Alts) : Srts → List Alts
  | .nil => acc
  | .cons s r => r.datatypes (s.datatypes acc)

end

def Work.functions (W : Work) (is : List Nat) : Array FSym × Std.HashMap FSym Nat :=
  is.foldl (init := (#[], ∅)) fun acc i => match (W.graph.nodes[i]? : Option Node) with
    | some (.at f _) =>
        if acc.2.contains f then acc else (acc.1.push f, acc.2.insert f acc.1.size)
    | _ => acc

variable {L : Type} {T : (L → Bool) → Interp → Asn → Prop}

def Said.script (s : Said T) : List Command :=
  let W := s.work
  let parts := s.said.map (·.1)
  let is := W.written parts
  let (fns, number) := W.functions is
  let said := Std.HashSet.ofList parts
  let sorts := is.filterMap fun i => (W.infos.look i).srt
  ((sorts.foldl Srt.datatypes []).reverse.map .datatype)
    ++ fns.toList.zipIdx.map (fun (f, n) => .function n f.dom f.cod)
    ++ is.filterMap (W.command fns number)
    ++ (is.filter said.contains).filterMap W.assertion

def script (fs : List Exp) (ps : List Pick) : List Command := (ps.foldl Said.pick (.start fs)).script

namespace Work

variable {W : Work} {I : Interp} {ρ : Asn}

noncomputable def model (W : Work) (fs : Array FSym) (I : Interp) (ρ : Asn) : Model where
  name i := W.graph.worth I i ρ
  function n xs := match fs[n]? with
    | some f => I.app f xs
    | none => default

theorem arg_worth {fs : Array FSym} (i : Nat) :
    (W.arg i).worth (W.model fs I ρ) = W.graph.worth I i ρ := by
  unfold arg
  split <;> first | (rename_i h; rw [Graph.worth_node h]; rfl) | rfl

theorem args_worth {fs : Array FSym} (is : List Nat) :
    (is.map W.arg).map (·.worth (W.model fs I ρ)) = is.map fun i => W.graph.worth I i ρ := by
  rw [List.map_map]; exact List.map_congr_left fun i _ => arg_worth i

theorem command_ok {fs : Array FSym} {number : Std.HashMap FSym Nat} {i : Nat} {c : Command}
    (h : W.command fs number i = some c) : c.Ok (W.model fs I ρ) := by
  unfold command at h
  split at h
  · rename_i hc
    split at h
    · rename_i hs hn
      cases h
      refine ⟨hc.has hs, ?_⟩
      show W.graph.worth I i ρ = _
      rw [Graph.worth_node hn, Body.worth, args_worth]; rfl
    · rename_i hs hn
      obtain ⟨n, _, h⟩ := Option.bind_eq_some_iff.1 h
      split at h <;> cases h
      rename_i hf
      refine ⟨hc.has hs, ?_⟩
      show W.graph.worth I i ρ = _
      rw [Graph.worth_node hn, Body.worth, args_worth]
      simp only [model, hf]; rfl
    · rename_i hs _; cases h; exact hc.has hs
    · rename_i hs _; cases h; exact hc.has hs
    · cases h
  · cases h

end Work

/-- **A solver's `unsat` on the script is so of what is said**: whatever the picks, in no reading is it true, where all
the labels are kept. -/
theorem Said.script_sound (s : Said T) (h : Unsat s.script) {K : L → Bool} (kept : ∀ x, x ∈ s.said → x.2.all K = true)
    (I : Interp) (ρ : Asn) : ¬ T K I ρ := fun hf => by
  refine h ⟨s.work.model (s.work.functions (s.work.written (s.said.map (·.1)))).1 I ρ, fun c hc => ?_⟩
  simp only [script, List.mem_append] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hc; trivial
  · obtain ⟨⟨f, n⟩, hm, rfl⟩ := List.mem_map.1 hc
    have hm := List.mem_zipIdx_iff_getElem?.1 hm
    rw [Array.getElem?_toList] at hm
    intro xs
    simp only [Work.model, hm]; exact I.has f xs
  · obtain ⟨i, _, h⟩ := List.mem_filterMap.1 hc; exact Work.command_ok h
  · obtain ⟨i, hi, h⟩ := List.mem_filterMap.1 hc
    unfold Work.assertion at h
    split at h <;> cases h
    show ((s.work.arg i).worth _).toBool = true
    have hi : i ∈ s.said.map (·.1) := by simpa [Std.HashSet.contains_ofList] using (List.mem_filter.1 hi).2
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    rw [Work.arg_worth]; exact s.holds _ I ρ hf x hx (kept x hx)

theorem Said.only_sound [BEq L] (s : Said T) {uses : List L} (h : Unsat (s.only uses).script) (I : Interp) (ρ : Asn) :
    ¬ T uses.contains I ρ :=
  (s.only uses).script_sound h (fun x hx => by
    have := (List.mem_filter.1 hx).2
    cases hl : x.2 <;> simp_all) I ρ

theorem script_sound (fs : List Exp) (ps : List Pick) (h : Unsat (script fs ps)) (I : Interp)
    (ρ : Asn) : ¬ ∀ f, f ∈ fs → Holds I ρ f := by
  refine Said.script_sound (T := fun _ : Empty → Bool => All fs) _ h (K := fun _ => true) (fun x _ => ?_) I ρ
  cases x.2 <;> rfl

end Tazuna.Smt
