import Tazuna.Explore.Node

namespace Tazuna.Explore

variable {T : Ir.Program}

open Tazuna.Ir Tazuna.Ir.Step

variable {v : ServiceV T}

def Node.ctrs (n : Node v) : List Nat :=
  stateLeaves ctrLeaf n.state ++ n.watch.flatMap (fun trs => trs.flatMap fun (ev, _) => leavesIn ctrLeaf v.event ev) ++
    n.shown.flatMap (leavesIn (T := T) ctrLeaf .id)

def Node.counterRen (n : Node v) : Nat → Nat := renameBelow (belowOf n.ctrs n.state.fresh) n.state.fresh

def Node.wireRen (n : Node v) : Nat → Nat :=
  renameBelow (belowOf (n.state.pending.map (·.id)) n.state.nextId) n.state.nextId

/-- The node's key. -/
def Node.key (n : Node v) : ErlangTerm :=
  let s := n.state
  let cs := belowOf n.ctrs s.fresh
  let ws := belowOf (s.pending.map (·.id)) s.nextId
  let σ := renameBelow cs s.fresh
  let ω := renameBelow ws s.nextId
  let δ := -s.now
  .tuple [.int cs.size, .int ws.size,
    Ty.canonBy σ δ v.data s.data,
    .list (s.machines.toSigma.map fun ⟨m, insts⟩ =>
      .list (insts.1.map fun i => .tuple [Ty.canonBy σ δ m.key i.key, Ty.canonBy σ δ m.state i.state])),
    .list (s.pending.map (pendingKey σ ω δ)),
    .list (n.shown.map (Ty.canonBy (T := T) σ δ .id)),
    .list (n.watch.map fun trs => .list (trs.map fun (ev, t) => .tuple [Ty.canonBy σ δ v.event ev, .int (t + δ)]))]

/-- The key with the renamings named, as the proofs read it. -/
theorem Node.key_eq (n : Node v) : n.key =
    let s := n.state
    let σ := n.counterRen
    let ω := n.wireRen
    let δ := -s.now
    .tuple [.int (belowOf n.ctrs s.fresh).size, .int (belowOf (s.pending.map (·.id)) s.nextId).size,
      Ty.canonBy σ δ v.data s.data,
      .list (s.machines.toSigma.map fun ⟨m, insts⟩ =>
        .list (insts.1.map fun i => .tuple [Ty.canonBy σ δ m.key i.key, Ty.canonBy σ δ m.state i.state])),
      .list (s.pending.map (pendingKey σ ω δ)),
      .list (n.shown.map (Ty.canonBy (T := T) σ δ .id)),
      .list (n.watch.map fun trs => .list (trs.map fun (ev, t) => .tuple [Ty.canonBy σ δ v.event ev, .int (t + δ)]))] :=
  rfl

def ErlangTerm.hash : ErlangTerm → UInt64
  | .int n => mixHash 1 (Hashable.hash n)
  | .atom s => mixHash 2 (Hashable.hash s)
  | .bin s => mixHash 3 (Hashable.hash s)
  | .tuple xs => xs.foldl (fun h x => mixHash h (ErlangTerm.hash x)) 4
  | .list xs => xs.foldl (fun h x => mixHash h (ErlangTerm.hash x)) 5
  | .map ks vs => vs.foldl (fun h x => mixHash h (ErlangTerm.hash x)) (ks.foldl (fun h x => mixHash h (ErlangTerm.hash x)) 6)

instance : Hashable ErlangTerm := ⟨ErlangTerm.hash⟩

structure KeptNode (v : ServiceV T) where
  node : Node v
  path : List (Input v)
  key : ErlangTerm
  key_eq : key = node.key

def KeptNode.of (n : Node v) (path : List (Input v)) : KeptNode v := ⟨n, path, n.key, rfl⟩

abbrev NodeAt (v : ServiceV T) := Nat × KeptNode v

structure Hit (v : ServiceV T) where
  depth : Nat
  /-- The inputs reaching the node the input was taken at, last first. -/
  path : List (Input v)
  input : Input v

inductive Stopped where
  | exhausted
  | maxStates
  | maxDepth
  deriving DecidableEq

def Stopped.name : Stopped → String
  | exhausted => "exhausted"
  | maxStates => "maxStates"
  | maxDepth => "maxDepth"

structure Coverage where
  depth : Nat
  stopped : Stopped
  levels : List Nat
  stepsRun : Nat

structure Found (v : ServiceV T) where
  classes : List (BehaviorTarget × Hit v)
  faults : List (Fault × Hit v)
  deadlines : List (Nat × Hit v)
  coverage : Coverage

def Hit.run (h : Hit v) : List (Input v) := h.path.reverse ++ [h.input]

abbrev Hits (κ : Type) (v : ServiceV T) := Array (κ × Hit v)

def Hits.has {κ : Type} [BEq κ] (hs : Hits κ v) (c : κ) : Bool := hs.any (·.1 == c)

structure BfsState (v : ServiceV T) where
  nodes : Array (KeptNode v)
  seen : Std.HashSet ErlangTerm
  classes : Hits BehaviorTarget v
  faults : Hits Fault v
  deadlines : Hits Nat v
  full : Bool
  stepsRun : Nat

def addHit {κ : Type} [BEq κ] (hit : Hit v) (hs : Hits κ v) (c : κ) : Hits κ v :=
  if hs.has c then hs else hs.push (c, hit)

def keep (cap : Nat) (st : BfsState v) : Option (KeptNode v) → Array (KeptNode v) × Std.HashSet ErlangTerm × Bool
  | some n =>
    if st.full || st.seen.contains n.key then (st.nodes, st.seen, st.full)
    else if st.nodes.size ≥ cap then (st.nodes, st.seen, true)
    else (st.nodes.push n, st.seen.insert n.key, false)
  | none => (st.nodes, st.seen, st.full)

structure Did (v : ServiceV T) where
  start : NodeAt v
  input : Input v
  result : Stepped v
  broken : List Nat
  next : Option (KeptNode v)

def Did.of (start : NodeAt v) (x : Input v) (mv : Move v) : Did v :=
  ⟨start, x, mv.result, mv.broken, mv.next.map (.of · (x :: start.2.path))⟩

def record (cap k : Nat) (st : BfsState v) (d : Did v) : BfsState v :=
  let hit : Hit v := ⟨k + 1, d.start.2.path, d.input⟩
  let kept := keep cap st d.next
  { nodes := kept.1, seen := kept.2.1, classes := (classes v d.input d.result).foldl (addHit hit) st.classes,
    faults := match d.result.outcome with
      | .halted (.fault f) => addHit hit st.faults f
      | _ => st.faults
    deadlines := d.broken.foldl (addHit hit) st.deadlines,
    full := kept.2.2,
    stepsRun := st.stepsRun + 1 }

def visit [Runnable v] (w : Written) (cap k : Nat) (p : NodeAt v) (st : BfsState v) (x : Input v) : BfsState v :=
  record cap k st (.of p x (move w p.2.node x))

def nodesAt (st : BfsState v) (lo hi : Nat) : List (NodeAt v) :=
  (List.range' lo (hi - lo)).filterMap fun i => st.nodes[i]?.map (i, ·)

def visits [Runnable v] (w : Written) (sc : Tries T) (cap k : Nat) (st : BfsState v) (p : NodeAt v) : BfsState v :=
  (inputsOf sc p.2.node).foldl (visit w cap k p) st

def level [Runnable v] (w : Written) (sc : Tries T) (cap k : Nat) (st : BfsState v) (lo hi : Nat) : BfsState v :=
  (nodesAt st lo hi).foldl (visits w sc cap k) st

structure Levels (v : ServiceV T) where
  st : BfsState v
  sizes : Array Nat
  covered : Nat
  stopped : Stopped

def levels (run : Nat → BfsState v → Nat → Nat → BfsState v) (depth k : Nat) (st : BfsState v) (lo hi : Nat)
    (sizes : Array Nat) : Levels v :=
  if k < depth then
    if lo = hi then ⟨st, sizes, k, .exhausted⟩
    else
      let st' := run k st lo hi
      let sizes := sizes.push (st'.nodes.size - hi)
      if st'.full then ⟨st', sizes, k + 1, .maxStates⟩
      else levels run depth (k + 1) st' hi st'.nodes.size sizes
  else ⟨st, sizes, k, if lo = hi then .exhausted else .maxDepth⟩
termination_by depth - k

/-- The search's start: the initial state alone, which check keeps within the written bounds. -/
def BfsState.init (v : ServiceV T) : BfsState v :=
  { nodes := #[.of (Node.init v) []], seen := ({} : Std.HashSet ErlangTerm).insert (Node.init v).key, classes := #[],
    faults := #[], deadlines := #[], full := false, stepsRun := 0 }

def foundOf (l : Levels v) : Found v :=
  { classes := l.st.classes.toList
    faults := l.st.faults.toList
    deadlines := l.st.deadlines.toList.mergeSort fun a b => a.1 ≤ b.1
    coverage := { depth := l.covered, stopped := l.stopped, levels := l.sizes.toList, stepsRun := l.st.stepsRun } }

def search (v : ServiceV T) (run : Nat → BfsState v → Nat → Nat → BfsState v) (depth : Nat) : Levels v :=
  let st0 := BfsState.init v
  levels run depth 0 st0 0 st0.nodes.size #[st0.nodes.size]

def bfs (v : ServiceV T) [Runnable v] (w : Written) (sc : Tries T) (depth cap : Nat) : Found v :=
  foundOf (search v (level w sc cap) depth)

end Tazuna.Explore
