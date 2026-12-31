import Next.Meaning.Run
import Next.Trace.Value

/-! What an id stands for: the word that is closest to it in the text of the spec, which is the label of its
field or the constructor around it. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Trace Tazuna.Meaning

private def isGeneral (ctor : String) : Bool :=
  isTuple ctor || ["Ok", "Error", "Some", "None", "Ask"].contains ctor

private def lowerWords (s : String) : String :=
  String.ofList (s.toList.zipIdx.flatMap fun (c, i) => if c.isUpper then (if i = 0 then [c.toLower] else ['_', c.toLower]) else [c])

private def wordOf (near : String) (label : Option String) : String :=
  label.elim near fun l => if l == "id" then near else l

mutual

/-- The ids from outside in this value, each with the word that stands closest to it. -/
def called (near : String) : Ty → Val → List (Int × String)
  | .atom .id, .id (.outside n) => [(n, near)]
  | .data _ cs, .con k xs => calledCtor near cs k xs
  | .list a, .lst xs | .bag a, .bag xs => xs.flatMap (called near a)
  | .table k v, .tbl rows => rows.flatMap fun r => called near k r.1 ++ called near v r.2
  | _, _ => []
  termination_by t _ => sizeOf t

private def calledCtor (near : String) : Ctors → Nat → List Val → List (Int × String)
  | .nil, _, _ => []
  | .cons name fs _, 0, xs => calledFields (if isGeneral name then near else lowerWords name) fs xs
  | .cons _ _ r, k + 1, xs => calledCtor near r k xs
  termination_by cs _ _ => sizeOf cs

private def calledFields (near : String) : Fields → List Val → List (Int × String)
  | .cons label t r, x :: xs => called (wordOf near label) t x ++ calledFields near r xs
  | _, _ => []
  termination_by fs _ => sizeOf fs

end

def calledInAsk (caller payload : Ty) : Val → List (Int × String)
  | .con _ [who, what] => called "caller" caller who ++ called "id" payload what
  | _ => []

mutual

/-- The value with its ids renamed, each by the word that stands closest to it. -/
def renamed (f : String → Ident → Ident) (near : String) : Ty → Val → Val
  | .atom _, .id i => .id (f near i)
  | .data _ cs, .con k xs => .con k (renamedCtor f near cs k xs)
  | .list a, .lst xs => .lst (xs.map (renamed f near a))
  | .bag a, .bag xs => .bag (xs.map (renamed f near a))
  | .table k v, .tbl rows => .tbl (rows.map fun r => (renamed f near k r.1, renamed f near v r.2))
  | _, v => v
  termination_by t _ => sizeOf t

private def renamedCtor (f : String → Ident → Ident) (near : String) : Ctors → Nat → List Val → List Val
  | .nil, _, xs => xs
  | .cons name fs _, 0, xs => renamedFields f (if isGeneral name then near else lowerWords name) fs xs
  | .cons _ _ r, k + 1, xs => renamedCtor f near r k xs
  termination_by cs _ _ => sizeOf cs

private def renamedFields (f : String → Ident → Ident) (near : String) : Fields → List Val → List Val
  | .cons label t r, x :: xs => renamed f (wordOf near label) t x :: renamedFields f near r xs
  | _, xs => xs
  termination_by fs _ => sizeOf fs

end

/-! ## The ids of a turn -/

mutual

def mapIds (f : Ident → Ident) : Val → Val
  | .id i => .id (f i)
  | .con k xs => .con k (mapIdsAll f xs)
  | .lst xs => .lst (mapIdsAll f xs)
  | .bag xs => .bag (mapIdsAll f xs)
  | .tbl rows => .tbl (mapIdsRows f rows)
  | v => v

def mapIdsAll (f : Ident → Ident) : List Val → List Val
  | [] => []
  | x :: xs => mapIds f x :: mapIdsAll f xs

def mapIdsRows (f : Ident → Ident) : List (Val × Val) → List (Val × Val)
  | [] => []
  | (k, v) :: rows => (mapIds f k, mapIds f v) :: mapIdsRows f rows

end

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

/-- The ids from outside in it, each with its word. -/
def Turn.called : Turn s others → List (Int × String)
  | .own (.command c ask) => calledInAsk s.commands[c].caller s.commands[c].payload ask
  | .own (.fire t key) => Explore.called "id" s.timers[t].key key
  | .other _ ms => ms.flatMap fun (t, m) => Explore.called "id" (ts.message t) m
  | _ => []

def Turn.renamed (f : String → Ident → Ident) : Turn s others → Turn s others
  | .own (.command c (.con k [who, what])) => .own (.command c (.con k
      [Explore.renamed f "caller" s.commands[c].caller who, Explore.renamed f "id" s.commands[c].payload what]))
  | .own (.fire t key) => .own (.fire t (Explore.renamed f "id" s.timers[t].key key))
  | .other p ms => .other p (ms.map fun (t, m) => (t, Explore.renamed f "id" (ts.message t) m))
  | t => t

/-- With other ids in it, and with other numbers of the steps that messages left in. -/
def Turn.map (id : Ident → Ident) (step : Int → Int) : Turn s others → Turn s others
  | .own (.command c ask) => .own (.command c (mapIds id ask))
  | .own (.hear h (t, n, i)) => .own (.hear h (t, step n, i))
  | .own (.fire t key) => .own (.fire t (mapIds id key))
  | .other p ms => .other p (ms.map fun (t, m) => (t, mapIds id m))
  | .wait n => .wait n

end Tazuna.Explore
