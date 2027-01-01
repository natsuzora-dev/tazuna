import Tazuna.Meaning.Run
import Tazuna.Plain.Name

/-! The ids of a turn, each with its word. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Meaning Tazuna.Plain

def calledInAsk (caller payload : Ty) : Val → List (Int × String)
  | .con _ [who, what] => called "caller" caller who ++ called "id" payload what
  | _ => []

/-! ## The ids of a turn -/

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

/-- The ids from outside in it, each with its word. -/
def Turn.called : Turn s others → List (Int × String)
  | .own (.command c ask) => calledInAsk s.commands[c].caller s.commands[c].payload ask
  | .own (.timer t key) => Plain.called "id" s.timers[t].key key
  | .other _ ms => ms.flatMap fun (t, m) => Plain.called "id" (ts.message t) m
  | _ => []

def Turn.renamed (f : String → Ident → Ident) : Turn s others → Turn s others
  | .own (.command c (.con k [who, what])) => .own (.command c (.con k
      [Plain.renamed f "caller" s.commands[c].caller who, Plain.renamed f "id" s.commands[c].payload what]))
  | .own (.timer t key) => .own (.timer t (Plain.renamed f "id" s.timers[t].key key))
  | .other p ms => .other p (ms.map fun (t, m) => (t, Plain.renamed f "id" (ts.message t) m))
  | t => t

/-- With other ids in it, and with other numbers of the steps that messages left in. -/
def Turn.map (id : Ident → Ident) (step : Int → Int) : Turn s others → Turn s others
  | .own (.command c ask) => .own (.command c (mapIds id ask))
  | .own (.arrival h (t, n, i)) => .own (.arrival h (t, step n, i))
  | .own (.timer t key) => .own (.timer t (mapIds id key))
  | .other p ms => .other p (ms.map fun (t, m) => (t, mapIds id m))
  | .wait n => .wait n

end Tazuna.Explore
