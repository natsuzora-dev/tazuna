import Tazuna.Core.Spec
import Tazuna.Core.Value

/-! How far `explore` and `generate` let the data of a service grow, and what they try besides what they find in the
spec. It is no part of a `Spec`: nothing that is proved rests on it. -/

namespace Tazuna.Core

structure Limit where
  service : String
  /-- the field, and the field of that, until the collection -/
  place : List Nat
  atMost : Nat
  deriving DecidableEq

structure Model where
  name : String
  atMost : Nat
  except : List Limit := []
  ints : List Int := []
  strings : List Gleam.Str := []
  dates : List Int := []
  /-- how many more ids from outside each `Id` of an input takes -/
  outsideIds : Nat := 0

namespace Model

/-- A collection within another collection has no place of its own. -/
def most (m : Model) (service : String) (place : Option (List Nat)) : Nat :=
  match place.bind fun p => m.except.find? fun l => l.service == service && l.place == p with
  | some l => l.atMost
  | none => m.atMost

mutual

def within (most : Option (List Nat) → Nat) (place : Option (List Nat)) : Val → Bool
  | .con _ xs => withinFields most place 0 xs
  | .lst xs | .bag xs => xs.length ≤ most place && withinAll most xs
  | .tbl rows => rows.length ≤ most place && withinRows most rows
  | .b _ | .n _ | .s _ | .id _ => true

def withinFields (most : Option (List Nat) → Nat) (place : Option (List Nat)) (i : Nat) : List Val → Bool
  | [] => true
  | x :: xs => within most (place.map (· ++ [i])) x && withinFields most place (i + 1) xs

def withinAll (most : Option (List Nat) → Nat) : List Val → Bool
  | [] => true
  | x :: xs => within most none x && withinAll most xs

def withinRows (most : Option (List Nat) → Nat) : List (Val × Val) → Bool
  | [] => true
  | (k, v) :: rows => within most none k && within most none v && withinRows most rows

end

def fits (m : Model) (service : String) (v : Val) : Bool := within (m.most service) (some []) v

end Model

end Tazuna.Core
