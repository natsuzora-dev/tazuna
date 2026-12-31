import Next.Ask.Question
import Next.Prove.Model

/-! The state a solver found, as values of the unknowns, and whether it is one.

`unknown` says which symbol holds what; this reads the same symbols the other way. -/

namespace Tazuna.Prove

open Tazuna.Core Tazuna.Smt Tazuna.Ask

/-! ## From the solver's values -/

mutual

/-- The value of a type that the solver holds as this one. -/
def ofSVal : Ty → SVal → Val
  | .atom .bool, v => .b v.toBool
  | .atom .str, v => .s v.toStr
  | .atom .id, .dat 0 (n :: l :: _) => .id (.made n.toInt l.toStr)
  | .atom .id, .dat _ (n :: _) => .id (.outside n.toInt)
  | .atom .id, _ => .id (.outside 0)
  | .atom _, v => .n v.toInt
  | .data _ cs, .dat k xs => .con k (ofCtor cs k xs)
  | _, _ => .n 0

def ofCtor : Ctors → Nat → List SVal → List Val
  | .nil, _, _ => []
  | .cons _ fs _, 0, xs => ofFields fs xs
  | .cons _ _ r, k + 1, xs => ofCtor r k xs

def ofFields : Fields → List SVal → List Val
  | .cons _ t r, x :: xs => ofSVal t x :: ofFields r xs
  | _, _ => []

end

/-! ## From the symbols -/

/-- Where a value stands: as `Site`, with what the keys and indexes are worth. -/
structure Spot where
  name : String
  srts : List Srt := []
  args : List SVal := []

variable (number : Std.HashMap FSym Nat) (m : Found) (most : Nat)

namespace Spot

def part (s : Spot) (p : String) : Spot := { s with name := s.name ++ "." ++ p }

def inside (s : Spot) (p : String) (t : Srt) (v : SVal) : Spot :=
  ⟨s.name ++ "." ++ p, s.srts ++ [t], s.args ++ [v]⟩

/-- What the symbol here holds: any value, where no part of the question reads it. -/
def value (s : Spot) (t : Srt) : SVal :=
  let f := .fn s.name s.srts t
  match number[f]? with
  | some n => m.call f n s.args
  | none => t.junk

def keys (s : Spot) (t : Srt) : List SVal :=
  match (number[FSym.keys (s.part "has").name s.srts t]?).bind fun n => m.keys[(n, s.args)]? with
  | some vs => vs
  | none => []

/-- How many items the list or bag here has. None where they are too many to write. -/
def count (s : Spot) (p : String) : Option Nat :=
  let n := ((s.part p).value number m .int).toInt.toNat
  if n ≤ most then some n else none

end Spot

mutual

def stateAt (s : Spot) : Ty → Option Val
  | .atom a => some (ofSVal (.atom a) (s.value number m (srtOf (.atom a))))
  | .data dn cs =>
      if (Ty.data dn cs).simple then some (ofSVal (.data dn cs) (s.value number m (srtOf (.data dn cs))))
      else
        let k := min ((s.part "ctor").value number m .int).toInt.toNat (cs.count - 1)
        (stateCtor (s.part (toString k)) cs k).map (.con k)
  | .list a => do
      let n ← s.count number m most "len"
      return .lst (← (List.range n).mapM fun (i : Nat) => stateAt (s.inside "item" .int (.num i)) a)
  | .bag a => do
      let n ← s.count number m most "size"
      return .bag (← (List.range n).mapM fun (i : Nat) => stateAt (s.inside "item" .int (.num i)) a)
  | .table k v => do
      let rows ← (s.keys number m (srtOf k)).mapM fun x => do
        return (ofSVal k x, ← stateAt (s.inside "at" (srtOf k) x) v)
      return .tbl (rows.foldl (fun es e => Table.insert (Val.eqvAt k) e.1 e.2 es) [])

def stateCtor (s : Spot) : Ctors → Nat → Option (List Val)
  | .nil, _ => none
  | .cons _ fs _, 0 => stateFields s fs 0
  | .cons _ _ r, k + 1 => stateCtor s r k

def stateFields (s : Spot) : Fields → Nat → Option (List Val)
  | .nil, _ => some []
  | .cons _ t r, j => do return (← stateAt (s.part (toString j)) t) :: (← stateFields s r (j + 1))

end

/-- The value of each unknown. -/
def stateOf : (us : Unknowns) → Option (Env Run us.tys)
  | [] => some PUnit.unit
  | (n, t) :: us => do return (← stateAt number m most ⟨n, [], []⟩ t, ← stateOf us)

/-! ## Whether it is a state -/

/-- No two of these are equal. -/
def apart (k : Ty) : List Val → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !Val.eqvAt k x y) && apart k xs

mutual

/-- A value belongs to a type. -/
def belongs : Ty → Val → Bool
  | .atom .bool, .b _ | .atom .int, .n _ | .atom .instant, .n _ | .atom .duration, .n _
  | .atom .date, .n _ | .atom .str, .s _ | .atom .id, .id _ => true
  | .data _ cs, .con k xs => belongsCtor cs k xs
  | .list a, .lst xs | .bag a, .bag xs => xs.all (belongs a)
  | .table k v, .tbl es => k.simple && (es.all fun e => belongs k e.1 && belongs v e.2) &&
      apart k (es.map (·.1))
  | _, _ => false
  termination_by t _ => sizeOf t

def belongsCtor : Ctors → Nat → List Val → Bool
  | .nil, _, _ => false
  | .cons _ fs _, 0, xs => belongsFields fs xs
  | .cons _ _ r, k + 1, xs => belongsCtor r k xs
  termination_by cs _ _ => sizeOf cs

def belongsFields : Fields → List Val → Bool
  | .nil, [] => true
  | .cons _ t r, x :: xs => belongs t x && belongsFields r xs
  | _, _ => false
  termination_by fs _ => sizeOf fs

end

theorem apart_pairwise {k : Ty} : ∀ {es : List (Val × Val)}, apart k (es.map (·.1)) = true →
    es.Pairwise fun a b => Val.eqvAt k a.1 b.1 = false
  | [], _ => .nil
  | e :: es, h => by
      simp only [List.map_cons, apart, Bool.and_eq_true, List.all_eq_true, List.mem_map] at h
      exact .cons (fun b hb => by simpa using h.1 b.1 ⟨b, hb, rfl⟩) (apart_pairwise h.2)

mutual

theorem has_of_belongs : ∀ {t : Ty} {v : Val}, belongs t v = true → Val.Has t v
  | .atom a, v, h => by cases a <;> cases v <;> simp_all [belongs, Val.Has]
  | .data _ cs, v, h => by
      cases v <;> simp only [belongs, Bool.false_eq_true] at h
      rw [Val.Has]; exact hasCtors_of_belongs h
  | .list a, v, h => by
      cases v <;> simp only [belongs, Bool.false_eq_true, List.all_eq_true] at h
      rw [Val.Has]; exact fun x hx => has_of_belongs (h x hx)
  | .bag a, v, h => by
      cases v <;> simp only [belongs, Bool.false_eq_true, List.all_eq_true] at h
      rw [Val.Has]; exact fun x hx => has_of_belongs (h x hx)
  | .table k w, v, h => by
      cases v <;> simp only [belongs, Bool.false_eq_true, List.all_eq_true, Bool.and_eq_true] at h
      rw [Val.Has]
      exact ⟨h.1.1, fun e he => ⟨has_of_belongs (h.1.2 e he).1, has_of_belongs (h.1.2 e he).2⟩,
        apart_pairwise h.2⟩

theorem hasCtors_of_belongs : ∀ {cs : Ctors} {k : Nat} {xs : List Val},
    belongsCtor cs k xs = true → Val.HasCtors cs k xs
  | .nil, _, _, h => by simp [belongsCtor] at h
  | .cons _ _ _, 0, _, h => by rw [belongsCtor] at h; rw [Val.HasCtors]; exact hasFields_of_belongs h
  | .cons _ _ _, _ + 1, _, h => by rw [belongsCtor] at h; rw [Val.HasCtors]; exact hasCtors_of_belongs h

theorem hasFields_of_belongs : ∀ {fs : Fields} {xs : List Val},
    belongsFields fs xs = true → Val.HasFields fs xs
  | .nil, [], _ => by simp [Val.HasFields]
  | .nil, _ :: _, h => by simp [belongsFields] at h
  | .cons _ _ _, [], h => by simp [belongsFields] at h
  | .cons _ _ _, _ :: _, h => by
      rw [belongsFields, Bool.and_eq_true] at h
      rw [Val.HasFields]; exact ⟨has_of_belongs h.1, hasFields_of_belongs h.2⟩

end

def allBelong : {ts : List Ty} → Env Run ts → Bool
  | [], _ => true
  | t :: _, e => belongs t e.1 && allBelong e.2

theorem has_of_allBelong : ∀ {ts : List Ty} {e : Env Run ts}, allBelong e = true → EnvHas e
  | [], _, _ => trivial
  | _ :: _, _, h => by
      rw [allBelong, Bool.and_eq_true] at h
      exact ⟨has_of_belongs h.1, has_of_allBelong h.2⟩

end Tazuna.Prove
