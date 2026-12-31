import Next.Gleam

/-! The sorts, the values and the operators of the language a question is written in. It is the part
of SMT-LIB that needs no quantifier; it knows nothing of specs. -/

namespace Tazuna.Smt

open Gleam (Str)

mutual

/-- A sort. A datatype is its constructors, each the sorts of its fields: two types with the same
ones are one sort, and a sort says all that its declaration does. -/
inductive Srt where
  | int | bool | str
  | dt (cs : Alts)

/-- The constructors of a datatype. There is at least one, so every sort has a value. -/
inductive Alts where
  | one (fs : Srts)
  | more (fs : Srts) (rest : Alts)

inductive Srts where
  | nil
  | cons (s : Srt) (rest : Srts)

end

deriving instance DecidableEq for Srt, Alts, Srts

/-- A hash of the outside of a sort: how many constructors it has, and of what each field is without looking
into it. A graph hashes the sorts of its parts again and again, and few of a spec look the same from there. -/
def Alts.toHash : Alts → UInt64
  | .one fs => mixHash 13 (fields fs)
  | .more fs r => mixHash (fields fs) r.toHash
where
  fields : Srts → UInt64
    | .nil => 17
    | .cons s r => mixHash (match s with | .int => 3 | .bool => 5 | .str => 7 | .dt _ => 11) (fields r)

def Srt.toHash : Srt → UInt64
  | .int => 3
  | .bool => 5
  | .str => 7
  | .dt cs => mixHash 11 cs.toHash

instance : Hashable Srt := ⟨Srt.toHash⟩
instance : Hashable Alts := ⟨Alts.toHash⟩

instance : Inhabited Srt := ⟨.int⟩

namespace Srts

def toList : Srts → List Srt
  | .nil => []
  | .cons s r => s :: r.toList

end Srts

namespace Alts

/-- The fields of constructor `k`. -/
def at? : Alts → Nat → Option Srts
  | .one fs, 0 | .more fs _, 0 => some fs
  | .one _, _ + 1 => none
  | .more _ r, k + 1 => r.at? k

def toList : Alts → List Srts
  | .one fs => [fs]
  | .more fs r => fs :: r.toList

theorem at?_eq : ∀ {cs : Alts} {k : Nat}, cs.at? k = cs.toList[k]?
  | .one _, 0 | .one _, _ + 1 | .more _ _, 0 => rfl
  | .more _ r, k + 1 => at?_eq (cs := r) (k := k)

end Alts

/-- A value. It holds no function: what a table, a list or a bag holds is read through function
symbols. -/
inductive SVal where
  | num (n : Int)
  | tf (b : Bool)
  | txt (s : Str)
  /-- constructor `k` of a datatype -/
  | dat (k : Nat) (fs : List SVal)

instance : Inhabited SVal := ⟨.num 0⟩

namespace SVal

def toInt : SVal → Int | .num n => n | _ => 0
def toBool : SVal → Bool | .tf b => b | _ => false
def toStr : SVal → Str | .txt s => s | _ => default

mutual

/-- The solver's `=`. -/
def eqv : SVal → SVal → Bool
  | .num a, .num c => a == c
  | .tf a, .tf c => a == c
  | .txt a, .txt c => a == c
  | .dat k fs, .dat j gs => k == j && eqvL fs gs
  | _, _ => false

def eqvL : List SVal → List SVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqv x y && eqvL xs ys
  | _, _ => false

end

mutual

theorem eqv_iff : ∀ {a b : SVal}, a.eqv b = true ↔ a = b
  | .num _, b => by cases b <;> simp [eqv]
  | .tf _, b => by cases b <;> simp [eqv]
  | .txt _, b => by cases b <;> simp [eqv, Subtype.ext_iff]
  | .dat _ fs, b => by
      cases b with
      | dat _ gs => simp [eqv, eqvL_iff (a := fs) (b := gs)]
      | num _ | tf _ | txt _ => simp [eqv]

theorem eqvL_iff : ∀ {a b : List SVal}, eqvL a b = true ↔ a = b
  | [], b => by cases b <;> simp [eqvL]
  | x :: xs, b => by
      cases b with
      | nil => simp [eqvL]
      | cons y ys => simp [eqvL, eqv_iff (a := x) (b := y), eqvL_iff (a := xs) (b := ys)]

end

instance : DecidableEq SVal := fun _ _ => decidable_of_iff _ eqv_iff

/-- The field at a place. -/
def field : List SVal → Nat → SVal
  | [], _ => default
  | x :: _, 0 => x
  | _ :: xs, n + 1 => field xs n

mutual

/-- A value belongs to a sort. -/
def Has : SVal → Srt → Prop
  | .num _, .int => True
  | .tf _, .bool => True
  | .txt _, .str => True
  | .dat k fs, .dt cs => ∃ ss, cs.at? k = some ss ∧ HasL fs ss.toList
  | _, _ => False

def HasL : List SVal → List Srt → Prop
  | [], [] => True
  | v :: vs, s :: ss => Has v s ∧ HasL vs ss
  | _, _ => False

end

theorem has_int {v : SVal} (h : v.Has .int) : ∃ n, v = .num n := by cases v <;> simp_all [Has]
theorem has_bool {v : SVal} (h : v.Has .bool) : ∃ b, v = .tf b := by cases v <;> simp_all [Has]
theorem has_str {v : SVal} (h : v.Has .str) : ∃ s, v = .txt s := by cases v <;> simp_all [Has]
theorem has_dt {v : SVal} {cs : Alts} (h : v.Has (.dt cs)) :
    ∃ k fs ss, v = .dat k fs ∧ cs.at? k = some ss ∧ HasL fs ss.toList := by
  cases v <;> simp only [Has] at h
  obtain ⟨ss, h⟩ := h
  exact ⟨_, _, ss, rfl, h⟩

theorem HasL.field : ∀ {vs : List SVal} {ss : List Srt} {j : Nat} {s : Srt}, HasL vs ss →
    ss[j]? = some s → (SVal.field vs j).Has s
  | _ :: _, _ :: _, 0, _, h, hj => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      rw [HasL] at h
      exact hj ▸ h.1
  | _ :: _, _ :: _, j + 1, _, h, hj => by
      rw [HasL] at h
      exact HasL.field (j := j) h.2 (by simpa using hj)
  | _, [], _, _, _, hj => by simp at hj
  | [], _ :: _, _, _, h, _ => by simp [HasL] at h

end SVal

/-! ## A value of every sort -/

mutual

/-- A fixed value of a sort. Where the standard lets a solver take any value, this one is taken. -/
def Srt.junk : Srt → SVal
  | .int => .num 0
  | .bool => .tf false
  | .str => .txt default
  | .dt cs => .dat 0 cs.junks

def Alts.junks : Alts → List SVal
  | .one fs | .more fs _ => fs.junks

def Srts.junks : Srts → List SVal
  | .nil => []
  | .cons s r => s.junk :: r.junks

end

mutual

theorem Srt.junk_has : ∀ s : Srt, s.junk.Has s
  | .int | .bool | .str => by simp [Srt.junk, SVal.Has]
  | .dt cs => by rw [Srt.junk, SVal.Has]; exact Alts.junks_has cs

theorem Alts.junks_has : ∀ cs : Alts, ∃ ss, cs.at? 0 = some ss ∧ SVal.HasL cs.junks ss.toList
  | .one fs | .more fs _ => ⟨fs, rfl, by rw [Alts.junks]; exact Srts.junks_has fs⟩

theorem Srts.junks_has : ∀ fs : Srts, SVal.HasL fs.junks fs.toList
  | .nil => by simp [Srts.junks, Srts.toList, SVal.HasL]
  | .cons s r => by
      rw [Srts.junks, Srts.toList, SVal.HasL]; exact ⟨Srt.junk_has s, Srts.junks_has r⟩

end

/-! ## Operators -/

/-- `δ` is how a datatype is named: in a question by its constructors, in a script by a number.
`mk d k`: constructor `k` of `d`. `fld d k j`: its field `j`. `tst d k`: whether a value is that
constructor. `div` and `mod` are the solver's own, with a remainder that is never negative. -/
inductive SOp (δ : Type) where
  | add | sub | mul | div | mod | le | lt | eq | and | or | not | imp | ite
  | strLen | strApp
  | mk (d : δ) (k : Nat)
  | fld (d : δ) (k : Nat) (j : Nat)
  | tst (d : δ) (k : Nat)
  deriving DecidableEq, Hashable

/-- The sort of field `j` of constructor `k`. -/
def Alts.fieldSrt (cs : Alts) (k j : Nat) : Option Srt := (cs.at? k).bind (·.toList[j]?)

/-- What an operator does. The standard leaves two things open, and here each is one of the values it
allows: dividing by zero gives zero, and a selector used on another constructor gives the fixed value
of the field's sort. Where the arguments are not of the operator's sorts the answer means nothing;
`SOp.srt` tells where they are. Below a number there are numbers
only, so a condition that sets bounds holds for few values. -/
def sop : SOp Alts → List SVal → SVal
  | .add, [a, b] => .num (a.toInt + b.toInt)
  | .sub, [a, b] => .num (a.toInt - b.toInt)
  | .mul, [a, b] => .num (a.toInt * b.toInt)
  | .div, [a, b] => .num (a.toInt / b.toInt)
  | .mod, [a, b] => .num (a.toInt % b.toInt)
  | .le, [a, b] => .tf (decide (a.toInt ≤ b.toInt))
  | .lt, [a, b] => match a, b with
      | .num a, .num b => .tf (decide (a < b))
      | _, _ => .tf false
  | .eq, [a, b] => .tf (a.eqv b)
  | .and, [a, b] => .tf (a.toBool && b.toBool)
  | .or, [a, b] => .tf (a.toBool || b.toBool)
  | .not, [a] => .tf (!a.toBool)
  | .imp, [a, b] => .tf (!a.toBool || b.toBool)
  | .ite, [c, a, b] => if c.toBool then a else b
  | .strLen, [a] => .num (Gleam.length a.toStr)
  | .strApp, [a, b] => .txt (a.toStr ++ b.toStr)
  | .mk _ k, args => .dat k args
  | .fld cs k j, [a] => match a with
      | .dat m fs => if k == m then SVal.field fs j else (cs.fieldSrt k j).elim default Srt.junk
      | _ => default
  | .tst _ k, [a] => match a with
      | .dat m _ => .tf (k == m)
      | _ => .tf false
  | _, _ => default

/-- The sort an operator gives at arguments of these sorts, where it takes them. -/
def SOp.srt : SOp Alts → List Srt → Option Srt
  | .add, [.int, .int] | .sub, [.int, .int] | .mul, [.int, .int] | .div, [.int, .int]
  | .mod, [.int, .int] => some .int
  | .le, [.int, .int] | .lt, [.int, .int] => some .bool
  | .eq, [s, t] => if s = t then some .bool else none
  | .and, [.bool, .bool] | .or, [.bool, .bool] | .imp, [.bool, .bool] | .not, [.bool] => some .bool
  | .ite, [.bool, s, t] => if s = t then some s else none
  | .strLen, [.str] => some .int
  | .strApp, [.str, .str] => some .str
  | .mk cs k, ss => if (cs.at? k).map Srts.toList = some ss then some (.dt cs) else none
  | .fld cs k j, [s] => if s = .dt cs then cs.fieldSrt k j else none
  | .tst cs k, [s] => if s = .dt cs ∧ k < cs.toList.length then some .bool else none
  | _, _ => none

theorem sop_has {o : SOp Alts} {vs : List SVal} {ss : List Srt} {s : Srt} (h : o.srt ss = some s)
    (hv : SVal.HasL vs ss) : (sop o vs).Has s := by
  have two : ∀ {a b : Srt}, SVal.HasL vs [a, b] → ∃ x y, vs = [x, y] ∧ x.Has a ∧ y.Has b := by
    intro a b h
    match vs, h with
    | [x, y], h => exact ⟨x, y, rfl, by simpa [SVal.HasL] using h⟩
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp [SVal.HasL] at h
  have one : ∀ {a : Srt}, SVal.HasL vs [a] → ∃ x, vs = [x] ∧ x.Has a := by
    intro a h
    match vs, h with
    | [x], h => exact ⟨x, rfl, by simpa [SVal.HasL] using h⟩
    | [], h | _ :: _ :: _, h => simp [SVal.HasL] at h
  unfold SOp.srt at h
  split at h <;> try (cases h; done)
  case h_8 =>
    split at h <;> cases h
    obtain ⟨x, y, rfl, _⟩ := two hv
    simp [sop, SVal.Has]
  case h_13 =>
    split at h <;> cases h
    match vs, hv with
    | [c, x, y], hv =>
      rename_i he
      simp only [SVal.HasL, and_true] at hv
      simp only [sop]; split
      · exact hv.2.1
      · exact he ▸ hv.2.2
    | [], hv | [_], hv | [_, _], hv | _ :: _ :: _ :: _ :: _, hv => simp [SVal.HasL] at hv
  case h_16 =>
    split at h <;> cases h
    rename_i hk
    obtain ⟨fs, hf, rfl⟩ := Option.map_eq_some_iff.1 hk
    rw [sop, SVal.Has]; exact ⟨fs, hf, hv⟩
  case h_17 =>
    split at h <;> try (cases h; done)
    rename_i cs k j _ he
    subst he
    obtain ⟨x, rfl, hx⟩ := one hv
    obtain ⟨m, fs, ts, rfl, hm, hf⟩ := SVal.has_dt hx
    simp only [sop]
    split
    · rename_i hkm
      cases beq_iff_eq.1 hkm
      simp only [Alts.fieldSrt, hm, Option.bind_some] at h
      exact hf.field h
    · rw [h]; exact Srt.junk_has s
  case h_18 =>
    split at h <;> cases h
    rename_i he
    obtain ⟨x, rfl, hx⟩ := one hv
    obtain ⟨m, fs, ts, rfl, _⟩ := SVal.has_dt (he.1 ▸ hx)
    simp [sop, SVal.Has]
  all_goals
    cases h
    first
    | (obtain ⟨x, y, rfl, _⟩ := two hv; simp [sop, SVal.Has]; done)
    | (obtain ⟨x, y, rfl, _⟩ := two hv; simp only [sop]; split <;> simp [SVal.Has])
    | (obtain ⟨x, rfl, _⟩ := one hv; simp [sop, SVal.Has])

/-! ## Function symbols -/

/-- What a table, a list and a bag are read through. One argument for each container it sits inside,
so a table of tables is one symbol of two arguments, and one of no arguments is a constant. -/
inductive FSym where
  | fn (name : String) (dom : List Srt) (cod : Srt)
  /-- Which keys a table holds, the key last. However large the table is, they are finitely many. -/
  | keys (name : String) (outer : List Srt) (key : Srt)
  deriving DecidableEq, Hashable

namespace FSym

def name : FSym → String
  | .fn n _ _ | .keys n _ _ => n

def dom : FSym → List Srt
  | .fn _ d _ => d
  | .keys _ o k => o ++ [k]

def cod : FSym → Srt
  | .fn _ _ s => s
  | .keys .. => .bool

end FSym

/-- These are among finitely many values. -/
def Few (P : SVal → Prop) : Prop := ∃ xs : List SVal, ∀ v, P v → v ∈ xs

/-- **A reading**: what every function symbol does. -/
structure Interp where
  app : FSym → List SVal → SVal
  has : ∀ f xs, (app f xs).Has f.cod
  few : ∀ name outer key xs, Few fun v => (app (.keys name outer key) (xs ++ [v])).toBool = true

end Tazuna.Smt
