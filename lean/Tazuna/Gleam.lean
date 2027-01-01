import Tazuna.Linter

/-! Gleam's meaning for text, and for the operators whose edges differ between languages. A spec means
what Gleam on Erlang means. Observed on gleam 1.19.2 on both targets: `-7 / 2 = -3`, `-7 % 2 = -1`,
`7 / -2 = -3`, `7 % -2 = 1`, `7 / 0 = 0`, `7 % 0 = 0`. -/

namespace Tazuna.Gleam

/-- The largest code point of a text: the solver's own text (SMT-LIB's) ends here. -/
def maxChar : Nat := 0x2FFFF

def inRange (s : String) : Bool := s.toList.all (·.toNat ≤ maxChar)

/-- A text: what a `String` of a spec holds. A literal or an input with a code point above `maxChar`
is refused where it is read, so what is proved of every text is proved of every text a spec meets. -/
abbrev Str := { s : String // inRange s = true }

namespace Str

def append (a b : Str) : Str :=
  ⟨a.1 ++ b.1, by simp only [inRange, String.toList_append, List.all_append, Bool.and_eq_true]
                  exact ⟨a.2, b.2⟩⟩

instance : Append Str := ⟨append⟩

/-- The text of a string, where it is one. -/
def of? (s : String) : Option Str := if h : inRange s = true then some ⟨s, h⟩ else none

instance : Inhabited Str := ⟨⟨"", rfl⟩⟩

end Str

/-- A literal text. -/
macro:max "str!" s:str : term => `((⟨$s, by decide⟩ : Str))

/-- `/` truncates toward zero, and dividing by zero gives zero. -/
def div (a b : Int) : Int := a.tdiv b

/-- `%` takes the sign of the dividend, and the remainder by zero is zero, where Lean's `Int.tmod`
gives back the dividend. -/
def mod (a b : Int) : Int := if b = 0 then 0 else a.tmod b

/-- `tazuna/string.length` counts code points, where `gleam/string.length` counts graphemes. -/
def length (s : Str) : Int := s.1.length

theorem div_zero (a : Int) : div a 0 = 0 := by simp [div]

theorem mod_zero (a : Int) : mod a 0 = 0 := by simp [mod]

theorem div_add_mod (a b : Int) (h : b ≠ 0) : b * div a b + mod a b = a := by
  simp [div, mod, h, Int.mul_tdiv_add_tmod]

/-- By a division whose remainder is never negative. -/
theorem div_eq (a b : Int) :
    div a b = if b = 0 then 0 else if 0 ≤ a then a / b else 0 - (0 - a) / b := by
  unfold div
  split
  · subst b; exact Int.tdiv_zero a
  split
  · exact Int.tdiv_eq_ediv_of_nonneg (by assumption)
  · rw [Int.zero_sub, Int.zero_sub, ← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.neg_tdiv, Int.neg_neg]

theorem mod_eq (a b : Int) :
    mod a b = if b = 0 then 0 else if 0 ≤ a then a % b else 0 - (0 - a) % b := by
  unfold mod
  split
  · rfl
  split
  · exact Int.tmod_eq_emod_of_nonneg (by assumption)
  · rw [Int.zero_sub, Int.zero_sub, ← Int.tmod_eq_emod_of_nonneg (by omega), Int.neg_tmod, Int.neg_neg]

end Tazuna.Gleam
