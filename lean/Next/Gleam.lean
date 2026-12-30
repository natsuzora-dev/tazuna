import Tazuna.Linter

/-! Gleam's meaning for the operators whose edges differ between languages. A spec means what Gleam
on Erlang means. Observed on gleam 1.19.2 on both targets: `-7 / 2 = -3`, `-7 % 2 = -1`,
`7 / -2 = -3`, `7 % -2 = 1`, `7 / 0 = 0`, `7 % 0 = 0`. -/

namespace Tazuna.Gleam

/-- `/` truncates toward zero, and dividing by zero gives zero. -/
def div (a b : Int) : Int := a.tdiv b

/-- `%` takes the sign of the dividend, and the remainder by zero is zero, where Lean's `Int.tmod`
gives back the dividend. -/
def mod (a b : Int) : Int := if b = 0 then 0 else a.tmod b

/-- `tazuna/string.length` counts code points, where `gleam/string.length` counts graphemes. -/
def length (s : String) : Int := s.length

theorem div_zero (a : Int) : div a 0 = 0 := by simp [div]

theorem mod_zero (a : Int) : mod a 0 = 0 := by simp [mod]

theorem div_add_mod (a b : Int) (h : b ≠ 0) : b * div a b + mod a b = a := by
  simp [div, mod, h, Int.mul_tdiv_add_tmod]

end Tazuna.Gleam
