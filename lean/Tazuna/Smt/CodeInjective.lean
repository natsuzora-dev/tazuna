import Tazuna.Smt.EncodeRelThm
import Tazuna.Semantics.Equivariance

namespace Tazuna.Smt

open Tazuna.Ir

variable {L : LayoutTypes}

theorem idVal_inj {d : Nat} {x y : IdV} (h : idVal d x = idVal d y) : x = y := by
  cases x <;> cases y <;> simp_all [idVal, Int.natCast_inj, Subtype.ext_iff]


end Tazuna.Smt
