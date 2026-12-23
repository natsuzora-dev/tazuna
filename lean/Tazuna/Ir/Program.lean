import Tazuna.Ir.Table
import Tazuna.Ir.Content
import Tazuna.Ir.ExprWithin

namespace Tazuna.Ir

/-- A value's type rests on the signatures alone; running a value takes the program, so a value has one meaning. -/
structure Program extends Signatures where
  code : Code toSignatures

instance : Coe Program Signatures := ⟨Program.toSignatures⟩

structure Loaded (T : Program) where
  declared : List (Declaration × NodeRef)
  declared_eq : declared.map (·.1) = T.declarations
  table : TableOk T
  ok : T.code.All (Ty.Ok T true)
  infos : T.code.SiteInfos

structure Loaded.Placed {T : Program} (W : NodeRef → Prop) (p : Loaded T) : Prop where
  code : T.code.Placed W
  declared : ∀ d ∈ p.declared, W d.2

theorem Loaded.within {T : Program} (p : Loaded T) : T.code.Within T.has :=
  Code.all_mono (fun _ h => h.within) p.ok

end Tazuna.Ir
