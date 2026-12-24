import Tazuna.Ir.Table
import Tazuna.Ir.Content
import Tazuna.Ir.ExprWithin

namespace Tazuna.Ir

/-- A value's type rests on the signatures alone; running a value takes the program, so a value has one meaning. -/
structure Program extends Signatures where
  code : Code toSignatures

instance : Coe Program Signatures := ⟨Program.toSignatures⟩

/-- The program's types are sound, and each type its definitions name is one of them. -/
structure Program.Sound (T : Program) : Prop where
  table : TableOk T
  types : T.code.All (Ty.Ok T true)

theorem Program.Sound.within {T : Program} (h : T.Sound) : T.code.Within T.has := Code.all_mono (fun _ h => h.within) h.types

/-- A sound program whose source references are all ones `W` holds of. -/
structure Program.SoundAt (T : Program) (W : NodeRef → Prop) : Prop extends T.Sound where
  placed : T.code.Placed W

structure Loaded (T : Program) where
  declared : List (Declaration × NodeRef)
  declared_eq : declared.map (·.1) = T.declarations
  sound : T.Sound

structure Loaded.Placed {T : Program} (W : NodeRef → Prop) (p : Loaded T) : Prop where
  code : T.code.Placed W
  declared : ∀ d ∈ p.declared, W d.2

end Tazuna.Ir
