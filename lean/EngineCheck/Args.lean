import Tazuna.Linter

/-! What a part of `engine-check` was asked for. A word that it does not know is an error, and so is a part of a name
that no spec has: else a check that is misspelt checks nothing and passes. -/

namespace EngineCheck

structure Args where
  flags : List String := []
  options : List (String × String) := []
  /-- parts of the names of the specs that are meant, and all are meant where there is none -/
  parts : List String := []

def Args.read (flags options args : List String) : IO Args :=
  args.foldrM (init := {}) fun a to =>
    match a.splitOn "=" with
    | [name, value] =>
      if options.contains name then return { to with options := (name, value) :: to.options }
      else throw (.userError s!"there is no option {name}=")
    | _ =>
      if flags.contains a then return { to with flags := a :: to.flags }
      else if a.startsWith "-" then throw (.userError s!"there is no option {a}")
      else return { to with parts := a :: to.parts }

def Args.number (a : Args) (name : String) (usual : Nat) : IO Nat := match a.options.lookup name with
  | none => return usual
  | some value => match value.toNat? with
    | some n => return n
    | none => throw (.userError s!"{name}={value} is no number")

/-- Those with one of the parts in their names. -/
def Args.meant {α : Type} (a : Args) (name : α → String) (all : List α) : IO (List α) := do
  let has (x : α) (part : String) : Bool := ((name x).splitOn part).length > 1
  for part in a.parts do
    if !all.any (has · part) then throw (.userError s!"no name of a spec has {part}")
  return if a.parts.isEmpty then all else all.filter fun x => a.parts.any (has x)

end EngineCheck
