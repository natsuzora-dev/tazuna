import Next.Trace.Line

/-! What stands in an object that is only written, never read: each field with what it says. The value that such an object
is made of has a part for each field and no other, by its type. So no field can be forgotten, and none can be there that
is not told of in `explain`. -/

namespace Tazuna.Say

open Trace (Json)

/-- How a value is written, and what each field within it says. -/
structure Shape (α : Type) where
  write : α → Json
  inside : List (String × String) := []

/-- Some fields that go together. -/
structure Part where
  {Holds : Type}
  /-- each with what it says, and after it those within it, as `state.now` -/
  fields : List (String × String)
  write : Holds → List (String × Json)

/-- What is written for these parts: a value for each. -/
@[reducible] def Row : List Part → Type
  | [] => Unit
  | p :: ps => p.Holds × Row ps

def Row.write : (ps : List Part) → Row ps → List (String × Json)
  | [], _ => []
  | p :: ps, (x, xs) => p.write x ++ Row.write ps xs

namespace Shape

def json : Shape Json := { write := id }
def text : Shape String := { write := .str }
def number : Shape Int := { write := .num }
def count : Shape Nat := { write := fun n => .num n }
def bool : Shape Bool := { write := .bool }

def list {α : Type} (s : Shape α) : Shape (List α) := { s with write := fun xs => .arr (xs.map s.write) }

def object (ps : List Part) : Shape (Row ps) := { write := fun r => .obj (r.write ps), inside := ps.flatMap (·.fields) }

/-- An object with a key for each topic, or whatever else the spec names. -/
def byName {α : Type} (s : Shape α) : Shape (List (String × α)) :=
  { s with write := fun xs => .obj (xs.map fun (k, x) => (k, s.write x)) }

/-- What a type of its own writes as. -/
def of {α β : Type} (f : α → β) (s : Shape β) : Shape α := { s with write := fun x => s.write (f x) }

end Shape

/-- Always there. -/
@[reducible] def field {α : Type} (name about : String) (s : Shape α) : Part where
  fields := (name, about) :: s.inside.map fun (n, a) => (s!"{name}.{n}", a)
  write x := [(name, s.write x)]

/-- There together, or none of them. -/
@[reducible] def perhaps (ps : List Part) : Part where
  Holds := Option (Row ps)
  fields := ps.flatMap (·.fields)
  write := fun x => x.elim [] (Row.write ps)

/-- Left out where it would be empty. -/
@[reducible] def some? {α : Type} (name about : String) (s : Shape α) : Part where
  Holds := List α
  fields := (field name about s).fields
  write := fun xs => if xs.isEmpty then [] else (field name about s.list).write xs

/-- One of these, and a first field that says which. -/
@[reducible] def oneOf (name about : String) (cases : List (String × List Part)) : Part where
  Holds := (i : Fin cases.length) × Row cases[i].2
  fields := (name, about ++ ": " ++ ", ".intercalate (cases.map fun c => s!"`{c.1}`")) :: cases.flatMap fun c => c.2.flatMap (·.fields)
  write := fun ⟨i, r⟩ => (name, .str cases[i].1) :: r.write cases[i].2

/-- A list for each of these that there is something of, and there is something of at least one. -/
@[reducible] def anyOf (lists : List (String × String × ((α : Type) × Shape α))) : Part where
  Holds := { xs : List ((i : Fin lists.length) × lists[i].2.2.1) // xs ≠ [] }
  fields := lists.flatMap fun l => (field l.1 l.2.1 l.2.2.2).fields
  write := fun xs => (List.finRange lists.length).filterMap fun i =>
    let mine := xs.1.filterMap fun x => if x.1 = i then some (lists[x.1].2.2.2.write x.2) else none
    if mine.isEmpty then none else some (lists[i].1, .arr mine)

/-- Something of one of the lists is written. -/
theorem anyOf_some {lists : List (String × String × ((α : Type) × Shape α))} (xs : (anyOf lists).Holds) :
    (anyOf lists).write xs ≠ [] := by
  obtain ⟨xs, h⟩ := xs
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs =>
    intro no
    have := List.filterMap_eq_nil_iff.1 no x.1 (List.mem_finRange _)
    simp at this

end Tazuna.Say
