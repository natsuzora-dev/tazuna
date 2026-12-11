import Tazuna.Linter
import Tazuna.Enum

/-- Who prints a line of a kind: the launcher, from the Gleam source and its declarations; the engine, which reads the
IR and infers the types the source does not write; or both, each where its own reading shows the case. -/
inductive Tazuna.Reporter : Type
  | launcher
  | engine
  | both
deriving DecidableEq

inductive Tazuna.Restricted : Type
  /-- Syntax the converter's Gleam parser does not read, though `gleam build` accepted it: syntax newer than the parser. -/
  | unreadSyntax
  /-- A Float: SMT reals are not IEEE floats, so a spec counts in Int. -/
  | float
  /-- A String literal holding a code point above U+2FFFF: SMT-LIB strings stop there, so tazuna's strings do too. -/
  | highCodePoint
  /-- A bit array, as a value or a pattern. -/
  | bitArray
  /-- `panic`: a spec names its failures as rejections. -/
  | panic
  /-- `todo`, or a function with an empty body: a spec is finished code. -/
  | todo
  /-- `echo`: debugging output is no part of a spec. -/
  | echo
  /-- `let assert`: a spec names its failures, with case and a rejection. -/
  | letAssert
  /-- `assert`: a property is stated as an invariant or an ensures rule. -/
  | assert
  /-- A list spread `[x, ..xs]`: a spec builds lists as literals. -/
  | listSpread
  /-- A list pattern. -/
  | listPattern
  /-- A string prefix pattern `"a" <> rest`. -/
  | stringPrefixPattern
  /-- An `@external` function: its body is outside Gleam, so it has no meaning to give. -/
  | external
  /-- A function of a module outside the spec's `src/` and tazuna's built-ins, such as the standard library's. -/
  | foreignFunction
  /-- A type of a module outside the spec's `src/` and tazuna's own types. -/
  | foreignType
  /-- A function that calls itself, directly or through others: evaluation must end, and the solver needs it unrolled. -/
  | recursion
  /-- A type or a type alias that holds itself, directly or through others. -/
  | recursiveType
  /-- `==` or `!=` on a type holding functions, also inside a generic function at the type it is called at, or a
  built-in that compares values of such a type, such as a table's keys: Gleam compares functions by reference, which
  means nothing in a spec. -/
  | incomparable
  /-- A function the spec keeps (a handler, a rule, an `on_answer`) captures a local that a kept function's values
  cannot hold, a local function or a structure value, or is itself a local function; the message names the fix. -/
  | keptCapture
  /-- A built-in that keeps a function it is given, such as `tazuna.rule` or `tazuna.command`'s `decide`, named
  without being called: as a value it is passed, returned or stored, and then the function it is called with is no
  longer written at the call, where the spec keeps it as data. -/
  | keepingBuiltinValue
  /-- A structure value (a `Spec`, `Service`, `Command`, `Effect`, ...) where a structure built-in needs data: in a type
  argument of the built-in, such as a command's input type, or in what a function the spec keeps takes or returns; or
  one a function the spec keeps computes, by calling a structure built-in such as `tazuna.bounds` or a function that
  returns a model. A structure value holds functions, so it has no constant. -/
  | structureValue
  /-- A function value that depends on the state or the input, where the solver needs a term: a function picked by a
  `case` or an `if`, or read out of a tuple, a record or a collection. tazuna encodes a function by unfolding its body
  at each call, which needs the function fixed by the code. -/
  | functionChoice
  /-- An import that names a value (a function, constant or constructor) unqualified, as `import gleam/option.{Some}`:
  a spec refers to another module's value only qualified, as `option.Some`, so each value has one spelling and no
  local name can shadow an imported one. Types may be imported unqualified. -/
  | unqualifiedValue
  /-- A module's type referred to qualified where the module imports it unqualified. -/
  | mixedReference
  /-- A record update on a type with several variants, where the code does not show the record's variant: the record
  is no local bound by `as` to a constructor pattern of the variant, matched as a `case` subject by one, or bound by
  `let` to a call of its constructor. -/
  | multiVariantUpdate
  /-- A field access `.label` where the label is no field every variant has at the same place, and the code does not
  show the value's variant as it does for a record update. -/
  | variantField
  /-- A type the spec must write: every parameter and the return type of a module function carry their annotation, as
  does a constant whose value leaves its type open, such as `[]`. A constant's type, written or not, has no type
  variable. -/
  | annotationNeeded
deriving DecidableEq

namespace Tazuna.Restricted

enum_table Restricted

def reporter : Restricted → Reporter
  | highCodePoint | incomparable | keptCapture | keepingBuiltinValue | structureValue | functionChoice | variantField
  | multiVariantUpdate => .engine
  | annotationNeeded => .both
  | unreadSyntax | float | bitArray | panic | todo | echo | letAssert | assert | listSpread | listPattern
  | stringPrefixPattern | external | foreignFunction | foreignType | recursion | recursiveType | unqualifiedValue
  | mixedReference => .launcher

def byEngine (k : Restricted) : Bool := match k.reporter with
  | .launcher => false
  | .engine | .both => true

def byLauncher (k : Restricted) : Bool := match k.reporter with
  | .engine => false
  | .launcher | .both => true

end Tazuna.Restricted
