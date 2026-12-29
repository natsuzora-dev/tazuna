import Tazuna.Linter
import Tazuna.Enum

/-- Who prints a line of a kind: the launcher, from the Gleam source and its declarations; the engine, which reads the
IR and infers the types the source does not write; or both, for a kind that is no rule of the spec subset, such as a
bug or a system's refusal that either program meets. -/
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
  /-- A type that holds itself, directly or through others. -/
  | recursiveType
  /-- `==` or `!=` on a type holding functions, also inside a generic function at the type it is called at, or a
  built-in that compares values of such a type, such as a table's keys: Gleam compares functions by reference, which
  means nothing in a spec. -/
  | incomparable
  /-- A function the spec keeps (a handler, a rule, an `on_response`) captures a local that a kept function's values
  cannot hold, a local function or a structure value, or is itself a local function; the message names the fix. -/
  | keptCapture
  /-- A built-in that keeps a function it is given, such as `tazuna.rule` or `tazuna.command`'s `decide`, named
  without being called: as a value it is passed, returned or stored, and then the function it is called with is no
  longer written at the call, where tazuna reads it. -/
  | keepingBuiltinValue
  /-- A structure value (a `Spec`, `Service`, `Command`, `Request`, ...) where a structure built-in takes none:
  in a type argument of the built-in, such as a command's payload type, or in what a function the spec keeps takes or returns; or
  one a function the spec keeps, other than a `query`'s, computes, by calling a structure built-in such as
  `tazuna.bounds` or a function that returns a model. A structure value holds functions, so it has no constant. -/
  | structureValue
  /-- A function value that depends on the state or the input, where the solver needs a term: a function picked by a
  `case` or an `if`, or read out of a tuple, a record or a collection. tazuna encodes a function by unfolding its body
  at each call, which needs the function fixed by the code. A `query`'s `validates` and `resolve` need no term, since
  prove asks nothing of it; an `own_query`'s do. -/
  | functionChoice
  /-- An import that names a type or a value unqualified, as `import gleam/option.{type Option, Some}`: a spec refers
  to another module's name only qualified, as `option.Option(Int)` and `option.Some`, so each name has one spelling
  and no local name can shadow an imported one. -/
  | unqualifiedImport
  /-- A record update on a type with several variants. An update is only of a type with one variant, whatever the
  code around it shows of the record's variant; a `case` pattern reads the fields of any other, and its constructor
  builds the new value. -/
  | multiVariantUpdate
  /-- A field access `.label` where the label is no field every variant has at the same place. `.label` reads only
  such a field, whatever the code around it shows of the value's variant; a `case` pattern reads any other. -/
  | variantField
  /-- A type the spec must write: every parameter and the return type of a module function carry their annotation, as
  does every constant. A constant's type has no type variable. -/
  | annotationNeeded
  /-- A type alias, `type Name = ...`. A spec names each type by the one name its declaration gives it, so a type a
  line or a trace names has one spelling; a custom type with one variant gives a type a second name that Gleam tells
  apart. -/
  | typeAlias
deriving DecidableEq

namespace Tazuna.Restricted

enum_table Restricted

/-- Whether the engine prints the kind's line; the launcher prints every other kind's, so one program reports each. -/
def byEngine : Restricted → Bool
  | highCodePoint | incomparable | keptCapture | keepingBuiltinValue | structureValue | functionChoice | variantField
  | multiVariantUpdate => true
  | unreadSyntax | float | bitArray | panic | todo | echo | letAssert | assert | listSpread | listPattern
  | stringPrefixPattern | external | foreignFunction | foreignType | recursion | recursiveType
  | unqualifiedImport | annotationNeeded | typeAlias => false

def byLauncher (k : Restricted) : Bool := !k.byEngine

def reporter (k : Restricted) : Reporter := if k.byEngine then .engine else .launcher

end Tazuna.Restricted
