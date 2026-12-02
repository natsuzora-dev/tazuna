import Tazuna.Linter
import Tazuna.Enum

/-- Gleam outside the subset Lean gives meaning to, by kind: the spec must change. The converter reports what it reads
off the syntax, and elaboration (`Tazuna.Ir.Elab`) what meaning decides (`byEngine`), so each rule is decided in one
place. The launcher's copy of the converter's kinds is generated (`lake exe gen-dsl`). -/
inductive Tazuna.Restricted : Type
  /-- Syntax the converter's Gleam parser does not read: a syntax error, or syntax newer than the parser. `gleam run -m
  tazuna` does not compile the spec's own package, so `gleam build` shows which: fix the error, or write the syntax
  another way. -/
  | unreadSyntax
  /-- Code the converter's typing rejects: types that do not match, or a module, value, field or constructor it does not
  find. `gleam run -m tazuna` does not compile the spec's own package, so `gleam build` shows Gleam's error. Where `gleam
  build` accepts the spec, the finding is a tazuna bug to report. -/
  | illTyped
  /-- A Float: SMT reals are not IEEE floats, so a spec counts in Int. -/
  | float
  /-- A String literal holding a code point above U+2FFFF: SMT-LIB strings stop there, so tazuna's strings do too. -/
  | highCodePoint
  /-- A bit array, as a value or a pattern: hold the data as an Int, a String or a custom type. -/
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
  /-- A list pattern: read the list as a bag, `bag.from_list(items)`, with `tazuna/bag`'s functions. -/
  | listPattern
  /-- A string prefix pattern `"a" <> rest`: compare whole strings with `==`, or keep the parts in fields of their own. -/
  | stringPrefixPattern
  /-- An `@external` function: its body is outside Gleam, so it has no meaning to give. -/
  | external
  /-- A function of a module outside the spec's `src/` and tazuna's built-ins, such as the standard library's: use
  `tazuna/bag`, `tazuna/table`, `tazuna/string`, `tazuna/date`, `tazuna/duration` or `tazuna/instant`, or write the
  function in `src/`. -/
  | foreignFunction
  /-- A type of a module outside the spec's `src/` and tazuna's own types. -/
  | foreignType
  /-- A function that calls itself, directly or through others: evaluation must end, and the solver needs it unrolled. -/
  | recursion
  /-- A type that holds itself, directly or through others: keep the nested values in a table keyed by an id. -/
  | recursiveType
  /-- `==` or `!=` on a type holding functions, also inside a generic function at the type it is called at, or a
  built-in that compares values of such a type, such as a table's keys: Gleam compares functions by reference, which
  means nothing in a spec. -/
  | incomparable
  /-- A function the spec keeps (a handler, a rule, an `on_answer`) captures a local that a kept function's values
  cannot hold, a local function or a structure value, or is itself a local function; the message names the fix. -/
  | keptCapture
  /-- A structure value (a `Spec`, `Service`, `Command`, `Effect`, ...) where a structure built-in needs data: in a type
  argument of the built-in, such as a command's input type, or in what a function the spec keeps takes or returns. A
  structure value holds functions, so it has no constant. -/
  | structureValue
  /-- A name defined in a module and also imported unqualified into it: each name means one thing. -/
  | shadowedImport
  /-- A module's value or type referred to both qualified and unqualified in one module: write it one way. -/
  | mixedReference
  /-- A record update on a type with several variants: build the variant with its constructor. -/
  | multiVariantUpdate
  /-- A field access `.label` where the label is no field every variant has at the same place: match the variant with
  case. -/
  | variantField
  /-- A constructor called through a pipe or `use`, or used as a function value: write it applied to every argument. -/
  | constructorValue
  /-- A type the converter cannot infer alone: every parameter and the return type of a module function carry their
  annotation, as do a constant whose value leaves its type open, such as `[]`, and a value whose field is read before
  anything fixes its type. -/
  | annotationNeeded
  /-- The root module defines no `spec() -> tazuna.Spec`, or defines `spec` with another type. -/
  | rootSpec
deriving DecidableEq

namespace Tazuna.Restricted

enum_table Restricted

/-- Whether elaboration reports the kind, not the converter: rules about types and captures, which the elaborated
program decides. -/
def byEngine : Restricted → Bool
  | highCodePoint | incomparable | keptCapture | structureValue => true
  | unreadSyntax | illTyped | float | bitArray | panic | todo | echo | letAssert | assert | listSpread | listPattern
  | stringPrefixPattern | external | foreignFunction | foreignType | recursion | recursiveType | shadowedImport
  | mixedReference | multiVariantUpdate | variantField | constructorValue | annotationNeeded | rootSpec => false

end Tazuna.Restricted
