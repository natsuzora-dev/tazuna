import Tazuna.Enum
import Tazuna.Wire

namespace Tazuna

open Trace (Wire)

/-- A field of an output line, top-level or nested in one of its objects. The constructor's name is the key, so no two
fields share a key, and `LineField.spec` gives each one meaning and one shape. -/
inductive LineField where
  | message | file | line | col | service | scenario | scenarioStep | stage | question | step | trace | snapshot
  | target | only | tag | rule | machine | command | query | request | external | requester | name | variant | source | response | within
  | payload | digest | firstInput | secondInput
  | cause | format | reads | rules | key | jsonType | held | string | fresh | time | now | what | part | handle | count | ms
  | assumes | checkedBy | lateBy
  | scope | model | bounds | atMost | «except» | field | stepsAtMost | resourceLimit | tries | depth | stopped | exploreDepth
  | exploreStates | itemsAtMost | waits | values | inputKind | inputFields | type | boundaries | modelValues | outsideIds
  | uncoveredTimes | untried | coverage
  | state | input | after | outcome | fault | out | breaks | trigger | steps | expected | actual | gap
  | explained | unit | means | next | contract | exit| basis | byVerdict | targetTags | backedBy | reason | fields | version
  | «where» | number | value | least | measure | spent | budget | states | transitions | verdict
deriving DecidableEq

enum_list LineField

ctor_names LineField

/-- The field's key: its constructor's name (the constructors `name` and `key` hold the plain words). -/
def LineField.toKey : LineField → String := LineField.ctorName

#guard (LineField.all.map LineField.toKey).eraseDups.length == LineField.all.length

/-- A line's fields, or those of one of its objects, each with its value. -/
abbrev LineFields := List (LineField × Wire)

/-- An object of a line, keyed by its fields. -/
def LineField.object (fs : LineFields) : Wire := .obj (fs.map fun (f, w) => (f.toKey, w))

end Tazuna
