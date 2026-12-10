import Tazuna.Enum
import Tazuna.Wire

namespace Tazuna

open Trace (Wire)

/-- A field of an output line, top-level or nested in one of its objects. The constructor's name is the key, so no two
fields share a key, and `LineField.spec` gives each one meaning and one shape. -/
inductive LineField where
  | message | file | line | col | service | scenario | scenarioStep | stage | «by» | step | trace | snapshot
  | target | only | tag | rule | machine | command | query | request | external | requester | name | variant | source | response | within
  | payload | digest | firstInput | secondInput
  | cause | format | reads | rules | key | jsonType | held | string | fresh | time | now | what | part | handle | count
  | assumes | checkedBy | lateBy | why | «open» | looked
  | scope | model | bounds | atMost | «except» | field | stepsAtMost | resourceLimit | tries | depth | stopped | exploreDepth
  | exploreStates | itemsAtMost | waits | values | inputKind | inputFields | type | boundaries | modelValues | outsideIds
  | uncoveredTimes | coverage | pairsReached | pairsUnreached
  | state | input | after | outcome | fault | out | breaks | trigger | steps | expected | actual | gap
  | explained | unit | means | next | contract | exit| basis | backedBy | reason | fields | version
  | number | value | least | measure | spent | budget | states | transitions
  | nameScope | other | customType | namedBy | handleKind | declaredBy | role | setting
deriving DecidableEq

enum_list LineField

ctor_names LineField

/-- The field's key: its constructor's name (the constructors `name` and `key` hold the plain words). -/
def LineField.toKey : LineField → String := LineField.ctorName

theorem inj_of_nodup_map {α β : Type} {f : α → β} : {l : List α} → (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l →
    f a = f b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | x :: l, h, a, b, ha, hb, he => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (he ▸ List.mem_map_of_mem hb') h.1
    · exact absurd (he.symm ▸ List.mem_map_of_mem ha') h.1
    · exact inj_of_nodup_map h.2 ha' hb' he

set_option maxRecDepth 100000 in
/-- No two fields share a key. -/
theorem LineField.toKey_inj {f g : LineField} (h : f.toKey = g.toKey) : f = g :=
  inj_of_nodup_map nodup (LineField.mem_all f) (LineField.mem_all g) h
where
  nodup : (LineField.all.map LineField.toKey).Nodup := by decide

end Tazuna
