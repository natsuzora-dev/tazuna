import Tazuna.Ir.Surface
import Tazuna.Ir.Ty

namespace Tazuna.Ir

inductive DslModule where
  | tazuna | bag | table | date | duration | instant | string
deriving Repr, DecidableEq

enum_list DslModule

namespace DslModule

def name : DslModule → String
  | .tazuna => "tazuna"
  | .bag => "tazuna/bag"
  | .table => "tazuna/table"
  | .date => "tazuna/date"
  | .duration => "tazuna/duration"
  | .instant => "tazuna/instant"
  | .string => "tazuna/string"

end DslModule

structure OpaqueType where
  module : DslModule
  name : String
  params : List String
  doc : String
  make : List Ty → Option Ty

inductive Opaque where
  | bag | table | date | duration | instant | id

def Opaque.type : Opaque → OpaqueType
  | .bag => ⟨.bag, "Bag", ["a"], "A multiset: two bags are equal when each value occurs as often in both. Where tazuna puts values in an order the spec does not write, it uses Erlang term order, the order Gleam's Erlang target compares values in; a bag compares as the list of its items in ascending order.",
      fun | [t] => some (.bag t) | _ => none⟩
  | .table => ⟨.table, "Table", ["k", "v"], "A finite map from keys to values; at most one value per key. A table in the data, a machine state, a type that crosses the wire or what a kept function whose result holds no structure value, such as an on_response, captures is keyed by an Int, String, Date or Id, or by a custom type or tuple of these.",
      fun | [k, v] => some (.table k v) | _ => none⟩
  | .date => ⟨.date, "Date", [], "A day of the proleptic Gregorian calendar, held as its day number since 1970-01-01. A spec makes one from its day number, adds days and counts the days between two dates; `tazuna/calendar` reads its year, month, day and weekday.",
      fun | [] => some (.point .day) | _ => none⟩
  | .duration => ⟨.duration, "Duration", [], "A length of time, to the millisecond. Only `milliseconds`, `seconds`, `minutes` and `hours` make one from a number, so every length a spec writes names its unit; `add` sums two.",
      fun | [] => some .span | _ => none⟩
  | .instant => ⟨.instant, "Instant", [], "A point in time, to the millisecond. No spec can write one: it comes from a context's `now`, from an input, or from moving another by a duration.",
      fun | [] => some (.point .ms) | _ => none⟩
  | .id => ⟨.tazuna, "Id", [], "An identifier a step makes fresh, or one from outside the service; ids compare with `==` only. Where tazuna needs an order (machine keys), fresh ids come in the order they were made, by step and then label, before outside ids, which come by name.",
      fun | [] => some .id | _ => none⟩

def opaqueTypes : List OpaqueType :=
  [Opaque.bag, .table, .date, .duration, .instant, .id].map Opaque.type ++
  (Dsl.all.filter (!·.kept)).map fun k => ⟨.tazuna, k.name, k.decl.2.1, k.decl.2.2,
    fun args => if args.length == k.decl.2.1.length then some (.dsl k args) else none⟩

def OpaqueType.qualified (o : OpaqueType) : String := o.module.name ++ "." ++ o.name

def opaqueTy? (name : String) (args : List Ty) : Option Ty :=
  (opaqueTypes.find? (·.qualified == name)).bind (·.make args)

/-- What a type is written as: a name with arguments, a declared type by its index in the type table, or a tuple,
function or type parameter, which have none. -/
inductive TyHead where
  | named (name : String) (args : List Ty)
  | decl (i : Nat) (args : List Ty)
  | tuple (ts : List Ty)
  | fn (ps : List Ty) (r : Ty)
  | param (k : Nat)

def Ty.head : Ty → TyHead
  | .int => .named "Int" []
  | .str => .named "String" []
  | .bool => .named "Bool" []
  | .list t => .named "List" [t]
  | .adt i args => .decl i args
  | .dsl k args => .named (DslModule.tazuna.name ++ "." ++ k.name) args
  | .bag a => .named Opaque.bag.type.qualified [a]
  | .table k v => .named Opaque.table.type.qualified [k, v]
  | .point .day => .named Opaque.date.type.qualified []
  | .point .ms => .named Opaque.instant.type.qualified []
  | .span => .named Opaque.duration.type.qualified []
  | .id => .named Opaque.id.type.qualified []
  | .tuple ts => .tuple ts
  | .fn ps r => .fn ps r
  | .param k => .param k

def TyHead.parts : TyHead → List Ty
  | .named _ args | .decl _ args | .tuple args => args
  | .fn ps r => r :: ps
  | .param _ => []

theorem Ty.sizeOf_head (t : Ty) : ∀ u ∈ t.head.parts, sizeOf u < sizeOf t := by
  intro u hu
  match t with
  | .point .day | .point .ms | .int | .str | .bool | .span | .id | .param _ =>
    simp [Ty.head, TyHead.parts] at hu
  | .list a | .bag a => simp [Ty.head, TyHead.parts] at hu; subst hu; simp
  | .table k v => simp [Ty.head, TyHead.parts] at hu; rcases hu with rfl | rfl <;> simp <;> omega
  | .tuple ts | .adt _ ts | .dsl _ ts =>
    simp only [Ty.head, TyHead.parts] at hu; have := List.sizeOf_lt_of_mem hu; simp; omega
  | .fn ps r =>
    simp only [Ty.head, TyHead.parts, List.mem_cons] at hu
    rcases hu with rfl | hu
    · simp; omega
    · have := List.sizeOf_lt_of_mem hu; simp; omega

#guard [Ty.bag .int, .table .int .str, .point .day, .point .ms, .span, .id].all fun t => match t.head with
  | .named n args => (opaqueTy? n args).any fun u => (Ty.same u t).isSome
  | _ => false

end Tazuna.Ir
