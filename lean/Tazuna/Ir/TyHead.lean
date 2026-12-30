import Tazuna.Ir.Surface
import Tazuna.Ir.Ty

namespace Tazuna.Ir

structure OpaqueType where
  module : DslModule
  name : String
  params : List String
  doc : String
  make : List Ty → Option Ty

inductive Opaque where
  | bag | table | date | duration | instant | id

def Opaque.type : Opaque → OpaqueType
  | .bag => ⟨.bag, "Bag", ["a"], "A multiset: two bags are equal when each value occurs as often in both.\n\nWhere tazuna puts values in an order that the spec does not write, it uses Erlang term order, the order in which Gleam's Erlang target compares values.\nA bag then compares as the list of its items in ascending order.",
      fun | [t] => some (.bag t) | _ => none⟩
  | .table => ⟨.table, "Table", ["k", "v"], "A finite map from keys to values, with at most one value per key.\n\nThe key must be an Int, String, Date or Id, or a custom type or tuple of these, for a table in any of these places:\n\n- the data, or a machine's state\n- a value that a line of a trace carries: a payload, a result, a rejection or an event\n- what a function that the spec keeps, such as a rule, `decide`, `apply` or `on_response`, takes from around it",
      fun | [k, v] => some (.table k v) | _ => none⟩
  | .date => ⟨.date, "Date", [], "A day of the proleptic Gregorian calendar, held as its day number since 1970-01-01.\n\nA spec makes one from its day number, adds days and counts the days between two dates.\n`tazuna/calendar` reads its year, month, day and weekday.",
      fun | [] => some (.point .day) | _ => none⟩
  | .duration => ⟨.duration, "Duration", [], "A length of time, to the millisecond.\n\nOnly `milliseconds`, `seconds`, `minutes` and `hours` make one from a number, so every length that a spec writes names its unit.\n`add` sums two.",
      fun | [] => some .span | _ => none⟩
  | .instant => ⟨.instant, "Instant", [], "A point in time, to the millisecond.\n\nNo spec can write one.\nIt comes from the `now` of a context, from an input, or from moving another by a duration.",
      fun | [] => some (.point .ms) | _ => none⟩
  | .id => ⟨.tazuna, "Id", [], "An identifier that a step makes fresh, or one from outside the service.\n\nIds compare with `==` only.\n\nWhere tazuna needs an order, as for machine keys, fresh ids come before outside ids.\nFresh ids come in the order in which they were made, by step and then by label.\nOutside ids come by name.",
      fun | [] => some .id | _ => none⟩

def opaqueTypes : List OpaqueType :=
  [Opaque.bag, .table, .date, .duration, .instant, .id].map Opaque.type ++
  (Dsl.all.filter (!·.kept)).map fun k => ⟨.tazuna, k.name, k.decl.2.1, k.decl.2.2,
    fun args => if args.length == k.decl.2.1.length then some (.dsl k args) else none⟩

def OpaqueType.qualified (o : OpaqueType) : String := o.module.name ++ "." ++ o.name

def opaqueTy? (name : String) (args : List Ty) : Option Ty :=
  (opaqueTypes.find? (·.qualified == name)).bind (·.make args)

inductive TyHead where
  | named (name : String) (args : List Ty)
  | decl (n : TypeName) (args : List Ty)
  | tuple (ts : List Ty)
  | fn (ps : List Ty) (r : Ty)
  | param (k : Nat)

def Ty.head : Ty → TyHead
  | .int => .named "Int" []
  | .str => .named "String" []
  | .bool => .named "Bool" []
  | .list t => .named "List" [t]
  | .adt n args => .decl n args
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
