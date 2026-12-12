import Tazuna.Semantics.InputKind
import Tazuna.Semantics.FaultTarget

namespace Tazuna.Cli
open Tazuna.Ir

/-- A target: a property, which a fault or a late event breaks, or an output kind, which a run reaches. -/
inductive Target where
  | fault (g : FaultTarget)
  | deadline (name : String)
  | behavior (g : BehaviorTarget)
deriving DecidableEq, Repr

/-- What a test input file is of: a target, or a pair of input kinds explore reached one right after the other. -/
inductive TestInput where
  | fault (g : FaultTarget)
  | deadline (name : String)
  | behavior (g : BehaviorTarget)
  | pair (first second : InputKind)
deriving DecidableEq, Repr

def Target.input : Target → TestInput
  | .fault g => .fault g
  | .deadline n => .deadline n
  | .behavior g => .behavior g

inductive InputStep where
  | command (name : String)
  /-- A response to the external's request `name`, sent by the requester (a machine or reaction) with the payload's
  literal parts, and the start of its send site's digest where another response kind agrees on all of those. -/
  | response (external name requester payload : String) (digest : Option String)
  | event (declaredBy : String) (name : String)
  | clock
  | timer (machine : String)
deriving DecidableEq, Repr

def InputStep.text : InputStep → String
  | .command n => "command " ++ n
  | .response x n r p none => s!"response {x}.{n} to {r} {p}"
  | .response x n r p (some d) => s!"response {x}.{n} to {r} {p} ~{d}"
  | .event o n => (InputKind.event o n none).text
  | .clock => "clock"
  | .timer m => "timer " ++ m

/-! A target's id is a path: levels joined by `/`, each level a kind and names joined by `.`. A name holds neither
character (`Illegal.nameCharacters`, and Gleam's syntax for a variant), so the id needs no escaping to name one
target. -/

/-- Parts joined by `c`. -/
def joinBy (c : Char) : List (List Char) → List Char
  | [] => []
  | [w] => w
  | w :: w' :: ws => w ++ c :: joinBy c (w' :: ws)

theorem sep_inj {α : Type} {c : α} : {p q : List α} → c ∉ p → c ∉ q → ∀ {r r' : List α}, p ++ c :: r = q ++ c :: r' →
    p = q ∧ r = r'
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], d :: _, _, hq, _, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; exact absurd (h.1 ▸ List.mem_cons_self) hq
  | d :: _, [], hp, _, _, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; exact absurd (h.1 ▸ List.mem_cons_self) hp
  | d :: p, e :: q, hp, hq, _, _, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := sep_inj (fun m => hp (.tail _ m)) (fun m => hq (.tail _ m)) h
    exact ⟨rfl, rfl⟩

theorem joinBy_inj {c : Char} : {ws ws' : List (List Char)} → (∀ w ∈ ws, c ∉ w) → (∀ w ∈ ws', c ∉ w) → ws ≠ [] →
    ws' ≠ [] → joinBy c ws = joinBy c ws' → ws = ws'
  | [], _, _, _, h, _, _ | _, [], _, _, _, h, _ => absurd rfl h
  | [w], [w'], _, _, _, _, h => by simp only [joinBy] at h; rw [h]
  | [w], w' :: v :: vs, hw, _, _, _, h => by
    simp only [joinBy] at h
    exact absurd (h ▸ List.mem_append_right _ List.mem_cons_self) (hw w List.mem_cons_self)
  | w :: v :: vs, [w'], _, hw', _, _, h => by
    simp only [joinBy] at h
    exact absurd (h.symm ▸ List.mem_append_right _ List.mem_cons_self) (hw' w' List.mem_cons_self)
  | w :: v :: vs, w' :: v' :: vs', hw, hw', _, _, h => by
    simp only [joinBy] at h
    obtain ⟨rfl, h'⟩ := sep_inj (hw w List.mem_cons_self) (hw' w' List.mem_cons_self) h
    rw [joinBy_inj (fun u hu => hw u (.tail _ hu)) (fun u hu => hw' u (.tail _ hu)) (by simp) (by simp) h']

theorem not_mem_joinBy {c d : Char} (hd : d ≠ c) : {ws : List (List Char)} → (∀ w ∈ ws, d ∉ w) → d ∉ joinBy c ws
  | [], _ => by simp [joinBy]
  | [w], h => by simpa [joinBy] using h w (by simp)
  | w :: w' :: ws, h => by
    simp only [joinBy, List.mem_append, List.mem_cons, not_or]
    exact ⟨h w (by simp), hd, not_mem_joinBy hd fun u hu => h u (.tail _ hu)⟩

/-- Whether an id can hold the name as it is: it has neither `.`, which joins a kind and its names, nor `/`, which
joins levels. -/
abbrev SeparatorFree (w : List Char) : Prop := '.' ∉ w ∧ '/' ∉ w

theorem nameChar_separatorFree (c : Char) (h : (c.isLower || c.isDigit || c == '_') = true) : c ≠ '.' ∧ c ≠ '/' := by
  constructor <;> (rintro rfl; revert h; decide)

/-- A name check lets through (`Illegal.nameCharacters`) is one an id holds as written. -/
theorem separatorFree_of_nameOk {s : String} (h : nameOk s = true) : SeparatorFree s.toList := by
  unfold nameOk at h
  cases hs : s.toList with
  | nil => rw [hs] at h; cases h
  | cons c cs =>
    rw [hs] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have hc := nameChar_separatorFree c (by simp [h.1])
    have hcs := fun d hd => nameChar_separatorFree d (h.2 d hd)
    exact ⟨by simpa [List.mem_cons] using ⟨hc.1.symm, fun hd => (hcs _ hd).1 rfl⟩,
      by simpa [List.mem_cons] using ⟨hc.2.symm, fun hd => (hcs _ hd).2 rfl⟩⟩

/-- An id's text: its levels joined by `/`, each level's parts by `.`. -/
def idChars (levels : List (List (List Char))) : List Char := joinBy '/' (levels.map (joinBy '.'))

theorem idChars_inj : {ls ls' : List (List (List Char))} → (∀ l ∈ ls, l ≠ [] ∧ ∀ w ∈ l, SeparatorFree w) →
    (∀ l ∈ ls', l ≠ [] ∧ ∀ w ∈ l, SeparatorFree w) → ls ≠ [] → ls' ≠ [] → idChars ls = idChars ls' → ls = ls' := by
  intro ls ls' h h' hn hn' he
  have slashless : ∀ {ks : List (List (List Char))}, (∀ l ∈ ks, l ≠ [] ∧ ∀ w ∈ l, SeparatorFree w) →
      ∀ w ∈ ks.map (joinBy '.'), '/' ∉ w := by
    intro ks hk w hw
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hw
    exact not_mem_joinBy (by decide) fun u hu => ((hk l hl).2 u hu).2
  have hm := joinBy_inj (slashless h) (slashless h') (by simpa using hn) (by simpa using hn') he
  clear he hn hn'
  induction ls generalizing ls' with
  | nil => cases ls' <;> simp_all
  | cons l ls ih =>
    cases ls' with
    | nil => simp at hm
    | cons l' ls' =>
      simp only [List.map_cons, List.cons.injEq] at hm
      have hl := h l (by simp)
      have hl' := h' l' (by simp)
      rw [joinBy_inj (fun w hw => (hl.2 w hw).1) (fun w hw => (hl'.2 w hw).1) hl.1 hl'.1 hm.1,
        ih (fun k hk => h k (by simp [hk])) (fun k hk => h' k (by simp [hk])) hm.2]

/-- A kind of input as an id's level: the kind, then its names, then the variant where the kind splits by one. -/
def _root_.Tazuna.Ir.InputKind.parts : InputKind → List (List Char)
  | .command c k => "command".toList :: c.toList :: variantPart k
  | .query q k => "query".toList :: q.toList :: variantPart k
  | .response x n k => "response".toList :: x.toList :: n.toList :: variantPart k
  | .event o n k => "event".toList :: o.toList :: n.toList :: variantPart k
  | .clock => ["clock".toList]
  | .timer m => ["timer".toList, m.toList]
where
  variantPart : Option String → List (List Char)
    | some k => [k.toList]
    | none => []

theorem _root_.Tazuna.Ir.InputKind.parts_inj {a b : InputKind} (h : a.parts = b.parts) : a = b := by
  rcases a with ⟨c, _ | k⟩ | ⟨c, _ | k⟩ | ⟨x, n, _ | k⟩ | ⟨o, c, _ | k⟩ | _ | m <;>
  rcases b with ⟨c', _ | k'⟩ | ⟨c', _ | k'⟩ | ⟨x', n', _ | k'⟩ | ⟨o', c', _ | k'⟩ | _ | m' <;>
  simp (config := {decide := true}) only [InputKind.parts, InputKind.parts.variantPart, List.cons.injEq,
    List.cons_ne_nil, String.toList_inj, and_true, and_false, false_and, true_and, reduceCtorEq] at h ⊢
  all_goals simp_all

/-- The names a kind of input holds. -/
def _root_.Tazuna.Ir.InputKind.names : InputKind → List String
  | .command c k | .query c k => c :: k.toList
  | .response x n k | .event x n k => x :: n :: k.toList
  | .clock => []
  | .timer m => [m]

theorem _root_.Tazuna.Ir.InputKind.parts_separatorFree {a : InputKind} (h : ∀ n ∈ a.names, SeparatorFree n.toList) :
    a.parts ≠ [] ∧ ∀ w ∈ a.parts, SeparatorFree w := by
  rcases a with ⟨c, _ | k⟩ | ⟨c, _ | k⟩ | ⟨x, n, _ | k⟩ | ⟨o, c, _ | k⟩ | _ | m <;>
  simp only [InputKind.names, Option.toList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h <;>
  simp_all (config := {decide := true}) [InputKind.parts, InputKind.parts.variantPart] <;> exact h

/-- The kind of a request named `n`, which a service's own names decide: a name is one command or one query. -/
def requestWord (isQuery : String → Bool) (n : String) : List Char :=
  if isQuery n then "query".toList else "command".toList

/-- A test input's id below its service: the group of its kind of target (`properties`, `outputs` or `pairs`), then
what it is of, an owner before what it owns. `isQuery` says which of the service's requests are queries. -/
def TestInput.levels (isQuery : String → Bool) : TestInput → List (List (List Char))
  | .fault (.invariant none r) => [["properties".toList], ["invariant".toList, r.toList]]
  | .fault (.invariant (some m) r) =>
    [["properties".toList], ["machine".toList, m.toList], ["invariant".toList, r.toList]]
  | .fault (.ensures c r) => [["properties".toList], ["command".toList, c.toList], ["ensures".toList, r.toList]]
  | .fault .cascade => [["properties".toList], ["cascade".toList]]
  | .fault (.ownRequest c) => [["properties".toList], ["ownRequest".toList, c.toList]]
  | .deadline n => [["properties".toList], ["deadline".toList, n.toList]]
  | .behavior (.accepted c) => [["outputs".toList], ["command".toList, c.toList], ["accepted".toList]]
  | .behavior (.rejected c none) => [["outputs".toList], ["command".toList, c.toList], ["rejected".toList]]
  | .behavior (.rejected c (some k)) =>
    [["outputs".toList], ["command".toList, c.toList], ["rejected".toList, k.toList]]
  | .behavior (.invalidCallers q) => [["outputs".toList], [requestWord isQuery q, q.toList], ["invalidCallers".toList]]
  | .behavior (.invalidRules q r) =>
    [["outputs".toList], [requestWord isQuery q, q.toList], ["invalidRules".toList, r.toList]]
  | .behavior (.resolved q) => [["outputs".toList], ["query".toList, q.toList], ["resolved".toList]]
  | .behavior (.event none) => [["outputs".toList], ["event".toList]]
  | .behavior (.event (some k)) => [["outputs".toList], ["event".toList, k.toList]]
  | .behavior (.request x n) => [["outputs".toList], ["request".toList, x.toList, n.toList]]
  | .pair a b => [["pairs".toList], a.parts, b.parts]

/-- The names a test input's id holds. -/
def TestInput.names : TestInput → List String
  | .fault (.invariant m r) => m.toList ++ [r]
  | .fault (.ensures c r) => [c, r]
  | .fault .cascade => []
  | .fault (.ownRequest c) => [c]
  | .deadline n => [n]
  | .behavior (.accepted c) | .behavior (.invalidCallers c) | .behavior (.resolved c) => [c]
  | .behavior (.rejected c k) => c :: k.toList
  | .behavior (.invalidRules q r) => [q, r]
  | .behavior (.event k) => k.toList
  | .behavior (.request x n) => [x, n]
  | .pair a b => a.names ++ b.names

theorem requestWord_separatorFree (isQuery : String → Bool) (n : String) : SeparatorFree (requestWord isQuery n) := by
  unfold requestWord; split <;> decide

theorem TestInput.levels_separatorFree {isQuery : String → Bool} {t : TestInput} (h : ∀ n ∈ t.names, SeparatorFree n.toList) :
    ∀ l ∈ t.levels isQuery, l ≠ [] ∧ ∀ w ∈ l, SeparatorFree w := by
  have kw := requestWord_separatorFree isQuery
  rcases t with ((_ | m) | ⟨c, _⟩ | _ | c) | n | (c | ⟨c, _ | k⟩ | q | ⟨q, r⟩ | q | (_ | k) | ⟨x, n⟩) | ⟨a, b⟩
  case pair =>
    simp only [TestInput.names, List.mem_append] at h
    have ha := InputKind.parts_separatorFree (a := a) fun n hn => h n (.inl hn)
    have hb := InputKind.parts_separatorFree (a := b) fun n hn => h n (.inr hn)
    intro l hl
    simp only [TestInput.levels, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨by simp, by decide⟩
    · exact ha
    · exact hb
  all_goals
    simp only [TestInput.names, Option.toList, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true] at h
    simp_all (config := {decide := true}) [TestInput.levels]
  all_goals first | exact h | exact ⟨kw _, h⟩ | exact ⟨⟨kw _, h.1⟩, h.2⟩

theorem TestInput.levels_inj {k k' : String → Bool} {t t' : TestInput} (h : t.levels k = t'.levels k') : t = t' := by
  have pi : ∀ {a b : InputKind}, a.parts = b.parts ↔ a = b := ⟨InputKind.parts_inj, fun h => h ▸ rfl⟩
  have hd : ∀ a : InputKind, a.parts ≠ [] := fun a => by cases a <;> simp [InputKind.parts]
  rcases t with ((_ | m) | ⟨c, _⟩ | _ | c) | n | (c | ⟨c, _ | k⟩ | q | ⟨q, r⟩ | q | (_ | k) | ⟨x, n⟩) | ⟨a, b⟩ <;>
  rcases t' with ((_ | m') | ⟨c', _⟩ | _ | c') | n' | (c' | ⟨c', _ | k'⟩ | q' | ⟨q', r'⟩ | q' | (_ | k') | ⟨x', n'⟩) | ⟨a', b'⟩ <;>
  simp (config := {decide := true}) only [TestInput.levels, List.cons.injEq, List.cons_ne_nil,
    String.toList_inj, pi, and_true, and_false, false_and, true_and, reduceCtorEq] at h ⊢
  all_goals simp_all

/-- A test input's id: its service, then its levels. `--only` keeps the lines whose id it starts, a line names its
target by it, and the input's file is the id with `.jsonl`. -/
def TestInput.id (service : String) (isQuery : String → Bool) (t : TestInput) : List Char :=
  idChars ([service.toList] :: t.levels isQuery)

def TestInput.file (service : String) (isQuery : String → Bool) (t : TestInput) : String :=
  String.ofList (t.id service isQuery ++ ".jsonl".toList)

/-- Two test inputs whose names hold no `.` or `/` have one file only where they are one input of one service. -/
theorem TestInput.file_inj {s s' : String} {k k' : String → Bool} {t t' : TestInput} (hs : SeparatorFree s.toList)
    (hs' : SeparatorFree s'.toList) (ht : ∀ n ∈ t.names, SeparatorFree n.toList) (ht' : ∀ n ∈ t'.names, SeparatorFree n.toList)
    (h : t.file s k = t'.file s' k') : s = s' ∧ t = t' := by
  have he := List.append_cancel_right (String.ofList_inj.1 h)
  have hl : ∀ {u : String} {q : String → Bool} {x : TestInput}, SeparatorFree u.toList → (∀ n ∈ x.names, SeparatorFree n.toList) →
      ∀ l ∈ [u.toList] :: x.levels q, l ≠ [] ∧ ∀ w ∈ l, SeparatorFree w := by
    intro u q x hu hx l hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨by simp, by simpa using hu⟩
    · exact TestInput.levels_separatorFree hx l hm
  have := idChars_inj (hl hs ht) (hl hs' ht') (by simp) (by simp) he
  simp only [List.cons.injEq, String.toList_inj, and_true] at this
  exact ⟨this.1, TestInput.levels_inj this.2⟩

/-- Whether the service's request `n` is a query. -/
def _root_.Tazuna.Ir.ServiceV.isQuery (v : ServiceV) (n : String) : Bool := v.queries.any (·.name == n)

/-- A target's id, by which a line names it. -/
def targetKey (v : ServiceV) (t : Target) : String := String.ofList (t.input.id v.name v.isQuery)

/-- A target's id below its service, which names the target among the service's. -/
def Target.key (v : ServiceV) (t : Target) : String := String.ofList (idChars (t.input.levels v.isQuery))

def TestInput.breakable : TestInput → Bool
  | .fault _ | .deadline _ => true
  | .behavior _ | .pair .. => false

def Target.breakable (t : Target) : Bool := t.input.breakable

/-- A test input's file below examples/generated: its id with `.jsonl`. -/
def traceFile (v : ServiceV) (t : TestInput) : String := t.file v.name v.isQuery

/-- Two test inputs of services whose names, like the inputs' own, hold no `.` or `/` (`Illegal.nameCharacters`, and
Gleam's syntax for a variant's and a handle's) have one file only where they are one input of one service. -/
theorem traceFile_inj {v v' : ServiceV} {t t' : TestInput} (hv : SeparatorFree v.name.toList) (hv' : SeparatorFree v'.name.toList)
    (ht : ∀ n ∈ t.names, SeparatorFree n.toList) (ht' : ∀ n ∈ t'.names, SeparatorFree n.toList)
    (h : traceFile v t = traceFile v' t') : v.name = v'.name ∧ t = t' :=
  TestInput.file_inj hv hv' ht ht' h

private def noQuery : String → Bool := fun _ => false

#guard TestInput.file "counter" noQuery (.fault (.invariant none "no_empty_title")) ==
  "counter/properties/invariant.no_empty_title.jsonl"
#guard TestInput.file "s" noQuery (.fault (.invariant (some "reminder") "sent")) ==
  "s/properties/machine.reminder/invariant.sent.jsonl"
#guard TestInput.file "s" noQuery (.fault (.ensures "add" "grows")) == "s/properties/command.add/ensures.grows.jsonl"
#guard TestInput.file "s" noQuery (.fault .cascade) == "s/properties/cascade.jsonl"
#guard TestInput.file "s" noQuery (.deadline "late") == "s/properties/deadline.late.jsonl"
#guard TestInput.file "counter" noQuery (.behavior (.accepted "add")) == "counter/outputs/command.add/accepted.jsonl"
#guard TestInput.file "counter" noQuery (.behavior (.rejected "add" (some "Full"))) ==
  "counter/outputs/command.add/rejected.Full.jsonl"
#guard TestInput.file "s" (· == "total") (.behavior (.invalidCallers "total")) == "s/outputs/query.total/invalidCallers.jsonl"
#guard TestInput.file "s" (· == "total") (.behavior (.invalidRules "add" "small")) ==
  "s/outputs/command.add/invalidRules.small.jsonl"
#guard TestInput.file "s" noQuery (.behavior (.resolved "open_tasks")) == "s/outputs/query.open_tasks/resolved.jsonl"
#guard TestInput.file "counter" noQuery (.behavior (.event (some "Added"))) == "counter/outputs/event.Added.jsonl"
#guard TestInput.file "s" noQuery (.behavior (.request "mailer" "send")) == "s/outputs/request.mailer.send.jsonl"
#guard TestInput.file "counter" noQuery (.pair (.command "add" none) .clock) == "counter/pairs/command.add/clock.jsonl"
#guard TestInput.file "counter" noQuery (.pair (.timer "reminder") (.command "add" none)) ==
  "counter/pairs/timer.reminder/command.add.jsonl"
#guard TestInput.file "payments" noQuery (.pair (.event "orders" "order_events" (some "OrderCancelled"))
    (.response "payment_gateway" "charge" (some "Ok"))) ==
  "payments/pairs/event.orders.order_events.OrderCancelled/response.payment_gateway.charge.Ok.jsonl"

end Tazuna.Cli
