import Tazuna.Semantics.InputKind
import Tazuna.Semantics.Target

namespace Tazuna.Cli

variable {T : Ir.Program}
open Tazuna.Ir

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

def _root_.Tazuna.Ir.CallKind.word : CallKind → List Char
  | .command => "command".toList
  | .query => "query".toList

/-- A target's id below its service: the group of its kind (`properties` or `outputs`), then what it is of, an owner before
what it owns. -/
def _root_.Tazuna.Ir.Target.levels : Target → List (List (List Char))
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
  | .behavior (.invalidCallers k q) => [["outputs".toList], [k.word, q.toList], ["invalidCallers".toList]]
  | .behavior (.invalidRules k q r) =>
    [["outputs".toList], [k.word, q.toList], ["invalidRules".toList, r.toList]]
  | .behavior (.resolved q) => [["outputs".toList], ["query".toList, q.toList], ["resolved".toList]]
  | .behavior (.event none) => [["outputs".toList], ["event".toList]]
  | .behavior (.event (some k)) => [["outputs".toList], ["event".toList, k.toList]]
  | .behavior (.request x n) => [["outputs".toList], ["request".toList, x.toList, n.toList]]

/-- The names a target's id holds. -/
def _root_.Tazuna.Ir.Target.names : Target → List String
  | .fault (.invariant m r) => m.toList ++ [r]
  | .fault (.ensures c r) => [c, r]
  | .fault .cascade => []
  | .fault (.ownRequest c) => [c]
  | .deadline n => [n]
  | .behavior (.accepted c) | .behavior (.invalidCallers _ c) | .behavior (.resolved c) => [c]
  | .behavior (.rejected c k) => c :: k.toList
  | .behavior (.invalidRules _ q r) => [q, r]
  | .behavior (.event k) => k.toList
  | .behavior (.request x n) => [x, n]

theorem _root_.Tazuna.Ir.CallKind.word_separatorFree (k : CallKind) : SeparatorFree k.word := by
  cases k <;> decide

theorem Target.levels_separatorFree {t : Target} (h : ∀ n ∈ t.names, SeparatorFree n.toList) :
    ∀ l ∈ t.levels, l ≠ [] ∧ ∀ w ∈ l, SeparatorFree w := by
  have kw := CallKind.word_separatorFree
  rcases t with ((_ | m) | ⟨c, _⟩ | _ | c) | n | (c | ⟨c, _ | k⟩ | q | ⟨q, r⟩ | q | (_ | k) | ⟨x, n⟩)
  all_goals
    simp only [Target.names, Option.toList, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true] at h
    simp_all (config := {decide := true}) [Target.levels]
  all_goals first | exact h | exact ⟨kw _, h⟩ | exact ⟨⟨kw _, h.1⟩, h.2⟩

theorem Target.levels_inj {t t' : Target} (h : t.levels = t'.levels) : t = t' := by
  have wi : ∀ {a b : CallKind}, a.word = b.word ↔ a = b := by intro a b; cases a <;> cases b <;> decide
  rcases t with ((_ | m) | ⟨c, _⟩ | _ | c) | n | (c | ⟨c, _ | k⟩ | q | ⟨q, r⟩ | q | (_ | k) | ⟨x, n⟩) <;>
  rcases t' with ((_ | m') | ⟨c', _⟩ | _ | c') | n' | (c' | ⟨c', _ | k'⟩ | q' | ⟨q', r'⟩ | q' | (_ | k') | ⟨x', n'⟩) <;>
  simp (config := {decide := true}) only [Target.levels, List.cons.injEq, List.cons_ne_nil,
    String.toList_inj, wi, and_true, and_false, false_and, true_and, reduceCtorEq] at h ⊢
  all_goals simp_all

/-- A target's id in full: its service, then its levels. `--only` keeps the lines whose id it starts, a line names its
target by it, and the target's example is in the file of the id with `.jsonl`. -/
def _root_.Tazuna.Ir.Target.id (service : String) (t : Target) : List Char :=
  idChars ([service.toList] :: t.levels)

/-- The file of a target's example below examples/generated: the target's id with `.jsonl`. -/
def _root_.Tazuna.Ir.Target.file (service : String) (t : Target) : String :=
  String.ofList (t.id service ++ ".jsonl".toList)

theorem Target.file_inj {s s' : String} {t t' : Target} (hs : SeparatorFree s.toList)
    (hs' : SeparatorFree s'.toList) (ht : ∀ n ∈ t.names, SeparatorFree n.toList) (ht' : ∀ n ∈ t'.names, SeparatorFree n.toList)
    (h : t.file s = t'.file s') : s = s' ∧ t = t' := by
  have he := List.append_cancel_right (String.ofList_inj.1 h)
  have hl : ∀ {u : String} {x : Target}, SeparatorFree u.toList → (∀ n ∈ x.names, SeparatorFree n.toList) →
      ∀ l ∈ [u.toList] :: x.levels, l ≠ [] ∧ ∀ w ∈ l, SeparatorFree w := by
    intro u x hu hx l hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨by simp, by simpa using hu⟩
    · exact Target.levels_separatorFree hx l hm
  have := idChars_inj (hl hs ht) (hl hs' ht') (by simp) (by simp) he
  simp only [List.cons.injEq, String.toList_inj, and_true] at this
  exact ⟨this.1, Target.levels_inj this.2⟩

/-- A target's id, by which a line names it. -/
def targetId (v : ServiceV T) (t : Target) : String := String.ofList (t.id v.name)

def _root_.Tazuna.Ir.Target.breakable : Target → Bool
  | .fault _ | .deadline _ => true
  | .behavior _ => false

/-- What a target's lines read of the service `v` for it: a deadline target's deadline, by its place in
`v.deadlines`. -/
@[reducible] def _root_.Tazuna.Ir.Target.Objects (v : ServiceV T) : Target → Type
  | .deadline n => {j : Fin v.deadlines.length // v.deadlines[j].name = n}
  | .fault _ | .behavior _ => Unit

/-- A target of the service `v` with what its lines read of `v` for it. -/
structure Aimed (v : ServiceV T) where
  target : Target
  objects : target.Objects v

def Aimed.ofDeadline {v : ServiceV T} (j : Fin v.deadlines.length) : Aimed v := ⟨.deadline v.deadlines[j].name, ⟨j, rfl⟩⟩

#guard Target.file "counter" (.fault (.invariant none "no_empty_title")) ==
  "counter/properties/invariant.no_empty_title.jsonl"
#guard Target.file "s" (.fault (.invariant (some "reminder") "sent")) ==
  "s/properties/machine.reminder/invariant.sent.jsonl"
#guard Target.file "s" (.fault (.ensures "add" "grows")) == "s/properties/command.add/ensures.grows.jsonl"
#guard Target.file "s" (.fault .cascade) == "s/properties/cascade.jsonl"
#guard Target.file "s" (.deadline "late") == "s/properties/deadline.late.jsonl"
#guard Target.file "counter" (.behavior (.accepted "add")) == "counter/outputs/command.add/accepted.jsonl"
#guard Target.file "counter" (.behavior (.rejected "add" (some "Full"))) ==
  "counter/outputs/command.add/rejected.Full.jsonl"
#guard Target.file "s" (.behavior (.invalidCallers .query "total")) == "s/outputs/query.total/invalidCallers.jsonl"
#guard Target.file "s" (.behavior (.invalidRules .command "add" "small")) ==
  "s/outputs/command.add/invalidRules.small.jsonl"
#guard Target.file "s" (.behavior (.resolved "open_tasks")) == "s/outputs/query.open_tasks/resolved.jsonl"
#guard Target.file "counter" (.behavior (.event (some "Added"))) == "counter/outputs/event.Added.jsonl"
#guard Target.file "s" (.behavior (.request "mailer" "send")) == "s/outputs/request.mailer.send.jsonl"

end Tazuna.Cli
