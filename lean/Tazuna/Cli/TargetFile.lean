import Tazuna.Semantics.InputKind
import Tazuna.Semantics.FaultTarget

/-! The file explore and search write a target's trace to: `<service>/<target words>.jsonl`, where the words read as the target's
text (`place accepted`, `event Created`, `request mail.send`, `open+tasks answered`) and each name in them is
form-encoded as HTML forms encode a URL's query: a space is `+`, and every other byte but an ASCII letter, digit, `_` or
`-` is percent-encoded, so a name holds no space, dot or slash. Distinct targets of distinct
services get distinct files (`targetFile_inj`), so no target's trace overwrites or removes another's. -/

namespace Tazuna.Cli
open Tazuna.Ir

/-- Whether an own effect asks for a command or a query. -/
inductive RequestKind where
  | command
  | query
deriving DecidableEq, Repr

/-- An own kind as a commute target names it: a label read off what it is, its command or query by name and, where
another own kind has the same name, the function that writes its `on_answer` (`SiteId.global`); where that function
writes several of the name's, the label is shared, so each also carries a short digest of its kind (`ownDigest`), as
Unison and git abbreviate a hash only as far as it stays unique. -/
structure OwnName where
  kind : RequestKind
  name : String
  answeredIn : Option (String × Option String) := none
deriving DecidableEq, Repr

/-- What a line is about. Every line of `prove`, `explore` and `search` about a target names one of these. -/
inductive Target where
  /-- A rule, an own effect's acceptance or the cascade bound, which a fault breaks. -/
  | fault (g : FaultTarget)
  /-- A response, which a run breaks by answering late. -/
  | response (name : String)
  /-- A class of out line, which a run reaches. -/
  | behavior (g : GenTarget)
  /-- Two waiting own effects of these kinds, `first` running first, ending otherwise than the other order (T5's
  `Step.Commutes`). -/
  | commute (first second : OwnName)
  /-- An input of kind `second` right after one of kind `first`, which a run takes. -/
  | pair (first second : InputKind)
deriving DecidableEq, Repr

/-- Whether a file name writes the byte as itself: an ASCII letter or digit, `_` or `-`. -/
def plainByte (n : Nat) : Bool :=
  let c := Char.ofNat n
  n < 128 && (c.isAlphanum || c == '_' || c == '-')

def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

def hexValue (c : Char) : Nat := if c.toNat < 58 then c.toNat - 48 else c.toNat - 55

/-- A byte in a file name: itself where it is plain, `+` for a space, else `%` and its two upper-case hex digits. -/
def escByte (n : Nat) : List Char :=
  if plainByte n then [Char.ofNat n] else if n = 32 then ['+'] else ['%', hexDigit (n / 16), hexDigit (n % 16)]

/-- A name in a file name: each byte of its UTF-8 form escaped, so it holds no space, dot or slash. -/
def escName (s : String) : List Char := s.toUTF8.data.toList.flatMap (escByte ·.toNat)

/-- The byte a file name's text starts with, and the text after it. -/
def unescOne : List Char → Option (Nat × List Char)
  | '%' :: h :: l :: rest => some (hexValue h * 16 + hexValue l, rest)
  | '+' :: rest => some (32, rest)
  | c :: rest => some (c.toNat, rest)
  | [] => none

theorem escByte_facts : ∀ n < 256,
    (plainByte n = true → Char.ofNat n ≠ '%' ∧ Char.ofNat n ≠ '+' ∧ (Char.ofNat n).toNat = n ∧ Char.ofNat n ≠ ' ' ∧
      Char.ofNat n ≠ '.' ∧ Char.ofNat n ≠ '/') ∧
    (plainByte n = false ∧ n ≠ 32 → hexValue (hexDigit (n / 16)) * 16 + hexValue (hexDigit (n % 16)) = n ∧
      ∀ c ∈ [' ', '.', '/'], hexDigit (n / 16) ≠ c ∧ hexDigit (n % 16) ≠ c) := by
  decide +kernel


theorem unescOne_escByte {n : Nat} (hn : n < 256) (rest : List Char) :
    unescOne (escByte n ++ rest) = some (n, rest) := by
  obtain ⟨hp, he⟩ := escByte_facts n hn
  unfold escByte
  cases h : plainByte n
  · by_cases h32 : n = 32
    · subst h32; simp [unescOne]
    · simp only [Bool.false_eq_true, ↓reduceIte, h32, List.cons_append, List.nil_append, unescOne, (he ⟨h, h32⟩).1]
  · obtain ⟨hpct, hplus, hval, -⟩ := hp h
    simp only [↓reduceIte, List.cons_append, List.nil_append]
    unfold unescOne
    split
    · rename_i heq; simp only [List.cons.injEq] at heq; exact absurd heq.1 hpct
    · rename_i heq; simp only [List.cons.injEq] at heq; exact absurd heq.1 hplus
    · rename_i heq; simp only [List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq; simp [hval]
    · rename_i heq; cases heq

theorem escByte_ne_nil (n : Nat) : escByte n ≠ [] := by
  unfold escByte; split <;> (try split) <;> simp

/-- An escaped byte holds no space, dot or slash, the characters that part a target's file name. -/
theorem not_mem_escByte {n : Nat} (hn : n < 256) : ∀ c ∈ [' ', '.', '/'], c ∉ escByte n := by
  obtain ⟨hp, he⟩ := escByte_facts n hn
  intro c hc
  unfold escByte
  cases h : plainByte n
  · by_cases h32 : n = 32
    · subst h32
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> decide
    obtain ⟨-, hd⟩ := he ⟨h, h32⟩
    obtain ⟨a, b⟩ := hd c hc
    simp only [Bool.false_eq_true, ↓reduceIte, h32, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, Ne.symm a, Ne.symm b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  · obtain ⟨-, -, -, a, b, d⟩ := hp h
    simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact Ne.symm a
    · exact Ne.symm b
    · exact Ne.symm d

theorem flatMap_escByte_inj : (bs bs' : List UInt8) → bs.flatMap (escByte ·.toNat) = bs'.flatMap (escByte ·.toNat) →
    bs = bs'
  | [], [], _ => rfl
  | [], b :: _, h => by simp only [List.flatMap_nil, List.flatMap_cons] at h; exact absurd (List.append_eq_nil_iff.1 h.symm).1 (escByte_ne_nil _)
  | b :: _, [], h => by simp only [List.flatMap_nil, List.flatMap_cons] at h; exact absurd (List.append_eq_nil_iff.1 h).1 (escByte_ne_nil _)
  | b :: bs, b' :: bs', h => by
    simp only [List.flatMap_cons] at h
    have h1 := unescOne_escByte b.toNat_lt (bs.flatMap (escByte ·.toNat))
    rw [h, unescOne_escByte b'.toNat_lt] at h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    rw [UInt8.toNat_inj.1 h1.1.symm, flatMap_escByte_inj bs bs' h1.2.symm]

theorem escName_inj {a b : String} (h : escName a = escName b) : a = b := by
  have hb := flatMap_escByte_inj _ _ h
  apply String.toByteArray_inj.1
  show a.toUTF8 = b.toUTF8
  cases ha : a.toUTF8; cases hb' : b.toUTF8
  simp only [ha, hb'] at hb
  rw [Array.toList_inj.1 hb]

theorem not_mem_escName (s : String) : ∀ c ∈ [' ', '.', '/'], c ∉ escName s := by
  intro c hc
  simp only [escName, List.mem_flatMap, not_exists, not_and]
  exact fun b _ => not_mem_escByte b.toNat_lt c hc

/-- A command's or query's name as the first word of its target's file: its escaped name, with the `e` escaped where
that spells `event`, so it never reads as an event target's first word. -/
def leadName (s : String) : List Char := if escName s = "event".toList then "%65vent".toList else escName s

theorem escName_ne_e65 (s : String) : escName s ≠ "%65vent".toList := by
  intro h
  unfold escName at h
  cases hb : s.toUTF8.data.toList with
  | nil => rw [hb] at h; cases h
  | cons b bs =>
    rw [hb, List.flatMap_cons] at h
    have h1 := unescOne_escByte b.toNat_lt (bs.flatMap (escByte ·.toNat))
    rw [h] at h1
    have hv : b.toNat = 101 := by
      have : unescOne "%65vent".toList = some (101, "vent".toList) := by decide
      rw [this] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; exact h1.1.symm
    rw [hv] at h
    have : escByte 101 = ['e'] := by decide
    rw [this] at h; cases h

theorem leadName_inj {a b : String} (h : leadName a = leadName b) : a = b := by
  unfold leadName at h
  split at h <;> split at h
  · exact escName_inj (by rename_i h1 h2; rw [h1, h2])
  · exact absurd h.symm (escName_ne_e65 b)
  · exact absurd h (escName_ne_e65 a)
  · exact escName_inj h

theorem leadName_ne_event (s : String) : leadName s ≠ "event".toList := by
  unfold leadName; split
  · decide
  · assumption

theorem not_mem_leadName (s : String) : ' ' ∉ leadName s := by
  unfold leadName; split
  · decide
  · exact not_mem_escName s ' ' (by simp)

/-- The words of a target's file name, joined by spaces: what its text reads, with each name escaped. -/
def _root_.Tazuna.Ir.GenTarget.words : GenTarget → List (List Char)
  | .accepted c => [leadName c, "accepted".toList]
  | .rejected c (some k) => [leadName c, "rejected".toList, escName k]
  | .rejected c none => [leadName c, "rejected".toList]
  | .invalidCaller q => [leadName q, "invalid".toList, "%28not".toList, "in".toList, "callers%29".toList]
  | .invalid q (some r) => [leadName q, "invalid".toList, escName r]
  | .invalid q none => [leadName q, "invalid".toList, "%28a".toList, "computed".toList, "name%29".toList]
  | .answered q => [leadName q, "answered".toList]
  | .event (some k) => ["event".toList, escName k]
  | .event none => ["event".toList]
  | .request x n => ["request".toList, escName x ++ '.' :: escName n]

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

theorem ne_dotted {w : List Char} (hw : '.' ∉ w) (x n : String) : w ≠ escName x ++ '.' :: escName n :=
  fun h => hw (h ▸ List.mem_append_right _ List.mem_cons_self)

theorem _root_.Tazuna.Ir.GenTarget.words_inj {g g' : GenTarget} (h : g.words = g'.words) : g = g' := by
  have lead : ∀ {a b}, leadName a = leadName b ↔ a = b := ⟨leadName_inj, fun h => h ▸ rfl⟩
  have esc : ∀ {a b}, escName a = escName b ↔ a = b := ⟨escName_inj, fun h => h ▸ rfl⟩
  have ev : ∀ {a}, leadName a = "event".toList ↔ False := ⟨leadName_ne_event _, False.elim⟩
  have ev' : ∀ {a}, "event".toList = leadName a ↔ False := ⟨fun h => leadName_ne_event _ h.symm, False.elim⟩
  have dot : ∀ {w : List Char}, '.' ∉ w → ∀ {x n}, (w = escName x ++ '.' :: escName n ↔ False) :=
    fun hw => ⟨ne_dotted hw _ _, False.elim⟩
  have dot' : ∀ {w : List Char}, '.' ∉ w → ∀ {x n}, (escName x ++ '.' :: escName n = w ↔ False) :=
    fun hw => ⟨fun h => ne_dotted hw _ _ h.symm, False.elim⟩
  have dotted : ∀ {x n x' n'}, escName x ++ '.' :: escName n = escName x' ++ '.' :: escName n' ↔ x = x' ∧ n = n' := by
    intro x n x' n'
    refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
    obtain ⟨h1, h2⟩ := sep_inj (not_mem_escName x '.' (by simp)) (not_mem_escName x' '.' (by simp)) h
    exact ⟨escName_inj h1, escName_inj h2⟩
  rcases g with c | ⟨c, _ | k⟩ | q | ⟨q, _ | r⟩ | q | (_ | k) | ⟨x, n⟩ <;>
  rcases g' with c' | ⟨c', _ | k'⟩ | q' | ⟨q', _ | r'⟩ | q' | (_ | k') | ⟨x', n'⟩ <;>
  simp (config := {decide := true}) only [GenTarget.words, List.cons.injEq, List.cons_ne_nil, lead, esc, ev, ev',
    dotted, dot (w := "accepted".toList) (by decide), dot (w := "rejected".toList) (by decide),
    dot (w := "invalid".toList) (by decide), dot (w := "answered".toList) (by decide),
    dot' (w := "accepted".toList) (by decide), dot' (w := "rejected".toList) (by decide),
    dot' (w := "answered".toList) (by decide), and_true, and_false,
    false_and, reduceCtorEq] at h ⊢
  all_goals (try simp only [true_and] at h); all_goals (first | (subst h; rfl) | (obtain ⟨rfl, rfl⟩ := h; rfl))


/-- Words joined by spaces. -/
def joinWords : List (List Char) → List Char
  | [] => []
  | [w] => w
  | w :: w' :: ws => w ++ ' ' :: joinWords (w' :: ws)

theorem joinWords_inj : {ws ws' : List (List Char)} → (∀ w ∈ ws, ' ' ∉ w) → (∀ w ∈ ws', ' ' ∉ w) → ws ≠ [] →
    ws' ≠ [] → joinWords ws = joinWords ws' → ws = ws'
  | [], _, _, _, h, _, _ | _, [], _, _, _, h, _ => absurd rfl h
  | [w], [w'], _, _, _, _, h => by simp only [joinWords] at h; rw [h]
  | [w], w' :: v :: vs, hw, _, _, _, h => by
    simp only [joinWords] at h
    exact absurd (h ▸ List.mem_append_right _ List.mem_cons_self) (hw w List.mem_cons_self)
  | w :: v :: vs, [w'], _, hw', _, _, h => by
    simp only [joinWords] at h
    exact absurd (h.symm ▸ List.mem_append_right _ List.mem_cons_self) (hw' w' List.mem_cons_self)
  | w :: v :: vs, w' :: v' :: vs', hw, hw', _, _, h => by
    simp only [joinWords] at h
    obtain ⟨rfl, h'⟩ := sep_inj (hw w List.mem_cons_self) (hw' w' List.mem_cons_self) h
    rw [joinWords_inj (fun u hu => hw u (.tail _ hu)) (fun u hu => hw' u (.tail _ hu)) (by simp) (by simp) h']

theorem _root_.Tazuna.Ir.GenTarget.words_spaceless (g : GenTarget) : ∀ w ∈ g.words, ' ' ∉ w := by
  have e := fun s => not_mem_escName s ' ' (by simp)
  have l := not_mem_leadName
  cases g with
  | rejected c k => cases k <;> simp (config := {decide := true}) [GenTarget.words, e, l]
  | invalid q r => cases r <;> simp (config := {decide := true}) [GenTarget.words, e, l]
  | event k => cases k <;> simp (config := {decide := true}) [GenTarget.words, e]
  | _ => simp (config := {decide := true}) [GenTarget.words, e, l]

/-- A name as a word of a pair's file: its escaped name, with the `t` escaped where that spells `then`, so it never
reads as the word that parts the two kinds. -/
def pairName (s : String) : List Char := if escName s = "then".toList then "%74hen".toList else escName s

theorem escName_ne_t74 (s : String) : escName s ≠ "%74hen".toList := by
  intro h
  unfold escName at h
  cases hb : s.toUTF8.data.toList with
  | nil => rw [hb] at h; cases h
  | cons b bs =>
    rw [hb, List.flatMap_cons] at h
    have h1 := unescOne_escByte b.toNat_lt (bs.flatMap (escByte ·.toNat))
    rw [h] at h1
    have hv : b.toNat = 116 := by
      have : unescOne "%74hen".toList = some (116, "hen".toList) := by decide
      rw [this] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; exact h1.1.symm
    rw [hv] at h
    have : escByte 116 = ['t'] := by decide
    rw [this] at h; cases h

theorem pairName_inj {a b : String} (h : pairName a = pairName b) : a = b := by
  unfold pairName at h
  split at h <;> split at h
  · exact escName_inj (by rename_i h1 h2; rw [h1, h2])
  · exact absurd h.symm (escName_ne_t74 b)
  · exact absurd h (escName_ne_t74 a)
  · exact escName_inj h

theorem pairName_ne_then (s : String) : pairName s ≠ "then".toList := by
  unfold pairName; split
  · decide
  · assumption

theorem not_mem_pairName (s : String) : ∀ c ∈ [' ', '.', '/'], c ∉ pairName s := by
  unfold pairName; split
  · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl <;> decide
  · exact not_mem_escName s

/-- The words of an input kind in a pair's file: what its text reads, with each name escaped (`pairName`). -/
def _root_.Tazuna.Ir.InputKind.words : InputKind → List (List Char)
  | .command c k => ["command".toList, pairName c] ++ variantWords k
  | .query q k => ["query".toList, pairName q] ++ variantWords k
  | .answer x n k => ["answer".toList, escName x ++ '.' :: escName n] ++ variantWords k
  | .event s k => ["event".toList, pairName s] ++ variantWords k
  | .clock none => ["clock".toList]
  | .clock (some m) => ["clock".toList, "firing".toList, pairName m]
where
  variantWords : Option String → List (List Char)
    | some k => [pairName k]
    | none => []

theorem _root_.Tazuna.Ir.InputKind.words_inj {a b : InputKind} (h : a.words = b.words) : a = b := by
  have pn : ∀ {x y}, pairName x = pairName y ↔ x = y := ⟨pairName_inj, fun h => h ▸ rfl⟩
  have dotted : ∀ {x n x' n'}, escName x ++ '.' :: escName n = escName x' ++ '.' :: escName n' ↔ x = x' ∧ n = n' := by
    intro x n x' n'
    refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
    obtain ⟨h1, h2⟩ := sep_inj (not_mem_escName x '.' (by simp)) (not_mem_escName x' '.' (by simp)) h
    exact ⟨escName_inj h1, escName_inj h2⟩
  rcases a with ⟨c, _ | k⟩ | ⟨c, _ | k⟩ | ⟨x, n, _ | k⟩ | ⟨c, _ | k⟩ | (_ | m) <;>
  rcases b with ⟨c', _ | k'⟩ | ⟨c', _ | k'⟩ | ⟨x', n', _ | k'⟩ | ⟨c', _ | k'⟩ | (_ | m') <;>
  simp (config := {decide := true}) only [InputKind.words, InputKind.words.variantWords, List.cons_append,
    List.nil_append, List.cons.injEq, List.cons_ne_nil, pn, dotted, and_true, and_false, false_and,
    reduceCtorEq] at h ⊢
  all_goals simp_all

theorem _root_.Tazuna.Ir.InputKind.words_spaceless (a : InputKind) : ∀ w ∈ a.words, ' ' ∉ w := by
  have p := fun s => not_mem_pairName s ' ' (by simp)
  have e := fun s => not_mem_escName s ' ' (by simp)
  rcases a with ⟨c, _ | k⟩ | ⟨c, _ | k⟩ | ⟨x, n, _ | k⟩ | ⟨c, _ | k⟩ | (_ | m) <;>
  simp (config := {decide := true}) [InputKind.words, InputKind.words.variantWords, p, e]

theorem _root_.Tazuna.Ir.InputKind.words_slashless (a : InputKind) : ∀ w ∈ a.words, '/' ∉ w := by
  have p := fun s => not_mem_pairName s '/' (by simp)
  have e := fun s => not_mem_escName s '/' (by simp)
  rcases a with ⟨c, _ | k⟩ | ⟨c, _ | k⟩ | ⟨x, n, _ | k⟩ | ⟨c, _ | k⟩ | (_ | m) <;>
  simp (config := {decide := true}) [InputKind.words, InputKind.words.variantWords, p, e]

theorem _root_.Tazuna.Ir.InputKind.then_not_mem (a : InputKind) : "then".toList ∉ a.words := by
  have p : ∀ s, ¬['t', 'h', 'e', 'n'] = pairName s := fun s h => pairName_ne_then s (Eq.symm h)
  have d : ∀ x n, ¬['t', 'h', 'e', 'n'] = escName x ++ '.' :: escName n := fun x n h =>
    absurd (h ▸ List.mem_append_right _ List.mem_cons_self : '.' ∈ ['t', 'h', 'e', 'n']) (by decide)
  rcases a with ⟨c, _ | k⟩ | ⟨c, _ | k⟩ | ⟨x, n, _ | k⟩ | ⟨c, _ | k⟩ | (_ | m) <;>
  simp (config := {decide := true}) [InputKind.words, InputKind.words.variantWords, p, d]

/-- The words of a pair's file: the first kind's words, `then`, and the second kind's. -/
def pairWords (a b : InputKind) : List (List Char) := a.words ++ "then".toList :: b.words

theorem pairWords_spaceless (a b : InputKind) : ∀ w ∈ pairWords a b, ' ' ∉ w := fun w hw => by
  simp only [pairWords, List.mem_append, List.mem_cons] at hw
  rcases hw with hw | rfl | hw
  · exact a.words_spaceless w hw
  · decide
  · exact b.words_spaceless w hw

theorem pairWords_inj {a b a' b' : InputKind} (h : pairWords a b = pairWords a' b') : a = a' ∧ b = b' := by
  obtain ⟨ha, hb⟩ := sep_inj a.then_not_mem a'.then_not_mem h
  exact ⟨InputKind.words_inj ha, InputKind.words_inj hb⟩

theorem not_mem_leadName_slash (s : String) : '/' ∉ leadName s := by
  unfold leadName; split
  · decide
  · exact not_mem_escName s '/' (by simp)

theorem _root_.Tazuna.Ir.GenTarget.words_slashless (g : GenTarget) : ∀ w ∈ g.words, '/' ∉ w := by
  have e := fun s => not_mem_escName s '/' (by simp)
  have l := not_mem_leadName_slash
  cases g with
  | rejected c k => cases k <;> simp (config := {decide := true}) [GenTarget.words, e, l]
  | invalid q r => cases r <;> simp (config := {decide := true}) [GenTarget.words, e, l]
  | event k => cases k <;> simp (config := {decide := true}) [GenTarget.words, e]
  | _ => simp (config := {decide := true}) [GenTarget.words, e, l]

theorem paren_not_mem_escByte : ∀ n < 256, '(' ∉ escByte n := by decide +kernel

theorem paren_not_mem_escName (s : String) : '(' ∉ escName s := by
  simp only [escName, List.mem_flatMap, not_exists, not_and]
  exact fun b _ => paren_not_mem_escByte b.toNat b.toNat_lt

/-- A name as a word of a commute target's file: its escaped name, with the `a` escaped where that spells `and`, so
it never reads as the word that parts the two own kinds. -/
def andName (s : String) : List Char := if escName s = "and".toList then "%61nd".toList else escName s

theorem escName_ne_a61 (s : String) : escName s ≠ "%61nd".toList := by
  intro h
  unfold escName at h
  cases hb : s.toUTF8.data.toList with
  | nil => rw [hb] at h; cases h
  | cons b bs =>
    rw [hb, List.flatMap_cons] at h
    have h1 := unescOne_escByte b.toNat_lt (bs.flatMap (escByte ·.toNat))
    rw [h] at h1
    have hv : b.toNat = 97 := by
      have : unescOne "%61nd".toList = some (97, "nd".toList) := by decide
      rw [this] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; exact h1.1.symm
    rw [hv] at h
    have : escByte 97 = ['a'] := by decide
    rw [this] at h; cases h

theorem andName_inj {a b : String} (h : andName a = andName b) : a = b := by
  unfold andName at h
  split at h <;> split at h
  · exact escName_inj (by rename_i h1 h2; rw [h1, h2])
  · exact absurd h.symm (escName_ne_a61 b)
  · exact absurd h (escName_ne_a61 a)
  · exact escName_inj h

theorem andName_ne_and (s : String) : andName s ≠ "and".toList := by
  unfold andName; split
  · decide
  · assumption

theorem not_mem_andName (s : String) : ∀ c ∈ [' ', '.', '/'], c ∉ andName s := by
  unfold andName; split
  · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl <;> decide
  · exact not_mem_escName s

/-- The digest that tells an own kind from the others of its label, as a word: `~` and the digest, escaped. -/
def digestWord (d : String) : List Char := '~' :: escName d

/-- The words of an own kind in a commute target's file: what its text reads, with each name escaped (`andName`). -/
def OwnName.words (o : OwnName) : List (List Char) :=
  ["own".toList, (match o.kind with | .command => "command" | .query => "query").toList, andName o.name] ++
    match o.answeredIn with
    | none => []
    | some (g, none) => ["in".toList, andName g]
    | some (g, some d) => ["in".toList, andName g, digestWord d]

theorem OwnName.words_inj {a b : OwnName} (h : a.words = b.words) : a = b := by
  have an : ∀ {x y}, andName x = andName y ↔ x = y := ⟨andName_inj, fun h => h ▸ rfl⟩
  have nw : ∀ {k k'}, digestWord k = digestWord k' ↔ k = k' :=
    ⟨fun h => escName_inj (List.cons.inj h).2, fun h => h ▸ rfl⟩
  obtain ⟨ka, na, _ | ⟨ga, _ | ia⟩⟩ := a <;> obtain ⟨kb, nb, _ | ⟨gb, _ | ib⟩⟩ := b <;>
    cases ka <;> cases kb <;>
    simp (config := {decide := true}) only [OwnName.words, List.cons_append, List.nil_append, List.cons.injEq,
      List.cons_ne_nil, an, nw, and_true, and_false, false_and, reduceCtorEq, OwnName.mk.injEq,
      Option.some.injEq, Prod.mk.injEq] at h ⊢
  all_goals simp_all

theorem OwnName.words_clean (o : OwnName) : ∀ w ∈ o.words, ' ' ∉ w ∧ '/' ∉ w ∧ "and".toList ≠ w := by
  have a := fun s => And.intro (not_mem_andName s ' ' (by simp)) (not_mem_andName s '/' (by simp))
  have ne : ∀ s, ¬ ['a', 'n', 'd'] = andName s := fun s h => andName_ne_and s (Eq.symm h)
  have nt : ∀ k, ' ' ∉ digestWord k ∧ '/' ∉ digestWord k ∧ ¬ ['a', 'n', 'd'] = digestWord k := fun k => by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simp only [digestWord, List.mem_cons] at h
      exact h.elim (by decide) (not_mem_escName k ' ' (by simp))
    · simp only [digestWord, List.mem_cons] at h
      exact h.elim (by decide) (not_mem_escName k '/' (by simp))
    · simp [digestWord] at h
  obtain ⟨k, n, _ | ⟨g, _ | i⟩⟩ := o <;> cases k <;>
    simp (config := {decide := true}) [OwnName.words, a, ne, nt]

theorem OwnName.words_sep (o : OwnName) : ∀ w ∈ o.words, ' ' ∉ w ∧ '/' ∉ w :=
  fun w hw => ⟨(o.words_clean w hw).1, (o.words_clean w hw).2.1⟩

/-- A rule's name as a word: its escaped name, or `(computed)` for every name the spec computes, which no escaped
name spells, as `(` is escaped. -/
def ruleWord : Option String → List Char
  | some r => escName r
  | none => "(computed)".toList

theorem ruleWord_inj {a b : Option String} : ruleWord a = ruleWord b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hp : '(' ∈ "(computed)".toList := by decide
  cases a <;> cases b <;> simp only [ruleWord] at h
  · rfl
  · exact absurd (h ▸ hp) (paren_not_mem_escName _)
  · exact absurd (h.symm ▸ hp) (paren_not_mem_escName _)
  · rw [escName_inj h]

theorem not_mem_ruleWord (r : Option String) : ∀ c ∈ [' ', '/'], c ∉ ruleWord r := by
  intro c hc
  cases r with
  | some r =>
    refine not_mem_escName r c ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
    rcases hc with rfl | rfl <;> simp
  | none => simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> decide

/-- The words of a target a run breaks: a word naming its kind first, then its names, each escaped. -/
def breakWords : Target → List (List Char)
  | .fault (.invariant none r) => ["invariant".toList, ruleWord r]
  | .fault (.invariant (some m) r) => ["machine".toList, escName m, "invariant".toList, ruleWord r]
  | .fault (.ensures c r) => ["ensures".toList, escName c, ruleWord r]
  | .fault .cascade => ["cascade".toList, "bound".toList]
  | .fault (.effect c) => ["effect".toList, escName c, "accepted".toList]
  | .response n => ["response".toList, escName n]
  | .commute a b => "commute".toList :: (a.words ++ "and".toList :: b.words)
  | _ => []

/-- Whether a run breaks the target: a target a fault breaks, a response or a commute target. -/
def Target.breakable : Target → Bool
  | .fault _ | .response _ | .commute .. => true
  | _ => false

theorem breakWords_spaceless (t : Target) : ∀ w ∈ breakWords t, ' ' ∉ w ∧ '/' ∉ w := by
  have e := fun s => And.intro (not_mem_escName s ' ' (by simp)) (not_mem_escName s '/' (by simp))
  have r := fun o => And.intro (not_mem_ruleWord o ' ' (by simp)) (not_mem_ruleWord o '/' (by simp))
  rcases t with ((_ | m) | ⟨c, _⟩ | _ | c) | n | _ | ⟨a, b⟩ | _ <;>
    simp (config := {decide := true}) [breakWords, e, r]
  rintro w (hw | rfl | hw)
  · exact a.words_sep w hw
  · decide
  · exact b.words_sep w hw

theorem breakWords_inj {t t' : Target} (ht : t.breakable = true) (ht' : t'.breakable = true)
    (h : breakWords t = breakWords t') : t = t' := by
  have esc : ∀ {a b}, escName a = escName b ↔ a = b := ⟨escName_inj, fun h => h ▸ rfl⟩
  have own : ∀ {a b a' b' : OwnName}, a.words ++ "and".toList :: b.words = a'.words ++ "and".toList :: b'.words →
      a = a' ∧ b = b' := by
    intro a b a' b' h
    have na : ∀ o : OwnName, "and".toList ∉ o.words := fun o hm => (o.words_clean _ hm).2.2 rfl
    obtain ⟨h1, h2⟩ := sep_inj (na a) (na a') h
    exact ⟨OwnName.words_inj h1, OwnName.words_inj h2⟩
  rcases t with ((_ | m) | ⟨c, _⟩ | _ | c) | n | _ | ⟨a, b⟩ | _ <;>
  rcases t' with ((_ | m') | ⟨c', _⟩ | _ | c') | n' | _ | ⟨a', b'⟩ | _ <;>
  simp (config := {decide := true}) only [Target.breakable, breakWords, List.cons.injEq, esc, ruleWord_inj,
    and_true, and_false, false_and, reduceCtorEq, Bool.false_eq_true, Target.commute.injEq] at h ht ht' ⊢
  all_goals first
    | exact own (by simpa using h)
    | simp_all

/-- The directory under a service's a target's trace is written to, and the words of its file. -/
def Target.traceWords : Target → Option (List Char × List (List Char))
  | .behavior g => some ([], g.words)
  | .fault g => some ("violated/".toList, breakWords (.fault g))
  | .response n => some ("violated/".toList, breakWords (.response n))
  | .pair a b => some ("pairs/".toList, pairWords a b)
  | .commute a b => some ("violated/".toList, breakWords (.commute a b))

/-- Where explore and search write a target's trace, relative to their directory: the service's escaped name, a slash,
the target's directory (none for a behavior target, `violated/` for a target a run breaks, `pairs/` for a pair of input
kinds), its words joined by spaces, `.jsonl`. Each name is escaped as HTML forms encode a
URL's query, and a word that a name could spell is kept apart (`leadName`, `pairName`, `andName`, `ruleWord`), so distinct targets
of distinct services get distinct files (`traceFile_inj`) and no trace overwrites or removes another. -/
def traceFile (service : String) (t : Target) : Option String :=
  t.traceWords.map fun (d, ws) => String.ofList (escName service ++ '/' :: d ++ joinWords ws ++ ".jsonl".toList)

theorem not_mem_joinWords {c : Char} (hc : c ≠ ' ') : {ws : List (List Char)} → (∀ w ∈ ws, c ∉ w) → c ∉ joinWords ws
  | [], _ => by simp [joinWords]
  | [w], h => by simpa [joinWords] using h w (by simp)
  | w :: w' :: ws, h => by
    simp only [joinWords, List.mem_append, List.mem_cons, not_or]
    exact ⟨h w (by simp), fun h' => hc h', not_mem_joinWords hc fun u hu => h u (.tail _ hu)⟩

theorem traceFile_inj {s s' : String} {t t' : Target} {f : String} (h : traceFile s t = some f)
    (h' : traceFile s' t' = some f) : s = s' ∧ t = t' := by
  unfold traceFile at h h'
  obtain ⟨⟨d, ws⟩, hw, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨⟨d', ws'⟩, hw', he⟩ := Option.map_eq_some_iff.1 h'
  have he := String.ofList_inj.1 he
  simp only [List.cons_append, List.append_assoc] at he
  obtain ⟨h1, h2⟩ := sep_inj (not_mem_escName s' '/' (by simp)) (not_mem_escName s '/' (by simp)) he
  refine ⟨(escName_inj h1).symm, ?_⟩
  have h2 : d' ++ joinWords ws' = d ++ joinWords ws := by
    simpa only [List.append_assoc] using List.append_cancel_right (by simpa only [List.append_assoc] using h2)
  -- A file's words hold no slash, so its directory is the part before its last slash.
  have slashless : ∀ {u : Target} {d ws}, u.traceWords = some (d, ws) → '/' ∉ joinWords ws := by
    intro u d ws hu
    refine not_mem_joinWords (by decide) ?_
    rcases u with g | n | g | _ | ⟨a, b⟩ <;> simp only [Target.traceWords, Option.some.injEq, Prod.mk.injEq]
      at hu <;> obtain ⟨rfl, rfl⟩ := hu
    · exact fun w hw => (breakWords_spaceless _ w hw).2
    · exact fun w hw => (breakWords_spaceless _ w hw).2
    · exact g.words_slashless
    · exact fun w hw => (breakWords_spaceless _ w hw).2
    · intro w hw
      simp only [pairWords, List.mem_append, List.mem_cons] at hw
      have p : ∀ k : InputKind, ∀ w ∈ k.words, '/' ∉ w := InputKind.words_slashless
      rcases hw with hw | rfl | hw
      · exact p a w hw
      · decide
      · exact p b w hw
  have nonempty : ∀ {u : Target} {d ws}, u.traceWords = some (d, ws) → ws ≠ [] := by
    intro u d ws hu
    rcases u with ((_ | m) | ⟨c, _⟩ | _ | c) | n | g | _ | ⟨a, b⟩ <;> simp only [Target.traceWords,
      Option.some.injEq, Prod.mk.injEq] at hu <;> obtain ⟨rfl, rfl⟩ := hu <;>
      simp [breakWords, pairWords]
    cases g <;> simp [GenTarget.words] <;> split <;> simp
  have spaceless : ∀ {u : Target} {d ws}, u.traceWords = some (d, ws) → ∀ w ∈ ws, ' ' ∉ w := by
    intro u d ws hu
    rcases u with g | n | g | _ | ⟨a, b⟩ <;> simp only [Target.traceWords, Option.some.injEq, Prod.mk.injEq]
      at hu <;> obtain ⟨rfl, rfl⟩ := hu
    · exact fun w hw => (breakWords_spaceless _ w hw).1
    · exact fun w hw => (breakWords_spaceless _ w hw).1
    · exact g.words_spaceless
    · exact fun w hw => (breakWords_spaceless _ w hw).1
    · exact pairWords_spaceless a b
  -- The directories: none, `violated/` or `pairs/`; two files agree only with one directory.
  have dirs : d = d' ∧ ws = ws' := by
    have hs := slashless hw
    have hs' := slashless hw'
    have hd : ∀ {u : Target} {d ws}, u.traceWords = some (d, ws) →
        d = [] ∨ d = "violated/".toList ∨ d = "pairs/".toList := by
      intro u d ws hu
      rcases u with g | n | g | _ | ⟨a, b⟩ <;> simp only [Target.traceWords, Option.some.injEq, Prod.mk.injEq]
        at hu <;> obtain ⟨rfl, rfl⟩ := hu <;> simp
    have key : ∀ {d1 d2 : List Char} {j1 j2 : List Char},
        (d1 = [] ∨ d1 = "violated/".toList ∨ d1 = "pairs/".toList) →
        (d2 = [] ∨ d2 = "violated/".toList ∨ d2 = "pairs/".toList) →
        '/' ∉ j1 → '/' ∉ j2 → d1 ++ j1 = d2 ++ j2 → d1 = d2 ∧ j1 = j2 := by
      intro d1 d2 j1 j2 hd1 hd2 hj1 hj2 he
      have v : '/' ∈ "violated/".toList := by decide
      have pp : '/' ∈ "pairs/".toList := by decide
      rcases hd1 with rfl | rfl | rfl <;> rcases hd2 with rfl | rfl | rfl <;> (try simp only [List.nil_append] at he)
      · exact ⟨rfl, he⟩
      · exact absurd (he ▸ List.mem_append_left _ v) hj1
      · exact absurd (he ▸ List.mem_append_left _ pp) hj1
      · exact absurd (he.symm ▸ List.mem_append_left _ v) hj2
      · exact ⟨rfl, List.append_cancel_left he⟩
      · simp at he
      · exact absurd (he.symm ▸ List.mem_append_left _ pp) hj2
      · simp at he
      · exact ⟨rfl, List.append_cancel_left he⟩
    obtain ⟨hdd, hj⟩ := key (hd hw') (hd hw) hs' hs h2
    exact ⟨hdd.symm, (joinWords_inj (spaceless hw') (spaceless hw) (nonempty hw') (nonempty hw) hj).symm⟩
  obtain ⟨rfl, rfl⟩ := dirs
  rcases t with g | n | g | _ | ⟨a, b⟩ <;> rcases t' with g' | n' | g' | _ | ⟨a', b'⟩ <;>
    simp only [Target.traceWords, Option.some.injEq, Prod.mk.injEq] at hw hw' <;>
    obtain ⟨rfl, rfl⟩ := hw <;> (try obtain ⟨hd, hws⟩ := hw') <;> (try cases hw')
  all_goals first
    | exact breakWords_inj rfl rfl hws.symm
    | exact absurd hd (by decide)
    | (rw [GenTarget.words_inj hws.symm])
    | (obtain ⟨rfl, rfl⟩ := pairWords_inj hws.symm; rfl)

#guard traceFile "payments" (.pair (.event "order" (some "OrderCancelled")) (.answer "payment gateway" "charge" (some "Ok"))) ==
  some "payments/pairs/event order OrderCancelled then answer payment+gateway.charge Ok.jsonl"
#guard traceFile "s" (.pair (.command "then" none) (.clock (some "then"))) ==
  some "s/pairs/command %74hen then clock firing %74hen.jsonl"
#guard traceFile "counter" (.fault (.invariant none (some "under 50"))) == some "counter/violated/invariant under+50.jsonl"
#guard traceFile "s" (.fault (.invariant none none)) == some "s/violated/invariant (computed).jsonl"
#guard traceFile "s" (.fault (.invariant none (some "(computed)"))) == some "s/violated/invariant %28computed%29.jsonl"
#guard traceFile "s" (.fault (.ensures "a b" (some "c"))) == some "s/violated/ensures a+b c.jsonl"
#guard traceFile "s" (.response "late") == some "s/violated/response late.jsonl"
#guard traceFile "s" (.commute ⟨.command, "and", none⟩ ⟨.command, "take", some ("m.f", some "3f9a")⟩) ==
  some "s/violated/commute own command %61nd and own command take in m%2Ef ~3f9a.jsonl"

-- Names that read like the words around them stay apart.
#guard traceFile "counter" (.behavior (.accepted "add")) == some "counter/add accepted.jsonl"
#guard traceFile "s" (.behavior (.invalid "q" none)) == some "s/q invalid %28a computed name%29.jsonl"
#guard traceFile "s" (.behavior (.invalid "q" (some "(a computed name)"))) == some "s/q invalid %28a+computed+name%29.jsonl"
#guard traceFile "s" (.behavior (.answered "open tasks")) == some "s/open+tasks answered.jsonl"
#guard traceFile "s" (.behavior (.answered "a+b")) == some "s/a%2Bb answered.jsonl"
#guard traceFile "s" (.behavior (.accepted "event")) == some "s/%65vent accepted.jsonl"
#guard traceFile "s" (.behavior (.request "a.b" "c")) == some "s/request a%2Eb.c.jsonl"
#guard traceFile "s" (.behavior (.event (some "é"))) == some "s/event %C3%A9.jsonl"

end Tazuna.Cli
