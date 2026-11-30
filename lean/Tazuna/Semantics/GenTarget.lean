import Tazuna.Semantics.PendingInv
import Tazuna.Semantics.Rejects
import Tazuna.Semantics.Start

/-! What explore and search aim at. verify judges an implementation by its out lines, so a test input is worth writing when
it makes the service show a class of out line: an answer's outcome to a command or query, an event by its variant, a
request to an external's command or query (`OutClass`). Machine states show in no out line, so they are no targets.
The targets are enumerated from the spec's declarations (`targets`), a command's rejections from what its `decide`'s
source may return (`rejectionsOf`); `classes_covered` says the enumeration misses no class a step can show. A rule's
name is the string literal its source writes (check refuses any other, `Illegal.computedRuleName`), so the names are
read off the checked IR's `accepts` sources (`ruleNamesOf`) and every target exists whether or not a step's encoding is
refused (`targets_cover`). An origin `callers` does not list is its own class (`invalidCaller`), no rule, so no rule
name can be it. -/

namespace Tazuna.Ir

open Step

section Variants
variable (T : List TypeDecl)

/-- Which constructor built a value of a custom type, counted from 0. -/
def altIndex : (vs : List (List Ty)) → (Ty.semAltsWith Dsl.base vs).1 → Nat
  | [], x => nomatch x
  | _ :: _, .inl _ => 0
  | _ :: vs, .inr y => altIndex vs y + 1

theorem altIndex_lt : (vs : List (List Ty)) → (x : (Ty.semAltsWith Dsl.base vs).1) → altIndex vs x < vs.length
  | [], x => nomatch x
  | _ :: _, .inl _ => by simp [altIndex]
  | _ :: vs, .inr y => by simpa [altIndex] using altIndex_lt vs y

/-- The name of constructor `k` of the type the table declares at `i`; none where the table has none. -/
def variantName (i k : Nat) : Option String := ((T[i]?).bind (·.variants[k]?)).map (·.name)

/-- The constructor a value of a custom type is built with, by name; none for other types. -/
def variantOf : (t : Ty) → t.den0 → Option String
  | .adt i _ vs, x => variantName T i (altIndex vs x)
  | .bool, b => variantName T PreludeTy.bool.index (cond b 0 1)
  | _, _ => none

/-- Every constructor name `variantOf` can give at the type. -/
def variantsOf : Ty → List (Option String)
  | .adt i _ vs => (List.range vs.length).map (variantName T i)
  | .bool => (List.range 2).map (variantName T PreludeTy.bool.index)
  | _ => [none]

theorem variantOf_mem : (t : Ty) → (x : t.den0) → variantOf T t x ∈ variantsOf T t
  | .adt _ _ vs, x => List.mem_map.2 ⟨altIndex vs x, List.mem_range.2 (altIndex_lt vs x), rfl⟩
  | .bool, b => List.mem_map.2 ⟨cond b 0 1, List.mem_range.2 (by cases b <;> decide), rfl⟩
  | .int, _ | .str, _ | .list _, _ | .tuple _, _ | .fn _ _, _ | .param _, _ | .bag _, _ | .table _ _, _
  | .point _, _ | .id, _ | .dsl _ _, _ | .span, _ => List.mem_singleton.2 rfl

/-- A value's constructor is the same as data and as evaluation holds it. -/
theorem view_up (i : Nat) (as : List Ty) : (vs : List (List Ty)) → (h : (Ty.adt i as vs).isData = true) →
    (j : (Ty.adt i as vs).den0) → (Alts.view (Ty.up (.adt i as vs) h j)).1.val = altIndex vs j
  | [], _, j => nomatch j
  | fs :: _, h, .inl x => by
    have hfs : (Ty.tuple fs).isData = true := by simp_all [Ty.isData, Ty.isDatass]
    rw [Ty.up_inl i as fs _ h hfs x]
    rfl
  | _ :: vs, h, .inr y => by
    have hvs : (Ty.adt i as vs).isData = true := by simp_all [Ty.isData, Ty.isDatass]
    rw [Ty.up_inr i as _ vs h hvs y]
    have := view_up i as vs hvs y
    simp only [Alts.view, altIndex]
    revert this
    generalize Alts.view (Ty.up (.adt i as vs) hvs y) = w
    obtain ⟨⟨k, hk⟩, z⟩ := w
    simp

end Variants

section Origins

/-- Every value of a custom type whose variants have no fields; none when one has a field. -/
def nullaryVals : (vs : List (List Ty)) → Option (List (Ty.semAltsWith Dsl.base vs).1)
  | [] => some []
  | [] :: vs => (nullaryVals vs).map fun xs => .inl () :: xs.map .inr
  | (_ :: _) :: _ => none

theorem mem_nullaryVals : (vs : List (List Ty)) → {xs : List (Ty.semAltsWith Dsl.base vs).1} →
    nullaryVals vs = some xs → ∀ x, x ∈ xs
  | [], _, _, x => nomatch x
  | [] :: vs, xs, h, x => by
    simp only [nullaryVals, Option.map_eq_some_iff] at h
    obtain ⟨ys, hys, rfl⟩ := h
    match x with
    | .inl () => exact List.mem_cons_self
    | .inr y => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_nullaryVals vs hys y))
  | (_ :: _) :: _, _, h, _ => by simp [nullaryVals] at h

/-- Whether `callers` lists `Outside` of every value of the caller type `c`. Only a custom type whose variants have
no fields is read as listed whole; for any other type a target stays, at worst unreachable. -/
def coversOutside : (c : Ty) → List (Ty.origin c).den0 → Bool
  | .adt _ _ vs, callers => match nullaryVals vs with
    | some xs => xs.all fun x => callers.any ((Ty.semWith Dsl.base (Ty.origin (.adt _ _ vs))).2 (Step.outside x))
    | none => false
  | _, _ => false

theorem coversOutside_sound : (c : Ty) → {callers : List (Ty.origin c).den0} → coversOutside c callers = true →
    ∀ x : c.den0, callers.any ((Ty.semWith Dsl.base (Ty.origin c)).2 (Step.outside x)) = true
  | .adt _ _ vs, callers, h, x => by
    simp only [coversOutside] at h
    cases hxs : nullaryVals vs with
    | none => rw [hxs] at h; cases h
    | some xs => rw [hxs] at h; exact List.all_eq_true.1 h x (mem_nullaryVals vs hxs x)
  | .int, _, h, _ | .str, _, h, _ | .list _, _, h, _ | .tuple _, _, h, _ | .fn _ _, _, h, _ | .param _, _, h, _
  | .bag _, _, h, _ | .table _ _, _, h, _ | .point _, _, h, _ | .id, _, h, _ | .dsl _ _, _, h, _ => by
    simp [coversOutside] at h

/-- Whether `callers` lists some outside caller. -/
def hasOutside {c : Ty} (callers : List (Ty.origin c).den0) : Bool :=
  callers.any fun
    | .inl _ => true
    | .inr _ => false

/-- An outside request a list admits lists some outside caller. -/
theorem hasOutside_of_any {c : Ty} {callers : List (Ty.origin c).den0} {x : c.den0}
    (h : callers.any ((Ty.semWith Dsl.base (Ty.origin c)).2 (Step.outside x)) = true) : hasOutside callers = true := by
  obtain ⟨o, ho, he⟩ := List.any_eq_true.1 h
  refine List.any_eq_true.2 ⟨o, ho, ?_⟩
  match o, he with
  | .inl _, _ => rfl
  | .inr _, he => cases he

end Origins

/-- One class of out line, as a log shows it. -/
inductive OutClass where
  /-- The answer `accepted` to the command. -/
  | accepted (command : String)
  /-- The answer `rejected` to the command, with the constructor of its rejection. -/
  | rejected (command : String) (variant : Option String)
  /-- The answer `invalid` to the command or query whose `callers` does not list the origin. -/
  | invalidCaller (request : String)
  /-- The answer `invalid` to the command or query, naming the broken rule. -/
  | invalid (request : String) (rule : String)
  /-- The answer `answered` to the query. -/
  | answered (query : String)
  /-- An event the service applied, by its constructor. -/
  | event (variant : Option String)
  /-- A request the service sent to the external's command or query. -/
  | request (external name : String)
deriving DecidableEq, Repr, Hashable

/-- What explore and search aim at: one class of out line. -/
inductive GenTarget where
  | accepted (command : String)
  | rejected (command : String) (variant : Option String)
  | invalidCaller (request : String)
  | invalid (request : String) (rule : String)
  | answered (query : String)
  | event (variant : Option String)
  | request (external name : String)
deriving DecidableEq, Repr

/-- The rule names a command's or query's answers can name, by its name. -/
abbrev RuleNames := String → List String

/-- Whether the target aims at the class. -/
def GenTarget.covers : GenTarget → OutClass → Bool
  | .accepted c, .accepted c' => c == c'
  | .rejected c k, .rejected c' k' => c == c' && k == k'
  | .invalidCaller q, .invalidCaller q' => q == q'
  | .invalid q r, .invalid q' r' => q == q' && r == r'
  | .answered q, .answered q' => q == q'
  | .event k, .event k' => k == k'
  | .request x n, .request x' n' => x == x' && n == n'
  | _, _ => false

section
variable (T : List TypeDecl) (v : ServiceV)

/-- The class of the answer to a command or query with the outcome; none for a fault, which a log never shows, nor
for other inputs, which get no answer line. -/
def answerClasses : Input v → Outcome → List OutClass
  | .command i .., .accepted => [.accepted (v.commands.get i).name]
  | .command i .., .rejected w => [.rejected (v.commands.get i).name (variantOf T w.1 w.2)]
  | .command i .., .invalid .callers => [.invalidCaller (v.commands.get i).name]
  | .command i .., .invalid (.rules rs) => rs.map (.invalid (v.commands.get i).name)
  | .query i .., .answered _ => [.answered (v.queries.get i).name]
  | .query i .., .invalid .callers => [.invalidCaller (v.queries.get i).name]
  | .query i .., .invalid (.rules rs) => rs.map (.invalid (v.queries.get i).name)
  | _, _ => []

/-- The classes of out line a step's result `r` on the input `x` shows: the answer, each event applied, each request
sent. -/
def classes (x : Input v) (r : Result v) : List OutClass :=
  answerClasses T v x r.outcome ++ r.events.map (fun ev => .event (variantOf T v.event ev)) ++
    r.out.map fun o => .request o.external o.name

/-- The invalid targets of a command or query listing `callers`, whose outside callers are of the type `c`: an origin
it does not list unless every outside caller is listed (`coversOutside`), then each rule name when an outside caller
is listed, since no outside request runs the rules otherwise. -/
def invalidTargets (rules : RuleNames) (request : String) (c : Ty) (callers : List (Ty.origin c).den0) :
    List GenTarget :=
  (if coversOutside c callers then [] else [.invalidCaller request]) ++
  (if hasOutside callers then (rules request).map (.invalid request) else [])

/-- The constructors of its rejection a command's answers can name: those its `decide`'s source names
(`Expr.rejects`), or every one where the source does not say (`rejected_mem`). -/
def rejectionsOf {r e c : Ty} (x : CommandV r e c) : List (Option String) :=
  match x.rejection, x.decide.body.thenRejects with
  | .adt i _ _, some ks => dedupBy (· == ·) (ks.map (variantName T i))
  | t, _ => variantsOf T t

/-- Every target of the service, in a fixed order: per command its accepted target and a rejected target per
constructor its answers can name (`rejectionsOf`) when an outside caller is listed, and its invalid targets; per query
its answered target likewise, and its invalid targets; an event per constructor; a request per external command or
query some sender can send (`shapes`), once however many senders can. Targets are answers to request lines, so a
request only the service sends has only the `invalidCaller` one: an outside request must be refused. -/
def targets (rules : RuleNames) : List GenTarget :=
  (v.commands.flatMap fun x =>
    (if hasOutside x.callers then .accepted x.name :: (rejectionsOf T x).map (.rejected x.name) else []) ++
      invalidTargets rules x.name v.caller x.callers) ++
  (v.queries.flatMap fun q =>
    (if hasOutside q.callers then [.answered q.name] else []) ++ invalidTargets rules q.name v.caller q.callers) ++
  (variantsOf T v.event).map .event ++
  dedupBy (· == ·) ((shapes v).map fun sh => .request sh.external sh.name)

end

/-- Every rule an admission can name is one of `rules`: what the reader of the literal names must give. -/
def RulesListed (v : ServiceV) (rules : RuleNames) : Prop :=
  (∀ i : Fin v.commands.length, ∀ input, ∀ n ∈ broken ((v.commands.get i).accepts.fn (input, ())),
    n ∈ rules (v.commands.get i).name) ∧
  (∀ i : Fin v.queries.length, ∀ input, ∀ n ∈ broken ((v.queries.get i).accepts.fn (input, ())),
    n ∈ rules (v.queries.get i).name)

section
variable {G : List Ty}

/-- A string literal's text. -/
def Expr.strLit? {Γ : List Ty} {t : Ty} : Expr G Γ t → Option String
  | .str s => some s.1
  | _ => none

/-- The first expression's text where it is a string literal. -/
def Exprs.headStr? {Γ : List Ty} {ts : List Ty} : Exprs G Γ ts → Option String
  | .cons e _ => e.strLit?
  | .nil => none

/-- A rule's name as written: the literal of a rule written as the tuple `#("name", cond)`. -/
def Expr.ruleName? {Γ : List Ty} {t : Ty} : Expr G Γ t → Option String
  | .tuple es => es.headStr?
  | _ => none

/-- The names of a list literal's rules: each one's literal, or none. -/
def Items.ruleNames {Γ : List Ty} {t : Ty} : Items G Γ t → List (Option String)
  | .nil => []
  | .cons e es => e.ruleName? :: es.ruleNames

/-- The names of the rules a list expression gives: its items' where it is a list literal, after any `let`s, else one
computed name. -/
def Expr.ruleNames {Γ : List Ty} {t : Ty} : Expr G Γ t → List (Option String)
  | .list items => items.ruleNames
  | .let_ _ body => body.ruleNames
  | _ => [none]

/-- The names of the rules a function gives, read off its body where it is a lambda, else one computed name. -/
def Expr.lamRuleNames {Γ : List Ty} {t : Ty} : Expr G Γ t → List (Option String)
  | .lam body => body.ruleNames
  | _ => [none]

variable (D : Defs G) (g : Ty.dens G)

theorem Expr.ruleName?_eval {Γ : List Ty} : {t : Ty} → (e : Expr G Γ t) → (h : t = .tuple [.str, .bool]) →
    (s : String) → e.ruleName? = some s → (ρ : Ty.dens Γ) →
      (show Str from (h ▸ e.eval D g ρ : (Ty.tuple [.str, .bool]).den).1).1 = s := by
  intro t e h s hs ρ
  cases e with
  | tuple es =>
    cases es with
    | nil => cases hs
    | cons e1 rest =>
      cases e1 with
      | str s' =>
        simp only [Expr.ruleName?, Exprs.headStr?, Expr.strLit?, Option.some.injEq] at hs
        subst hs
        injection h with h1
        injection h1 with _ h2
        subst h2
        rfl
      | _ => cases hs
  | _ => cases hs

theorem Items.ruleNames_mem {Γ : List Ty} (ρ : Ty.dens Γ) (items : Items G Γ (.tuple [.str, .bool])) :
    ∀ a ∈ Items.eval D g items ρ, some (show Str from a.1).1 ∈ items.ruleNames ∨ none ∈ items.ruleNames := by
  generalize hl : Items.eval D g items ρ = xs
  induction xs generalizing items with
  | nil => simp
  | cons x xs ih =>
    cases items with
    | nil => simp [Items.eval] at hl
    | cons e es =>
      simp only [Items.eval, List.cons.injEq] at hl
      obtain ⟨rfl, hl⟩ := hl
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · cases hr : e.ruleName? with
        | none => simp [Items.ruleNames, hr]
        | some s =>
          have := Expr.ruleName?_eval D g e rfl s hr ρ
          simp only [Items.ruleNames, hr, ← this]
          exact Or.inl List.mem_cons_self
      · rcases ih es hl a ha with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr (List.mem_cons_of_mem _ h)

theorem Expr.ruleNames_listed {Γ : List Ty} (ρ : Ty.dens Γ) : {t : Ty} → (e : Expr G Γ t) → (h : t = Ty.rules) →
    ∀ n ∈ broken (h ▸ e.eval D g ρ : Ty.rules.den), some n ∈ e.ruleNames ∨ none ∈ e.ruleNames := by
  intro t e h n hn
  cases e with
  | let_ x body =>
    have := Expr.ruleNames_listed (show Ty.dens (_ :: Γ) from (x.eval D g ρ, ρ)) body h n hn
    simpa [Expr.ruleNames] using this
  | list items =>
    injection h with h1
    subst h1
    obtain ⟨⟨m, b, ⟨⟩⟩, ha, hf⟩ := List.mem_filterMap.1 hn
    have hm : (show Str from m).1 = n := by
      simp only at hf
      split at hf
      · cases hf
      · cases hf; rfl
    subst hm
    exact Items.ruleNames_mem D g ρ items _ ha
  | _ => exact Or.inr (by simp [Expr.ruleNames])

theorem Expr.lamRuleNames_listed {Γ : List Ty} {i : Ty} (ρ : Ty.dens Γ) : {t : Ty} → (e : Expr G Γ t) →
    (h : t = .fn [i] Ty.rules) → ∀ ys, ∀ n ∈ broken ((h ▸ e.eval D g ρ : (Ty.fn [i] Ty.rules).den) ys : Ty.rules.den),
      some n ∈ e.lamRuleNames ∨ none ∈ e.lamRuleNames := by
  intro t e h ys n hn
  cases e with
  | lam body =>
    injection h with h1 h2
    subst h1; subst h2
    exact Expr.ruleNames_listed D g _ body rfl n hn
  | _ => exact Or.inr (by simp [Expr.lamRuleNames])

/-- `Expr.lamRuleNames_listed` for a function of any arity. -/
theorem Expr.lamRuleNames_listedN {Γ : List Ty} {ps : List Ty} (ρ : Ty.dens Γ) : {t : Ty} → (e : Expr G Γ t) →
    (h : t = .fn ps Ty.rules) → ∀ ys, ∀ n ∈ broken ((h ▸ e.eval D g ρ : (Ty.fn ps Ty.rules).den) ys : Ty.rules.den),
      some n ∈ e.lamRuleNames ∨ none ∈ e.lamRuleNames := by
  intro t e h ys n hn
  cases e with
  | lam body =>
    injection h with h1 h2
    subst h1; subst h2
    exact Expr.ruleNames_listed D g _ body rfl n hn
  | _ => exact Or.inr (by simp [Expr.lamRuleNames])

end

/-- The names of the rules a kept function gives, read off its source as `Step.broken` reads them: each rule's
literal, none for a rule whose name is no literal. -/
def Fun.written {t : Ty} (f : Fun t) : List (Option String) := f.body.lamRuleNames

/-- Whether every rule the kept function gives is named by a string literal (`Illegal.computedRuleName`). -/
def Fun.literal {t : Ty} (f : Fun t) : Bool := f.written.all Option.isSome

/-- The literal names of the rules a kept function gives. -/
def Fun.ruleNames {t : Ty} (f : Fun t) : List String := f.written.filterMap id

/-- Whether every rule of the service, its machines, commands and queries is named by a string literal: check's
computedRuleName rule. -/
def ServiceV.literalRules (v : ServiceV) : Bool :=
  v.invariants.literal && v.machines.all (·.invariants.literal) &&
    v.commands.all (fun c => c.accepts.literal && c.ensures.literal) && v.queries.all (·.accepts.literal)

/-- The service's rules whose name is no string literal (`Illegal.computedRuleName`), and the rules that share a
name with another rule of their owner (`Illegal.ruleName`): two such rules are one name that two conditions break, so
a line naming it cannot tell which. -/
def ServiceV.ruleNameRules (v : ServiceV) : List (Illegal × String) :=
  let check {t : Ty} (owner what : String) (f : Fun t) : List (Illegal × String) :=
    (if f.literal then [] else
      [(Illegal.computedRuleName, s!"{owner}: an {what}'s name is not a string literal; write the rule as #(\"name\", holds)")]) ++
    (duplicates f.ruleNames).map fun n => (Illegal.ruleName, s!"{owner}: more than one {what} is named {n}")
  check v.name "invariant" v.invariants ++
    v.machines.flatMap (fun m => check s!"{v.name}.{m.name}" "invariant" m.invariants) ++
    v.commands.flatMap (fun c => check s!"{v.name}.{c.name}" "accepts rule" c.accepts ++
      check s!"{v.name}.{c.name}" "ensures rule" c.ensures) ++
    v.queries.flatMap fun q => check s!"{v.name}.{q.name}" "accepts rule" q.accepts

/-- Pairs of distinct names that are one name once ASCII letters are lowered, each pair once. -/
def caseTwins (names : List String) : List (String × String) :=
  let ns := names.eraseDups
  ns.zipIdx.filterMap fun (n, k) => ((ns.take k).find? (·.toLower == n.toLower)).map (·, n)

/-- The names that differ only by ASCII case where a file path holds them (`Illegal.caseName`): services and externals,
each service's requests, machines, responses, scenarios and each owner's rules, each external's entries, and the
variants of each custom type; and a name that folds to `event`, `then` or `and` without being it. No proof reads the
rule: it keeps two trace or snapshot files apart on a file system that folds case, which `traceFile_inj`, proved for
exact strings, does not cover. -/
def SpecV.caseNameRules (T : List TypeDecl) (s : SpecV) : List (Illegal × String) :=
  let twins (owner what : String) (names : List String) : List (Illegal × String) :=
    (caseTwins names).map fun (a, b) => (Illegal.caseName,
      s!"{owner}: the {what} names {a} and {b} differ only by case, so a file system that folds case holds their files as one")
  -- A name spelled exactly as a word a file path parts its names by is escaped (`leadName`, `pairName`, `andName`);
  -- one that is that word only once case is folded is not, so it is refused.
  let names := s.services.map (·.name) ++ s.externals.map (·.name) ++
    s.externals.flatMap (fun x => x.declares.map (·.name)) ++ T.flatMap (fun d => d.variants.map (·.name)) ++
    s.services.flatMap fun v => v.commands.map (·.name) ++ v.queries.map (·.name) ++ v.machines.map (·.name)
  let words := (names.eraseDups.filter fun n => ["event", "then", "and"].any fun w => n != w && n.toLower == w).map
    fun n => (Illegal.caseName,
      s!"{n} is a word trace files part their names by once case is folded, so a file system that folds case could read it as that word")
  words ++ twins "the spec" "service and external" (s.services.map (·.name) ++ s.externals.map (·.name)) ++
    s.externals.flatMap (fun x => twins x.name "entry" (x.declares.map (·.name))) ++
    T.flatMap (fun d => twins d.name "variant" (d.variants.map (·.name))) ++
    s.services.flatMap fun v =>
      twins v.name "request" (v.commands.map (·.name) ++ v.queries.map (·.name)) ++
      twins v.name "machine" (v.machines.map (·.name)) ++
      twins v.name "response" (v.responses.map (·.name)) ++
      twins v.name "scenario" (v.scenarios.map (·.name)) ++
      twins v.name "invariant" v.invariants.ruleNames ++
      v.machines.flatMap (fun m => twins s!"{v.name}.{m.name}" "invariant" m.invariants.ruleNames) ++
      v.commands.flatMap (fun c => twins s!"{v.name}.{c.name}" "accepts rule" c.accepts.ruleNames ++
        twins s!"{v.name}.{c.name}" "ensures rule" c.ensures.ruleNames) ++
      v.queries.flatMap fun q => twins s!"{v.name}.{q.name}" "accepts rule" q.accepts.ruleNames

theorem Fun.fn_app {ps : List Ty} {r : Ty} (f : Fun (.fn ps r)) (hps : (Ty.tuple ps).isData = true)
    (hr : r.isData = true) (xs : (Ty.tuple ps).den0) : f.fn xs = Ty.down r hr (f.eval (Ty.up (.tuple ps) hps xs)) := by
  have := Ty.up_fn ps r f.ht hps hr f.fn xs
  rw [Fun.fn, Ty.up_down] at this
  rw [this, Ty.down_up]
  rfl

/-- A kept `decide` that returns the rejection `j` returns a constructor its source names (`Expr.rejects_sound`). -/
theorem Fun.rejects_mem {ctx a : Ty} {i : Nat} {as : List Ty} {vs : List (List Ty)}
    (f : Fun (.fn [ctx] (.result a (.adt i as vs)))) {ks : List Nat} (hk : f.body.thenRejects = some ks)
    (cx : ctx.den0) (j : (Ty.adt i as vs).den0) (hd : f.fn (cx, ()) = .inr (.inl (j, ()))) : altIndex vs j ∈ ks := by
  have ht := f.ht
  simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true, Bool.and_true] at ht
  have hps : (Ty.tuple [ctx]).isData = true := by simpa [Ty.isData, Ty.isDatas] using ht.1
  have hres : (Ty.result a (.adt i as vs)).isData = true := ht.2
  have hR : (Ty.adt i as vs).isData = true := by simp_all [Ty.result, Ty.isData, Ty.isDatass, Ty.isDatas]
  have happ := Fun.fn_app f hps hres (cx, ())
  rw [happ] at hd
  have hy := congrArg (Ty.up _ hres) hd
  rw [Ty.up_down] at hy
  have h1 : (Ty.adt 2 [a, .adt i as vs] [[.adt i as vs]]).isData = true := by
    simp_all [Ty.result, Ty.isData, Ty.isDatass, Ty.isDatas]
  have h2 : (Ty.tuple [Ty.adt i as vs]).isData = true := by simp_all [Ty.isData, Ty.isDatas]
  have hup : Ty.up (Ty.result a (.adt i as vs)) hres (.inr (.inl (j, ()))) =
      (.inr (.inl (Ty.up _ hR j, ())) : (Ty.result a (.adt i as vs)).den) := by
    have := Ty.up_inr 2 [a, .adt i as vs] [a] [[.adt i as vs]] hres h1 (.inl (j, ()))
    erw [Ty.up_inl 2 _ [.adt i as vs] [] h1 h2, Ty.up_tuple _ [] h2 hR rfl] at this
    exact this
  rw [hup] at hy
  have hn := Expr.thenRejects_sound f.defs f.defs.eval f.body hk rfl (Ty.up _ f.hΓ f.env)
    (Ty.up (.tuple [ctx]) hps (cx, ())) (Alts.view (Ty.up _ hR j)).1.val
  rw [← view_up i as vs hR j]
  apply hn
  change errIndex _ (f.eval _) = _
  rw [hy]
  rfl

/-- A command's rejection is one of the constructors `rejectionsOf` lists. -/
theorem rejected_mem (T : List TypeDecl) {r e c : Ty} (x : CommandV r e c) (cx : (Ty.ctx r x.input c).den0)
    (j : x.rejection.den0) (hd : x.decide.fn (cx, ()) = .inr (.inl (j, ()))) :
    variantOf T x.rejection j ∈ rejectionsOf T x := by
  obtain ⟨name, input, rejection, callers, accepts, decide, ensures⟩ := x
  unfold rejectionsOf
  cases rejection
  case adt i as vs =>
    cases hk : decide.body.thenRejects with
    | none => exact variantOf_mem T _ j
    | some ks =>
      exact (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 (List.mem_map.2 ⟨_, Fun.rejects_mem decide hk cx j hd, rfl⟩)
  all_goals exact variantOf_mem T _ j

/-- A name a function's source writes is one of its literal names, where every name it writes is a literal. -/
theorem Fun.mem_ruleNames {t : Ty} {f : Fun t} (hl : f.literal = true) {n : String}
    (h : some n ∈ f.written ∨ none ∈ f.written) : n ∈ f.ruleNames := by
  rcases h with h | h
  · exact List.mem_filterMap.2 ⟨_, h, rfl⟩
  · exact absurd (List.all_eq_true.1 hl none h) (by simp)

/-- Every rule an `accepts` function whose rules are named by literals breaks is named by one of them. -/
theorem Fun.ruleNames_listed {i : Ty} (f : Fun (.fn [i] Ty.rules)) (hl : f.literal = true) (x : i.den0) :
    ∀ n ∈ broken (f.fn (x, ())), n ∈ f.ruleNames := by
  have hps : (Ty.tuple [i]).isData = true := by
    have := f.ht; simp only [Ty.isData, Bool.and_eq_true] at this; simpa [Ty.isData] using this.1
  intro n hn
  have e := Fun.fn_app f hps rfl (x, ())
  erw [e] at hn
  exact Fun.mem_ruleNames hl (Expr.lamRuleNames_listed f.defs f.defs.eval _ f.body rfl _ n hn)

/-- The rule names of each command and query, read off the checked IR's `accepts` (`Fun.ruleNames`), so they exist
whether or not a step's encoding is refused. -/
def ruleNamesOf (v : ServiceV) : RuleNames := fun name =>
  dedupBy (· == ·) ((v.commands.filter (·.name == name)).flatMap (·.accepts.ruleNames) ++
    (v.queries.filter (·.name == name)).flatMap (·.accepts.ruleNames))

theorem rulesListed_ofIr (v : ServiceV) (hl : v.literalRules = true) : RulesListed v (ruleNamesOf v) := by
  simp only [ServiceV.literalRules, Bool.and_eq_true, List.all_eq_true] at hl
  obtain ⟨⟨⟨-, -⟩, hc⟩, hq⟩ := hl
  refine ⟨fun i input n hn => ?_, fun i input n hn => ?_⟩
  · exact (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 (List.mem_append_left _
      (List.mem_flatMap.2 ⟨_, List.mem_filter.2 ⟨List.get_mem _ i, by simp⟩,
        Fun.ruleNames_listed _ (hc _ (List.get_mem _ i)).1 input n hn⟩))
  · exact (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 (List.mem_append_right _
      (List.mem_flatMap.2 ⟨_, List.mem_filter.2 ⟨List.get_mem _ i, by simp⟩,
        Fun.ruleNames_listed _ (hq _ (List.get_mem _ i)) input n hn⟩))

namespace Step

variable {v : ServiceV} (T : List TypeDecl)

/-- What a step in progress sent: the requests it added to the pending table after `base`, in order, are its out
lines. -/
def Sent (base : List (Pending v.event)) (a : Acc v) : Prop :=
  ∃ ps, a.state.pending = base ++ ps ∧ a.out = ps.map Pending.line

theorem start_sent {base : List (Pending v.event)} : (effs : List (Sender × EffectV v.event)) → (a : Acc v) →
    Sent base a → ∀ b, start a effs = .ok b → Sent base b
  | [], a, h, b, hs => by
    simp only [start, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hs; exact hs ▸ h
  | (snd, eff) :: effs, a, h, b, hs => by
    simp only [start, List.foldlM_cons] at hs
    cases eff with
    | request r =>
      cases ho : r.ownerIn v.declared with
      | none => simp only [ho] at hs; cases hs
      | some x =>
        simp only [ho, bind, Except.bind] at hs
        refine start_sent effs _ ?_ b hs
        obtain ⟨ps, hp, hout⟩ := h
        exact ⟨ps ++ [⟨a.state.nextId, snd, x, r⟩], by simp [hp], by simp [hout, Pending.line]⟩
    | command => simp only [bind, Except.bind] at hs; refine start_sent effs _ ?_ b hs; exact h
    | query => simp only [bind, Except.bind] at hs; refine start_sent effs _ ?_ b hs; exact h

theorem applyEvents_sent {base : List (Pending v.event)} : (evs : List v.event.den0) → (a : Acc v) → Sent base a →
    ∀ b, applyEvents T a evs = .ok b → Sent base b
  | [], a, h, b, hs => by
    simp only [applyEvents, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hs; exact hs ▸ h
  | ev :: evs, a, h, b, hs => by
    unfold applyEvents at hs
    rw [List.foldlM_cons] at hs
    cases h1 : start { a with state := (react T a.state ev).1, events := a.events ++ [ev] } (react T a.state ev).2 with
    | error e => simp [h1, bind, Except.bind] at hs
    | ok a1 =>
      simp only [h1, bind, Except.bind] at hs
      refine applyEvents_sent evs a1 (start_sent _ _ ?_ a1 h1) b hs
      exact h

theorem execCommand_sent {base : List (Pending v.event)} (a : Acc v) (x : CommandV v.records v.event v.caller)
    (c : (Ty.origin v.caller).den0) (i : x.input.den0) (h : Sent base a) :
    (∀ b, execCommand T a x c i = .ok (.accepted b) → Sent base b) ∧
    (∀ b j, execCommand T a x c i = .ok (.rejected b j) → Sent base b) := by
  have ha : Sent base ({ a with state := { a.state with fresh := a.state.fresh + 1 } } : Acc v) := h
  unfold execCommand
  cases had : admit x.callers x.accepts c i with
  | some w => exact ⟨fun _ hb => by simp at hb, fun _ _ hb => by simp at hb⟩
  | none =>
    simp only
    generalize x.decide.fn (ctx a.state a.state.records c i, ()) = d
    match d with
    | .inl (evs, ()) =>
      simp only [bind, Except.bind]
      cases h3 : applyEvents T { a with state := { a.state with fresh := a.state.fresh + 1 } } evs with
      | error e => exact ⟨fun _ hb => by simp at hb, fun _ _ hb => by simp at hb⟩
      | ok a3 =>
        cases hen : broken (x.ensures.fn (ctx a.state a.state.records c i, a3.state.records, ())) with
        | cons n ns => exact ⟨fun _ hb => by simp [hen] at hb, fun _ _ hb => by simp [hen] at hb⟩
        | nil =>
          refine ⟨fun b hb => ?_, fun b j hb => by simp [hen] at hb⟩
          simp only [hen, Except.ok.injEq, Ran.accepted.injEq] at hb
          exact hb ▸ applyEvents_sent T _ _ ha _ h3
    | .inr (.inl (j, ())) => exact ⟨fun _ hb => (by cases hb), fun b j hb => (by cases hb; exact ha)⟩

theorem runCommand_sent {base : List (Pending v.event)} {a b : Acc v} {x : CommandV v.records v.event v.caller}
    {c : (Ty.origin v.caller).den0} {i : x.input.den0} {f : Fun (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))}
    (h : Sent base a) (hb : runCommand T a x c i f = .ok b) : Sent base b := by
  unfold runCommand at hb
  simp only [bind, Except.bind] at hb
  split at hb
  · cases hb
  · rename_i r hr
    cases r with
    | invalid => cases hb
    | accepted a1 => exact applyEvents_sent T _ _ ((execCommand_sent T a _ _ _ h).1 a1 hr) b hb
    | rejected a1 j => exact applyEvents_sent T _ _ ((execCommand_sent T a _ _ _ h).2 a1 j hr) b hb

theorem runOwn_sent {base : List (Pending v.event)} (a : Acc v) (e : OwnEffectV v.event) (h : Sent base a) :
    ∀ b, runOwn T a e = .ok b → Sent base b := by
  intro b hb
  cases e with
  | command name c i j value onAnswer =>
    dsimp only [runOwn] at hb
    revert hb
    generalize Ty.same c v.caller = oc
    generalize ownCommand (v := v) name i j = ox
    cases oc with
    | none => intro hb; change Except.error _ = _ at hb; cases hb
    | some hcp =>
      cases ox with
      | none => intro hb; change Except.error _ = _ at hb; cases hb
      | some x =>
        obtain ⟨hcp⟩ := hcp
        obtain ⟨x, hi, hj⟩ := x
        subst hcp hi hj
        intro hb
        change runCommand T a x _ _ _ = _ at hb
        exact runCommand_sent T h hb
  | query name c i o value onAnswer =>
    dsimp only [runOwn] at hb
    revert hb
    generalize Ty.same c v.caller = oc
    generalize ownQuery (v := v) name i o = ox
    cases oc with
    | none => intro hb; change Except.error _ = _ at hb; cases hb
    | some hcp =>
      cases ox with
      | none => intro hb; change Except.error _ = _ at hb; cases hb
      | some x =>
        obtain ⟨hcp⟩ := hcp
        obtain ⟨x, hi, ho⟩ := x
        subst hcp hi ho
        intro hb
        change runQuery T a x _ _ _ = _ at hb
        unfold runQuery at hb
        split at hb
        · cases hb
        · refine applyEvents_sent T _ _ ?_ b hb
          exact h

theorem settle_sent {base : List (Pending v.event)} : (fuel : Nat) → (a : Acc v) → Sent base a →
    ∀ b, settle T fuel a = .ok b → Sent base b
  | fuel, a, h, b, hb => by
    unfold settle at hb
    match hown : a.own, fuel, hb with
    | [], _, hb => cases hb; exact h
    | _ :: _, 0, hb => cases hb
    | e :: rest, f + 1, hb =>
      simp only [bind, Except.bind] at hb
      split at hb
      · cases hb
      · rename_i a1 h1
        refine settle_sent f a1 (runOwn_sent T _ e ?_ a1 h1) b hb
        exact h

theorem finish_sent (s0 : State v) (r : Except Fault (Acc v)) (o : Outcome) {base : List (Pending v.event)}
    (h0 : base.Sublist s0.pending) (hr : ∀ a, r = .ok a → Sent base a) :
    ∃ base' ps, base'.Sublist s0.pending ∧ (finish T s0 r o).state.pending = base' ++ ps ∧
      (finish T s0 r o).out = ps.map Pending.line := by
  unfold finish
  split
  · exact ⟨_, [], .refl _, by simp, rfl⟩
  · rename_i a h
    split
    · exact ⟨_, [], .refl _, by simp, rfl⟩
    · cases r with
      | error => simp [bind, Except.bind] at h
      | ok a0 =>
        simp only [bind, Except.bind] at h
        obtain ⟨ps, h1, h2⟩ := settle_sent T _ a0 (hr a0 rfl) a h
        exact ⟨base, ps, h0, h1, h2⟩

theorem fire_pending (s : State v) (t : Option (TimerRef v)) : ∀ s' effs, fire s t = some (s', effs) →
    s'.pending = s.pending := fun _ _ h => by rw [fire_state h]

/-- A step keeps some of the requests that waited, in order, and adds the ones it sends: its out lines. -/
theorem step_sent (s : State v) (x : Input v) :
    ∃ base ps, base.Sublist s.pending ∧ (step T v s x).state.pending = base ++ ps ∧
      (step T v s x).out = ps.map Pending.line := by
  have h0 : ∀ s' : State v, Sent s'.pending ({ state := s' } : Acc v) := fun s' => ⟨[], by simp, rfl⟩
  cases x with
  | command i caller input =>
    simp only [step]
    split
    · exact ⟨_, [], .refl _, by simp, rfl⟩
    · exact ⟨_, [], .refl _, by simp, rfl⟩
    · exact ⟨_, [], .refl _, by simp, rfl⟩
    · rename_i a ha
      exact finish_sent T { s with fresh := s.fresh + 1 } _ _ (base := s.pending) (.refl _) fun b hb => by
        obtain rfl := Except.ok.inj hb; exact (execCommand_sent T _ _ _ _ (h0 s)).1 a ha
  | query i caller input =>
    simp only [step]
    split <;> exact ⟨_, [], .refl _, by simp, rfl⟩
  | answer to w =>
    obtain ⟨t, value⟩ := w
    simp only [step]
    split
    · exact ⟨_, [], .refl _, by simp, rfl⟩
    · split
      · exact ⟨_, [], .refl _, by simp, rfl⟩
      · split
        · exact ⟨_, [], .refl _, by simp, rfl⟩
        · exact finish_sent T s _ .accepted List.filter_sublist fun b hb => applyEvents_sent T _ _ (h0 _) b hb
  | event i value =>
    exact finish_sent T s _ .accepted (.refl _) fun b hb => applyEvents_sent T _ _ (h0 _) b hb
  | clock time t =>
    simp only [step]
    split
    · exact ⟨_, [], .refl _, by simp, rfl⟩
    · split
      · exact ⟨_, [], .refl _, by simp, rfl⟩
      · rename_i s' effs hf
        exact finish_sent T s _ .accepted (base := s.pending) (.refl _) fun b hb =>
          start_sent _ _ (by have := h0 s'; rwa [fire_pending _ _ s' effs hf] at this) b hb

/-- Every out line of a step is the line of a request that waits after it. -/
theorem step_outsWait (s : State v) (x : Input v) :
    ∀ l ∈ (step T v s x).out, ∃ p ∈ (step T v s x).state.pending, l = p.line := by
  obtain ⟨_base, ps, _, hp, ho⟩ := step_sent T s x
  intro l hl
  rw [ho] at hl
  obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 hl
  exact ⟨p, hp ▸ List.mem_append_right _ hpm, rfl⟩

end Step

theorem pendingOf_shape {e : Ty} : (shs : List (PendingShape e)) → (id : Nat) →
    (x : Ty.alts (shs.map PendingShape.fields)) →
    ∃ sh ∈ shs, sh.external = (pendingOf shs id x).external ∧ sh.name = (pendingOf shs id x).request.name
  | sh :: _, _, .inl _ => ⟨sh, List.mem_cons_self, rfl, rfl⟩
  | _ :: shs, id, .inr y => by
    obtain ⟨sh, hm, h⟩ := pendingOf_shape shs id y
    exact ⟨sh, List.mem_cons_of_mem _ hm, h⟩

section
variable {T : List TypeDecl} {v : ServiceV}

theorem finish_outcome (s0 : State v) (r : Except Fault (Acc v)) (o : Outcome) :
    (finish T s0 r o).outcome = o ∨ ∃ f, (finish T s0 r o).outcome = .fault f := by
  unfold finish
  split
  · exact .inr ⟨_, rfl⟩
  · split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl

/-- A command's answer: Invalid with admission's rules, or rejected with a value of its rejection type, or accepted,
or a fault. -/
theorem execCommand_invalid {a : Acc v} {x : CommandV v.records v.event v.caller} {c : (Ty.origin v.caller).den0}
    {i : x.input.den0} {w : Inadmissible} (h : execCommand T a x c i = .ok (.invalid w)) :
    admit x.callers x.accepts c i = some w := by
  unfold execCommand at h
  cases had : admit x.callers x.accepts c i with
  | some w' => simp only [had, Except.ok.injEq, Ran.invalid.injEq] at h; rw [h]
  | none =>
    simp only [had] at h
    generalize x.decide.fn (ctx a.state a.state.records c i, ()) = d at h
    match d with
    | .inl (evs, ()) =>
      simp only [bind, Except.bind] at h
      cases h3 : applyEvents T { a with state := { a.state with fresh := a.state.fresh + 1 } } evs with
      | error e => simp [h3] at h
      | ok a3 => simp only [h3] at h; split at h <;> cases h
    | .inr (.inl (j, ())) => cases h

/-- A command rejects with what its `decide` returned. -/
theorem execCommand_rejected {a b : Acc v} {x : CommandV v.records v.event v.caller} {c : (Ty.origin v.caller).den0}
    {i : x.input.den0} {j : x.rejection.den0} (h : execCommand T a x c i = .ok (.rejected b j)) :
    ∃ cx, x.decide.fn (cx, ()) = .inr (.inl (j, ())) := by
  unfold execCommand at h
  cases had : admit x.callers x.accepts c i with
  | some w => simp [had] at h
  | none =>
    simp only [had] at h
    refine ⟨ctx a.state a.state.records c i, ?_⟩
    generalize x.decide.fn (ctx a.state a.state.records c i, ()) = d at h ⊢
    match d with
    | .inl (evs, ()) =>
      simp only [bind, Except.bind] at h
      cases h3 : applyEvents T { a with state := { a.state with fresh := a.state.fresh + 1 } } evs with
      | error e => simp [h3] at h
      | ok a3 => simp only [h3] at h; split at h <;> cases h
    | .inr (.inl (j', ())) => cases h; rfl

theorem step_command_outcome (s : State v) (i : Fin v.commands.length) (caller : v.caller.den0)
    (input : (v.commands.get i).input.den0) :
    (∀ w, (step T v s (.command i caller input)).outcome = .invalid w →
      admit (v.commands.get i).callers (v.commands.get i).accepts (outside caller) input = some w) ∧
    (∀ w, (step T v s (.command i caller input)).outcome = .rejected w →
      ∃ cx j, w = ⟨(v.commands.get i).rejection, j⟩ ∧
        (v.commands.get i).decide.fn (cx, ()) = .inr (.inl (j, ()))) := by
  simp only [step]
  split
  · rename_i rs h
    refine ⟨fun _ h' => ?_, fun _ h' => nomatch h'⟩
    cases h'
    exact execCommand_invalid h
  · rename_i b j h
    refine ⟨fun _ h => (nomatch h), fun _ h' => ?_⟩
    cases h'
    obtain ⟨cx, hd⟩ := execCommand_rejected h
    exact ⟨cx, j, rfl, hd⟩
  · exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  · rename_i a _
    rcases finish_outcome (T := T) { s with fresh := s.fresh + 1 } (.ok a) .accepted with h | ⟨f, h⟩
    · refine ⟨fun _ h' => ?_, fun _ h' => ?_⟩ <;> (rw [h] at h'; cases h')
    · refine ⟨fun _ h' => ?_, fun _ h' => ?_⟩ <;> (rw [h] at h'; cases h')

/-- A query's answer: Invalid with admission's rules, or answered. -/
theorem step_query_outcome (s : State v) (i : Fin v.queries.length) (caller : v.caller.den0)
    (input : (v.queries.get i).input.den0) (w : Inadmissible)
    (h : (step T v s (.query i caller input)).outcome = .invalid w) :
    admit (v.queries.get i).callers (v.queries.get i).accepts (outside caller) input = some w := by
  simp only [step] at h
  split at h
  · rename_i w' he
    cases h
    unfold execQuery at he
    split at he
    · cases he; rename_i had; exact had
    · cases he
  · cases h


/-- Admission refuses an origin only where `callers` does not list it. -/
theorem admit_callers {i : Ty} {callers : List (Ty.origin v.caller).den0} {accepts : Fun (Ty.fn [i] Ty.rules)}
    {caller : (Ty.origin v.caller).den0} {input : i.den0} (h : admit callers accepts caller input = some .callers) :
    callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 caller) = false := by
  unfold admit at h
  split at h
  · split at h <;> cases h
  · rename_i ha; simpa using ha

/-- Admission names broken rules only where `callers` lists the origin, and only the input's broken `accepts`
rules. -/
theorem admit_rules {i : Ty} {callers : List (Ty.origin v.caller).den0} {accepts : Fun (Ty.fn [i] Ty.rules)}
    {caller : (Ty.origin v.caller).den0} {input : i.den0} {rs : List String}
    (h : admit callers accepts caller input = some (.rules rs)) :
    callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 caller) = true ∧ rs = broken (accepts.fn (input, ())) := by
  unfold admit at h
  split at h
  · rename_i ha
    split at h
    · cases h
    · rename_i hb; cases h; exact ⟨ha, hb.symm⟩
  · cases h

/-- A command step whose answer is not Invalid admitted its outside caller. -/
theorem step_command_admitted (s : State v) (i : Fin v.commands.length) (caller : v.caller.den0)
    (input : (v.commands.get i).input.den0) (h : ∀ w, (step T v s (.command i caller input)).outcome ≠ .invalid w) :
    (v.commands.get i).callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 (outside caller)) = true := by
  cases hany : (v.commands.get i).callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 (outside caller))
  · have had : admit (v.commands.get i).callers (v.commands.get i).accepts (outside caller) input = some .callers := by
      unfold admit; rw [hany]; rfl
    have hex : execCommand T { state := s } (v.commands.get i) (outside caller) input = .ok (.invalid .callers) := by
      unfold execCommand; rw [had]
    exact absurd (by simp only [step, hex]) (h .callers)
  · rfl

/-- A query step whose answer is not Invalid admitted its outside caller. -/
theorem step_query_admitted (s : State v) (i : Fin v.queries.length) (caller : v.caller.den0)
    (input : (v.queries.get i).input.den0) (h : ∀ w, (step T v s (.query i caller input)).outcome ≠ .invalid w) :
    (v.queries.get i).callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 (outside caller)) = true := by
  cases hany : (v.queries.get i).callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 (outside caller))
  · have had : admit (v.queries.get i).callers (v.queries.get i).accepts (outside caller) input = some .callers := by
      unfold admit; rw [hany]; rfl
    have hex : execQuery s (v.queries.get i) (outside caller) input = .error .callers := by
      unfold execQuery; rw [had]
    exact absurd (by simp only [step, hex]) (h .callers)
  · rfl

end

/-- An origin `callers` does not list is aimed at: no `coversOutside` then. -/
theorem invalidCaller_covered {rules : RuleNames} {name : String} {c : Ty} {callers : List (Ty.origin c).den0}
    {x : c.den0} (hany : callers.any ((Ty.semWith Dsl.base (Ty.origin c)).2 (Step.outside x)) = false) :
    ∃ g ∈ invalidTargets rules name c callers, g.covers (.invalidCaller name) = true := by
  have hc : coversOutside c callers = false := by
    cases hcv : coversOutside c callers
    · rfl
    · rw [coversOutside_sound c hcv x] at hany; cases hany
  exact ⟨.invalidCaller name, by simp [invalidTargets, hc], by simp [GenTarget.covers]⟩

/-- A broken rule of an admitted outside request is aimed at by its name's target. -/
theorem invalidRule_covered {rules : RuleNames} {name n : String} {c : Ty} {callers : List (Ty.origin c).den0}
    {x : c.den0} (hany : callers.any ((Ty.semWith Dsl.base (Ty.origin c)).2 (Step.outside x)) = true)
    (hn : n ∈ rules name) :
    ∃ g ∈ invalidTargets rules name c callers, g.covers (.invalid name n) = true := by
  have ho := hasOutside_of_any hany
  refine ⟨.invalid name n, ?_, by simp [GenTarget.covers]⟩
  simp only [invalidTargets, ho, ↓reduceIte]
  exact List.mem_append_right _ (List.mem_map.2 ⟨n, hn, rfl⟩)

/-- The targets miss no class: every class of out line a step from a state the step invariant holds of shows is aimed
at by some target, given rule names that list every rule an admission can name. -/
theorem classes_covered (T : List TypeDecl) {P : List AnySite} {E : List AnyEffectSite} {v : ServiceV}
    (hv : v.Reach P E) {rules : RuleNames} (hr : RulesListed v rules) {s : State v} (hs : Step.Inv P s)
    (x : Input v) : ∀ c ∈ classes T v x (step T v s x), ∃ g ∈ targets T v rules, g.covers c = true := by
  intro c hc
  simp only [classes, List.mem_append, List.mem_map] at hc
  rcases hc with (hc | ⟨ev, -, rfl⟩) | ⟨o, ho, rfl⟩
  · cases x with
    | command i caller input =>
      obtain ⟨hinv, hrej⟩ := step_command_outcome (T := T) s i caller input
      have inCmd : ∀ g, g ∈ (if hasOutside (v.commands.get i).callers then
          GenTarget.accepted (v.commands.get i).name ::
            (rejectionsOf T (v.commands.get i)).map (.rejected (v.commands.get i).name) else []) ++
          invalidTargets rules (v.commands.get i).name v.caller (v.commands.get i).callers → g ∈ targets T v rules :=
        fun g hg => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.2 ⟨_, List.get_mem _ _, hg⟩)))
      have hout : (∀ w, (step T v s (.command i caller input)).outcome ≠ .invalid w) →
          hasOutside (v.commands.get i).callers = true :=
        fun h => hasOutside_of_any (step_command_admitted (T := T) s i caller input h)
      cases ho : (step T v s (.command i caller input)).outcome with
      | accepted =>
        rw [ho] at hc
        simp only [answerClasses, List.mem_singleton] at hc
        subst hc
        have hO := hout fun rs h => by rw [ho] at h; cases h
        refine ⟨.accepted (v.commands.get i).name, inCmd _ (List.mem_append_left _ ?_), by simp [GenTarget.covers]⟩
        simp only [hO, ↓reduceIte]; exact List.mem_cons_self
      | rejected w =>
        rw [ho] at hc
        simp only [answerClasses, List.mem_singleton] at hc
        subst hc
        have hO := hout fun rs h => by rw [ho] at h; cases h
        obtain ⟨cx, j, rfl, hd⟩ := hrej w ho
        refine ⟨.rejected (v.commands.get i).name (variantOf T _ j), inCmd _ (List.mem_append_left _ ?_),
          by simp [GenTarget.covers]⟩
        simp only [hO, ↓reduceIte]
        exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, rejected_mem T _ cx j hd, rfl⟩)
      | invalid w =>
        rw [ho] at hc
        have had := hinv w ho
        cases w with
        | callers =>
          simp only [answerClasses, List.mem_singleton] at hc
          subst hc
          obtain ⟨g, hg, hcov⟩ := invalidCaller_covered (rules := rules) (admit_callers had)
          exact ⟨g, inCmd _ (List.mem_append_right _ hg), hcov⟩
        | rules rs =>
          simp only [answerClasses] at hc
          obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hc
          obtain ⟨hany, rfl⟩ := admit_rules had
          obtain ⟨g, hg, hcov⟩ := invalidRule_covered hany (hr.1 i input n hn)
          exact ⟨g, inCmd _ (List.mem_append_right _ hg), hcov⟩
      | answered _ | refused _ | fault _ => rw [ho] at hc; simp [answerClasses] at hc
    | query i caller input =>
      have inQ : ∀ g, g ∈ (if hasOutside (v.queries.get i).callers then [GenTarget.answered (v.queries.get i).name]
          else []) ++ invalidTargets rules (v.queries.get i).name v.caller (v.queries.get i).callers →
          g ∈ targets T v rules := fun g hg =>
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.2 ⟨_, List.get_mem _ _, hg⟩)))
      cases ho : (step T v s (.query i caller input)).outcome with
      | answered _ =>
        rw [ho] at hc
        simp only [answerClasses, List.mem_singleton] at hc
        subst hc
        have hO := hasOutside_of_any (step_query_admitted (T := T) s i caller input fun w h => by rw [ho] at h; cases h)
        refine ⟨.answered (v.queries.get i).name, inQ _ (List.mem_append_left _ ?_), by simp [GenTarget.covers]⟩
        simp only [hO, ↓reduceIte]; exact List.mem_cons_self
      | invalid w =>
        rw [ho] at hc
        have had := step_query_outcome (T := T) s i caller input w ho
        cases w with
        | callers =>
          simp only [answerClasses, List.mem_singleton] at hc
          subst hc
          obtain ⟨g, hg, hcov⟩ := invalidCaller_covered (rules := rules) (admit_callers had)
          exact ⟨g, inQ _ (List.mem_append_right _ hg), hcov⟩
        | rules rs =>
          simp only [answerClasses] at hc
          obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hc
          obtain ⟨hany, rfl⟩ := admit_rules had
          obtain ⟨g, hg, hcov⟩ := invalidRule_covered hany (hr.2 i input n hn)
          exact ⟨g, inQ _ (List.mem_append_right _ hg), hcov⟩
      | accepted | rejected _ | refused _ | fault _ => rw [ho] at hc; simp [answerClasses] at hc
    | answer _ _ | event _ _ | clock _ _ => simp [answerClasses] at hc
  · exact ⟨.event (variantOf T v.event ev), List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨_, variantOf_mem T _ ev, rfl⟩)), by simp [GenTarget.covers]⟩
  · obtain ⟨p, hp, rfl⟩ := Step.step_outsWait T s x o ho
    obtain ⟨y, hy⟩ := (step_inv T hv s hs x).shaped p hp
    obtain ⟨sh, hsh, hx, hn⟩ := pendingOf_shape (shapes v) p.id y
    rw [hy] at hx hn
    exact ⟨.request sh.external sh.name, List.mem_append_right _
      ((mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 (List.mem_map.2 ⟨sh, hsh, rfl⟩)),
      by simp [GenTarget.covers, Step.Pending.line, hx, hn]⟩

/-- The behavior targets miss no class: every class of out line a step from a state the step invariant holds of shows is
aimed at by one of the targets explore and search make from the checked IR (`ruleNamesOf`, `rejectionsOf`). -/
theorem targets_cover (T : List TypeDecl) {P : List AnySite} {E : List AnyEffectSite} {v : ServiceV}
    (hv : v.Reach P E) (hl : v.literalRules = true) {s : State v} (hs : Step.Inv P s) (x : Input v) :
    ∀ c ∈ classes T v x (step T v s x), ∃ g ∈ targets T v (ruleNamesOf v), g.covers c = true :=
  classes_covered T hv (rulesListed_ofIr v hl) hs x

end Tazuna.Ir
