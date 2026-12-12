import Tazuna.Semantics.PendingInv
import Tazuna.Semantics.Start

namespace Tazuna.Ir

open Step

section Variants

def altIndex : (vs : List (Alt Ty)) → (Ty.semAltsWith Dsl.base vs).1 → Nat
  | [], x => nomatch x
  | _ :: _, .inl _ => 0
  | _ :: vs, .inr y => altIndex vs y + 1

theorem altIndex_lt : (vs : List (Alt Ty)) → (x : (Ty.semAltsWith Dsl.base vs).1) → altIndex vs x < vs.length
  | [], x => nomatch x
  | _ :: _, .inl _ => by simp [altIndex]
  | _ :: vs, .inr y => by simpa [altIndex] using altIndex_lt vs y

def variantName (vs : List (Alt Ty)) (k : Nat) : Option String := (vs[k]?).map (·.name)

/-- The constructor a value of a custom type is built with, by name; none for other types. -/
def variantOf : (t : Ty) → t.den0 → Option String
  | .adt _ _ vs, x => variantName vs (altIndex vs x)
  | .bool, b => variantName Ty.boolAlts (cond b 0 1)
  | _, _ => none

def variantsOf : Ty → List (Option String)
  | .adt _ _ vs => (List.range vs.length).map (variantName vs)
  | .bool => (List.range 2).map (variantName Ty.boolAlts)
  | _ => [none]

theorem variantOf_mem : (t : Ty) → (x : t.den0) → variantOf t x ∈ variantsOf t
  | .adt _ _ vs, x => List.mem_map.2 ⟨altIndex vs x, List.mem_range.2 (altIndex_lt vs x), rfl⟩
  | .bool, b => List.mem_map.2 ⟨cond b 0 1, List.mem_range.2 (by cases b <;> decide), rfl⟩
  | .int, _ | .str, _ | .list _, _ | .tuple _, _ | .fn _ _, _ | .param _, _ | .bag _, _ | .table _ _, _
  | .point _, _ | .id, _ | .dsl _ _, _ | .span, _ => List.mem_singleton.2 rfl

theorem view_up (i : Nat) (as : List Ty) : (vs : List (Alt Ty)) → (h : (Ty.adt i as vs).isStructureFree = true) →
    (j : (Ty.adt i as vs).den0) → (Alts.view (Ty.up (.adt i as vs) h j)).1.val = altIndex vs j
  | [], _, j => nomatch j
  | ⟨_, fs⟩ :: _, h, .inl x => by
    have hfs : (Ty.tuple (fs.map Field.ty)).isStructureFree = true := by simp_all [← Ty.isStructureFreeFields_iff, Ty.isStructureFree, Ty.isStructureFreess]
    rw [Ty.up_inl i as fs _ h hfs x]
    rfl
  | _ :: vs, h, .inr y => by
    have hvs : (Ty.adt i as vs).isStructureFree = true := by simp_all [Ty.isStructureFree, Ty.isStructureFreess]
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
def nullaryVals : (vs : List (Alt Ty)) → Option (List (Ty.semAltsWith Dsl.base vs).1)
  | [] => some []
  | ⟨_, []⟩ :: vs => (nullaryVals vs).map fun xs => .inl () :: xs.map .inr
  | ⟨_, _ :: _⟩ :: _ => none

theorem mem_nullaryVals : (vs : List (Alt Ty)) → {xs : List (Ty.semAltsWith Dsl.base vs).1} →
    nullaryVals vs = some xs → ∀ x, x ∈ xs
  | [], _, _, x => nomatch x
  | ⟨_, []⟩ :: vs, xs, h, x => by
    simp only [nullaryVals, Option.map_eq_some_iff] at h
    obtain ⟨ys, hys, rfl⟩ := h
    match x with
    | .inl () => exact List.mem_cons_self
    | .inr y => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_nullaryVals vs hys y))
  | ⟨_, _ :: _⟩ :: _, _, h, _ => by simp [nullaryVals] at h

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

def hasOutside {c : Ty} (callers : List (Ty.origin c).den0) : Bool :=
  callers.any fun
    | .inl _ => true
    | .inr _ => false

theorem hasOutside_of_any {c : Ty} {callers : List (Ty.origin c).den0} {x : c.den0}
    (h : callers.any ((Ty.semWith Dsl.base (Ty.origin c)).2 (Step.outside x)) = true) : hasOutside callers = true := by
  obtain ⟨o, ho, he⟩ := List.any_eq_true.1 h
  refine List.any_eq_true.2 ⟨o, ho, ?_⟩
  match o, he with
  | .inl _, _ => rfl
  | .inr _, he => cases he

end Origins

/-- Which of a service's two kinds of request a response answers. -/
inductive RequestKind where
  | command
  | query
deriving DecidableEq, Repr, Hashable

inductive BehaviorTarget where
  | accepted (command : String)
  | rejected (command : String) (variant : Option String)
  | invalidCallers (of : RequestKind) (request : String)
  | invalidRules (of : RequestKind) (request : String) (rule : String)
  | resolved (query : String)
  | event (variant : Option String)
  | request (external name : String)
deriving DecidableEq, Repr, Hashable

/-- The rule names a command's or query's responses can name, by its name. -/
abbrev RuleNames := String → List String

section
variable (v : ServiceV)

/-- The class of the response to a command or query with the outcome; none for a fault, which a log never shows, nor
for other inputs, which get no response line. -/
def responseClasses : Input v → Outcome → List BehaviorTarget
  | .command i .., .accepted => [.accepted (v.commands.get i).name]
  | .command i .., .halted (.rejected w) => [.rejected (v.commands.get i).name (variantOf w.1 w.2)]
  | .command i .., .halted (.invalid .callers) => [.invalidCallers .command (v.commands.get i).name]
  | .command i .., .halted (.invalid (.rules rs)) => rs.map (.invalidRules .command (v.commands.get i).name)
  | .query i .., .halted (.resolved _) => [.resolved (v.queries.get i).name]
  | .query i .., .halted (.invalid .callers) => [.invalidCallers .query (v.queries.get i).name]
  | .query i .., .halted (.invalid (.rules rs)) => rs.map (.invalidRules .query (v.queries.get i).name)
  | _, _ => []

def classes (x : Input v) (r : Result v) : List BehaviorTarget :=
  responseClasses v x r.outcome ++ r.events.map (fun ev => .event (variantOf v.event ev)) ++
    r.out.map fun o => .request o.external o.name

/-- The invalid targets of a command or query listing `callers`, whose outside callers are of the type `c`, where some
outside caller is listed: an origin it does not list unless every outside caller is listed (`coversOutside`), then
each rule name. -/
def invalidTargets (rules : RuleNames) (of : RequestKind) (request : String) (c : Ty) (callers : List (Ty.origin c).den0) :
    List BehaviorTarget :=
  if hasOutside callers then
    (if coversOutside c callers then [] else [.invalidCallers of request]) ++ (rules request).map (.invalidRules of request)
  else []

/-- Every target of the service, in a fixed order: per command its accepted target and a rejected target per
constructor of its rejection type when an outside caller is listed, and its invalid targets; per query
its resolved target likewise, and its invalid targets; an event per constructor; a request per external command or
query some requester can send (`shapes`), once however many requesters can. Targets are responses to request lines, so a
request only the service sends has none. -/
def targets (rules : RuleNames) : List BehaviorTarget :=
  (v.commands.flatMap fun x =>
    (if hasOutside x.callers then .accepted x.name :: (variantsOf x.rejection).map (.rejected x.name) else []) ++
      invalidTargets rules .command x.name v.caller x.callers) ++
  (v.queries.flatMap fun q =>
    (if hasOutside q.callers then [.resolved q.name] else []) ++ invalidTargets rules .query q.name v.caller q.callers) ++
  (variantsOf v.event).map .event ++
  dedupBy (· == ·) ((shapes v).map fun sh => .request sh.external sh.name)

end

def RulesListed (v : ServiceV) (rules : RuleNames) : Prop :=
  (∀ i : Fin v.commands.length, ∀ payload, ∀ n ∈ broken (rulesAt (v.commands.get i).validates payload),
    n ∈ rules (v.commands.get i).name) ∧
  (∀ i : Fin v.queries.length, ∀ payload, ∀ n ∈ broken (rulesAt (v.queries.get i).validates payload),
    n ∈ rules (v.queries.get i).name)

theorem Fun.fn_app {ps : List Ty} {r : Ty} (f : Fun (.fn ps r)) (hps : (Ty.tuple ps).isStructureFree = true)
    (hr : r.isStructureFree = true) (xs : (Ty.tuple ps).den0) : f.fn xs = Ty.down r hr (f.eval (Ty.up (.tuple ps) hps xs)) := by
  have := Ty.up_fn ps r f.ht hps hr f.fn xs
  rw [Fun.fn, Ty.up_down] at this
  rw [this, Ty.down_up]
  rfl

/-- The rule names of each command and query, as the structure gives them. -/
def ruleNamesOf (v : ServiceV) : RuleNames := fun name =>
  dedupBy (· == ·) ((v.commands.filter (·.name == name)).flatMap (RuleV.names ·.validates) ++
    (v.queries.filter (·.name == name)).flatMap (RuleV.names ·.validates))

theorem rulesListed_ofIr (v : ServiceV) : RulesListed v (ruleNamesOf v) := by
  refine ⟨fun i payload n hn => ?_, fun i payload n hn => ?_⟩
  · exact (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 (List.mem_append_left _
      (List.mem_flatMap.2 ⟨_, List.mem_filter.2 ⟨List.get_mem _ i, by simp⟩, broken_rulesAt _ payload n hn⟩))
  · exact (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 (List.mem_append_right _
      (List.mem_flatMap.2 ⟨_, List.mem_filter.2 ⟨List.get_mem _ i, by simp⟩, broken_rulesAt _ payload n hn⟩))

namespace Step

variable {v : ServiceV}

def Sent (base : List (Pending v.event)) (outs : List OutLine) (a : Acc v) : Prop :=
  ∃ ps, a.state.pending = base ++ ps ∧ a.out = outs ++ ps.map Pending.line

theorem start_sent {base : List (Pending v.event)} {outs : List OutLine} :
    (reqs : List (Requester × RequestV v.event)) → (hok : ∀ x ∈ reqs, ReqOk v x.2) → (a : Acc v) → Sent base outs a →
    Sent base outs (start a reqs hok)
  | [], _, _, h => h
  | (snd, .external r) :: reqs, hok, a, h => start_sent reqs _ _ (by
      obtain ⟨ps, hp, hout⟩ := h
      exact ⟨ps ++ [⟨a.state.nextId, snd, (r.ownerIn v.declared).get (hok _ List.mem_cons_self), r⟩],
        by simp [Acc.request, hp], by simp [Acc.request, hout, Pending.line]⟩)
  | (_, .own _) :: reqs, _, _, h => start_sent reqs _ _ h

theorem applyEvents_sent [Runnable v] {base : List (Pending v.event)} {outs : List OutLine} : (evs : List v.event.den0) →
    (a : Acc v) → Sent base outs a → Sent base outs (applyEvents a evs)
  | [], _, h => h
  | _ :: evs, _, h => by rw [applyEvents_cons]; exact applyEvents_sent evs _ (start_sent _ _ _ h)

theorem execCommand_sent [Runnable v] {base : List (Pending v.event)} {outs : List OutLine} (a : Acc v) (x : CommandV v.data v.event v.caller)
    (c : (Ty.origin v.caller).den0) (i : x.payload.den0) (h : Sent base outs a) :
    (∀ b, execCommand a x c i = .ok (.accepted b) → Sent base outs b) ∧
    (∀ b j, execCommand a x c i = .ok (.rejected b j) → Sent base outs b) := by
  have ha : Sent base outs ({ a with state := { a.state with fresh := a.state.fresh + 1 } } : Acc v) := h
  unfold execCommand
  simp only
  generalize x.decide.fn (ctx a.state a.state.data c i, ()) = d
  match d with
  | .inl (evs, ()) =>
    simp only
    cases broken (rulesAt x.ensures (afterCtx (ctx a.state a.state.data c i)
      (applyEvents { a with state := { a.state with fresh := a.state.fresh + 1 } } evs).state.data)) with
    | cons n ns => exact ⟨fun _ hb => by simp at hb, fun _ _ hb => by simp at hb⟩
    | nil =>
      refine ⟨fun b hb => ?_, fun b j hb => by simp at hb⟩
      simp only [Except.ok.injEq, Ran.accepted.injEq] at hb
      exact hb ▸ applyEvents_sent _ _ ha
  | .inr (.inl (j, ())) => exact ⟨fun _ hb => (by cases hb), fun b j hb => (by cases hb; exact ha)⟩

theorem runCommand_sent [Runnable v] {base : List (Pending v.event)} {outs : List OutLine} {a b : Acc v} {x : CommandV v.data v.event v.caller}
    {i : x.payload.den0} {f : Fun (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))}
    (h : Sent base outs a) (hb : runCommand a x i f = .ok b) : Sent base outs b := by
  unfold runCommand at hb
  simp only [bind, Except.bind] at hb
  split at hb
  · cases hb
  split at hb
  · cases hb
  · rename_i r hr
    cases r with
    | accepted a1 => cases hb; exact applyEvents_sent _ _ ((execCommand_sent a _ _ _ h).1 a1 hr)
    | rejected a1 j => cases hb; exact applyEvents_sent _ _ ((execCommand_sent a _ _ _ h).2 a1 j hr)

theorem runOwn_sent [Runnable v] {base : List (Pending v.event)} {outs : List OutLine} (a : Acc v) (e : OwnSend v)
    (h : Sent base outs a) : ∀ b, runOwn a e = .ok b → Sent base outs b := by
  intro b hb
  obtain ⟨e, _⟩ := e
  replace hb := runOwn_cases hb
  rcases hb with ⟨x, _, -, _, _, _, rfl, hb⟩ | ⟨x, _, _, _, _, rfl, hb⟩
  · exact runCommand_sent h hb
  · unfold runQuery at hb
    split at hb
    · cases hb
    · cases hb; exact applyEvents_sent _ _ h

theorem finish_sent [Runnable v] (s0 : State v) (r : Acc v) {base : List (Pending v.event)}
    (h0 : base.Sublist s0.pending) (hr : Sent base [] r) :
    ∃ base' ps, base'.Sublist s0.pending ∧ (finish s0 r).state.pending = base' ++ ps ∧
      (finish s0 r).out = ps.map Pending.line := by
  unfold finish ended
  split
  · exact ⟨_, [], .refl _, by simp, rfl⟩
  · rename_i a h
    split
    · exact ⟨_, [], .refl _, by simp, rfl⟩
    · obtain ⟨ps, h1, h2⟩ := settle_keeps (Sent base [])
        (fun a e rest _ h b hb => runOwn_sent { a with own := rest } e h b hb) _ r hr a h
      exact ⟨base, ps, h0, h1, h2⟩

theorem fire_pending (s : State v) (t : Option (TimerRef v)) : ∀ s' reqs, fire s t = some (s', reqs) →
    s'.pending = s.pending := fun _ _ h => by rw [fire_state h]

theorem step_sent [Runnable v] (s : State v) (x : Input v) :
    ∃ base ps, base.Sublist s.pending ∧ (step v s x).state.pending = base ++ ps ∧
      (step v s x).out = ps.map Pending.line := by
  have h0 : ∀ s' : State v, Sent s'.pending [] ({ state := s' } : Acc v) := fun s' => ⟨[], by simp, rfl⟩
  refine step_cases (fun _ _ => ⟨_, [], .refl _, by cases x <;> simp [haltState], rfl⟩) (fun a hb => ?_)
  have hp : (haltState s x).pending = s.pending := by cases x <;> rfl
  rw [← hp]
  have hc := cascade_inv hb
  cases x with
  | command i caller payload =>
    exact finish_sent _ _ (base := s.pending) (by rw [hp]; exact .refl _) ((execCommand_sent _ _ _ _ (h0 s)).1 a hc.2)
  | query => exact hc.elim
  | response to w =>
    obtain ⟨t, value⟩ := w
    obtain ⟨p, e, -, -, rfl⟩ := hc
    exact finish_sent _ _ (by rw [hp]; exact List.filter_sublist) (applyEvents_sent _ _ (h0 _))
  | event i value =>
    obtain rfl := hc
    exact finish_sent _ _ (base := s.pending) (by rw [hp]; exact .refl _) (applyEvents_sent _ _ (h0 _))
  | clock advance =>
    obtain ⟨s', reqs, -, hf, rfl⟩ := hc
    exact finish_sent _ _ (base := s.pending) (by rw [hp]; exact .refl _)
      (start_sent _ _ _ (by have := h0 s'; rwa [fire_pending _ _ s' reqs hf] at this))
  | timer t =>
    obtain ⟨s', reqs, -, hf, rfl⟩ := hc
    exact finish_sent _ _ (base := s.pending) (by rw [hp]; exact .refl _)
      (start_sent _ _ _ (by have := h0 s'; rwa [fire_pending _ _ s' reqs hf] at this))

theorem step_outsWait [Runnable v] (s : State v) (x : Input v) :
    ∀ l ∈ (step v s x).out, ∃ p ∈ (step v s x).state.pending, l = p.line := by
  obtain ⟨_base, ps, _, hp, ho⟩ := step_sent s x
  intro l hl
  rw [ho] at hl
  obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 hl
  exact ⟨p, hp ▸ List.mem_append_right _ hpm, rfl⟩

end Step

theorem pendingOf_shape {e : Ty} : (shs : List (PendingShape e)) → (id : Nat) →
    (x : Ty.alts (shs.map PendingShape.alt)) →
    ∃ sh ∈ shs, sh.external = (pendingOf shs id x).external ∧ sh.name = (pendingOf shs id x).request.name
  | sh :: _, _, .inl _ => ⟨sh, List.mem_cons_self, rfl, rfl⟩
  | _ :: shs, id, .inr y => by
    obtain ⟨sh, hm, h⟩ := pendingOf_shape shs id y
    exact ⟨sh, List.mem_cons_of_mem _ hm, h⟩

section
variable {v : ServiceV}

theorem execCommand_rejected [Runnable v] {a b : Acc v} {x : CommandV v.data v.event v.caller} {c : (Ty.origin v.caller).den0}
    {i : x.payload.den0} {j : x.rejection.den0} (h : execCommand a x c i = .ok (.rejected b j)) :
    ∃ cx, x.decide.fn (cx, ()) = .inr (.inl (j, ())) := by
  unfold execCommand at h
  dsimp only at h
  refine ⟨ctx a.state a.state.data c i, ?_⟩
  generalize x.decide.fn (ctx a.state a.state.data c i, ()) = d at h ⊢
  match d with
  | .inl (evs, ()) => simp only at h; split at h <;> cases h
  | .inr (.inl (j', ())) => cases h; rfl

theorem step_command_outcome [Runnable v] (s : State v) (i : Fin v.commands.length) (caller : v.caller.den0)
    (payload : (v.commands.get i).payload.den0) :
    (∀ w, (step v s (.command i caller payload)).outcome = .halted (.invalid w) →
      admit (v.commands.get i).callers (v.commands.get i).validates (outside caller) payload = some w) ∧
    (∀ w, (step v s (.command i caller payload)).outcome = .halted (.rejected w) →
      ∃ cx j, w = ⟨(v.commands.get i).rejection, j⟩ ∧
        (v.commands.get i).decide.fn (cx, ()) = .inr (.inl (j, ()))) := by
  refine step_cases (fun h hb => ?_) (fun a _ => ?_)
  · obtain ⟨w, rfl, he⟩ | ⟨b, j, rfl, he⟩ | ⟨f, rfl, -⟩ := done_inv hb
    · exact ⟨fun _ h => by cases h; exact he, nofun⟩
    · obtain ⟨cx, hd⟩ := execCommand_rejected he.2
      exact ⟨nofun, fun _ h => by cases h; exact ⟨cx, j, rfl, hd⟩⟩
    · exact ⟨nofun, nofun⟩
  · rcases finish_outcome _ a with h | ⟨f, h⟩ <;> rw [h] <;> exact ⟨nofun, nofun⟩

theorem step_query_outcome [Runnable v] (s : State v) (i : Fin v.queries.length) (caller : v.caller.den0)
    (payload : (v.queries.get i).payload.den0) (w : Inadmissible)
    (h : (step v s (.query i caller payload)).outcome = .halted (.invalid w)) :
    admit (v.queries.get i).callers (v.queries.get i).validates (outside caller) payload = some w := by
  obtain ⟨hl, hb, hs⟩ := query_done s i caller payload
  rw [hs] at h
  obtain ⟨w', rfl, he⟩ | ⟨o, rfl, -⟩ := done_inv hb <;> cases h
  unfold execQuery at he
  split at he
  · cases he; rename_i had; exact had
  · cases he


theorem admit_callers {i : Ty} {callers : List (Ty.origin v.caller).den0} {validates : List (RuleV i)}
    {caller : (Ty.origin v.caller).den0} {payload : i.den0} (h : admit callers validates caller payload = some .callers) :
    callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 caller) = false := by
  unfold admit at h
  split at h
  · split at h <;> cases h
  · rename_i ha; simpa using ha

theorem admit_rules {i : Ty} {callers : List (Ty.origin v.caller).den0} {validates : List (RuleV i)}
    {caller : (Ty.origin v.caller).den0} {payload : i.den0} {rs : List String}
    (h : admit callers validates caller payload = some (.rules rs)) :
    callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 caller) = true ∧ rs = broken (rulesAt validates payload) := by
  unfold admit at h
  split at h
  · rename_i ha
    split at h
    · cases h
    · rename_i hb; cases h; exact ⟨ha, hb.symm⟩
  · cases h

theorem step_command_admitted [Runnable v] (s : State v) (i : Fin v.commands.length) (caller : v.caller.den0)
    (payload : (v.commands.get i).payload.den0)
    (h : ∀ w, (step v s (.command i caller payload)).outcome ≠ .halted (.invalid w)) :
    (v.commands.get i).callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 (outside caller)) = true := by
  cases hany : (v.commands.get i).callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 (outside caller))
  · have had : admit (v.commands.get i).callers (v.commands.get i).validates (outside caller) payload = some .callers := by
      unfold admit; rw [hany]; rfl
    exact absurd (by simp only [step, Step.begin, Step.Begun.finish_done, had]) (h .callers)
  · rfl

/-- A command no outside caller may send is, as an input, Invalid for its caller whatever the state: nothing but the
fresh counter every command input advances changes, and nothing is emitted or sent. -/
theorem step_command_own [Runnable v] (s : State v) (i : Fin v.commands.length) (caller : v.caller.den0)
    (payload : (v.commands.get i).payload.den0) (h : hasOutside (v.commands.get i).callers = false) :
    step v s (.command i caller payload) = ⟨{ s with fresh := s.fresh + 1 }, .halted (.invalid .callers), [], []⟩ := by
  have hany : (v.commands.get i).callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 (outside caller)) = false :=
    Bool.eq_false_iff.2 fun ha => absurd (hasOutside_of_any ha) (by rw [h]; nofun)
  have had : admit (v.commands.get i).callers (v.commands.get i).validates (outside caller) payload = some .callers := by
    unfold admit; rw [hany]; rfl
  simp only [step, Step.begin, Step.Begun.finish_done, had, Step.haltState]

theorem step_query_admitted [Runnable v] (s : State v) (i : Fin v.queries.length) (caller : v.caller.den0)
    (payload : (v.queries.get i).payload.den0)
    (h : ∀ w, (step v s (.query i caller payload)).outcome ≠ .halted (.invalid w)) :
    (v.queries.get i).callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 (outside caller)) = true := by
  cases hany : (v.queries.get i).callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 (outside caller))
  · have had : admit (v.queries.get i).callers (v.queries.get i).validates (outside caller) payload = some .callers := by
      unfold admit; rw [hany]; rfl
    have hex : execQuery s (v.queries.get i) (outside caller) payload = .error .callers := by
      unfold execQuery; rw [had]
    exact absurd (by simp only [step, Step.begin, Step.Begun.finish_done, hex]) (h .callers)
  · rfl

end

theorem invalidCaller_covered {rules : RuleNames} {of : RequestKind} {name : String} {c : Ty} {callers : List (Ty.origin c).den0}
    {x : c.den0} (ho : hasOutside callers = true)
    (hany : callers.any ((Ty.semWith Dsl.base (Ty.origin c)).2 (Step.outside x)) = false) :
    .invalidCallers of name ∈ invalidTargets rules of name c callers := by
  have hc : coversOutside c callers = false := by
    cases hcv : coversOutside c callers
    · rfl
    · rw [coversOutside_sound c hcv x] at hany; cases hany
  simp [invalidTargets, hc, ho]

theorem invalidRule_covered {rules : RuleNames} {of : RequestKind} {name n : String} {c : Ty} {callers : List (Ty.origin c).den0}
    {x : c.den0} (hany : callers.any ((Ty.semWith Dsl.base (Ty.origin c)).2 (Step.outside x)) = true)
    (hn : n ∈ rules name) :
    .invalidRules of name n ∈ invalidTargets rules of name c callers := by
  have ho := hasOutside_of_any hany
  simp only [invalidTargets, ho, ↓reduceIte]
  exact List.mem_append_right _ (List.mem_map.2 ⟨n, hn, rfl⟩)

/-- Whether an outside caller can send the input: a request to a command or query that lists some outside caller, or
an input of another kind. -/
def _root_.Tazuna.Ir.Input.Routed {v : ServiceV} : Input v → Bool
  | .command i .. => hasOutside (v.commands.get i).callers
  | .query i .. => hasOutside (v.queries.get i).callers
  | .response .. | .event .. | .clock .. | .timer .. => true

theorem classes_covered {P : List AnySite} {v : ServiceV} [Runnable v]
    (hP : SitesUnique P) (hv : v.Reach P) {rules : RuleNames} (hr : RulesListed v rules) {s : State v} (hs : Step.PendingInv P s)
    (x : Input v) (hx : x.Routed = true) : ∀ c ∈ classes v x (step v s x), c ∈ targets v rules := by
  intro c hc
  simp only [classes, List.mem_append, List.mem_map] at hc
  rcases hc with (hc | ⟨ev, -, rfl⟩) | ⟨o, ho, rfl⟩
  · cases x with
    | command i caller payload =>
      obtain ⟨hinv, hrej⟩ := step_command_outcome s i caller payload
      have inCmd : ∀ g, g ∈ (if hasOutside (v.commands.get i).callers then
          BehaviorTarget.accepted (v.commands.get i).name ::
            (variantsOf (v.commands.get i).rejection).map (.rejected (v.commands.get i).name) else []) ++
          invalidTargets rules .command (v.commands.get i).name v.caller (v.commands.get i).callers → g ∈ targets v rules :=
        fun g hg => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.2 ⟨_, List.get_mem _ _, hg⟩)))
      have hout : (∀ w, (step v s (.command i caller payload)).outcome ≠ .halted (.invalid w)) →
          hasOutside (v.commands.get i).callers = true :=
        fun h => hasOutside_of_any (step_command_admitted s i caller payload h)
      cases ho : (step v s (.command i caller payload)).outcome with
      | accepted =>
        rw [ho] at hc
        simp only [responseClasses, List.mem_singleton] at hc
        subst hc
        have hO := hout fun rs h => by rw [ho] at h; cases h
        refine inCmd _ (List.mem_append_left _ ?_)
        simp only [hO, ↓reduceIte]; exact List.mem_cons_self
      | halted h =>
        cases h with
        | rejected w =>
          rw [ho] at hc
          simp only [responseClasses, List.mem_singleton] at hc
          subst hc
          have hO := hout fun rs h => by rw [ho] at h; cases h
          obtain ⟨cx, j, rfl, hd⟩ := hrej w ho
          refine inCmd _ (List.mem_append_left _ ?_)
          simp only [hO, ↓reduceIte]
          exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, variantOf_mem _ j, rfl⟩)
        | invalid w =>
          rw [ho] at hc
          have had := hinv w ho
          cases w with
          | callers =>
            simp only [responseClasses, List.mem_singleton] at hc
            subst hc
            exact inCmd _ (List.mem_append_right _ (invalidCaller_covered (rules := rules) hx (admit_callers had)))
          | rules rs =>
            simp only [responseClasses] at hc
            obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hc
            obtain ⟨hany, rfl⟩ := admit_rules had
            exact inCmd _ (List.mem_append_right _ (invalidRule_covered hany (hr.1 i payload n hn)))
        | resolved _ | notEnabled _ | fault _ => rw [ho] at hc; simp [responseClasses] at hc
    | query i caller payload =>
      have inQ : ∀ g, g ∈ (if hasOutside (v.queries.get i).callers then [BehaviorTarget.resolved (v.queries.get i).name]
          else []) ++ invalidTargets rules .query (v.queries.get i).name v.caller (v.queries.get i).callers →
          g ∈ targets v rules := fun g hg =>
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.2 ⟨_, List.get_mem _ _, hg⟩)))
      cases ho : (step v s (.query i caller payload)).outcome with
      | accepted => rw [ho] at hc; simp [responseClasses] at hc
      | halted h =>
        cases h with
        | resolved _ =>
          rw [ho] at hc
          simp only [responseClasses, List.mem_singleton] at hc
          subst hc
          have hO := hasOutside_of_any
            (step_query_admitted s i caller payload fun w h => by rw [ho] at h; cases h)
          refine inQ _ (List.mem_append_left _ ?_)
          simp only [hO, ↓reduceIte]; exact List.mem_cons_self
        | invalid w =>
          rw [ho] at hc
          have had := step_query_outcome s i caller payload w ho
          cases w with
          | callers =>
            simp only [responseClasses, List.mem_singleton] at hc
            subst hc
            exact inQ _ (List.mem_append_right _ (invalidCaller_covered (rules := rules) hx (admit_callers had)))
          | rules rs =>
            simp only [responseClasses] at hc
            obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hc
            obtain ⟨hany, rfl⟩ := admit_rules had
            exact inQ _ (List.mem_append_right _ (invalidRule_covered hany (hr.2 i payload n hn)))
        | rejected _ | notEnabled _ | fault _ => rw [ho] at hc; simp [responseClasses] at hc
    | response _ _ | event _ _ | clock _ | timer _ => simp [responseClasses] at hc
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_, variantOf_mem _ ev, rfl⟩))
  · obtain ⟨p, hp, rfl⟩ := Step.step_outsWait s x o ho
    obtain ⟨y, hy⟩ := (step_inv hP hv s hs x).shaped p hp
    obtain ⟨sh, hsh, hx, hn⟩ := pendingOf_shape (shapes v) p.id y
    rw [hy] at hx hn
    have hl : BehaviorTarget.request sh.external sh.name = .request p.line.external p.line.name := by
      simp [Step.Pending.line, hx, hn]
    rw [← hl]
    exact List.mem_append_right _ ((mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 (List.mem_map.2 ⟨sh, hsh, rfl⟩))

/-- Whether only a command no outside caller is listed for shows the target's class: its refusal of the caller, the one
response such a command has as an input. -/
def BehaviorTarget.byOwn (v : ServiceV) : BehaviorTarget → Bool
  | .invalidCallers .command c => v.commands.any fun x => x.name == c && !hasOutside x.callers
  | _ => false

/-- Whether only a query's response shows the target's class. -/
def BehaviorTarget.byQuery : BehaviorTarget → Bool
  | .resolved _ | .invalidCallers .query _ | .invalidRules .query _ _ => true
  | _ => false

theorem invalidCaller_of_invalidTargets {rules : RuleNames} {of k : RequestKind} {request r : String} {c : Ty}
    {callers : List (Ty.origin c).den0} (h : BehaviorTarget.invalidCallers k r ∈ invalidTargets rules of request c callers) :
    k = of ∧ r = request ∧ hasOutside callers = true := by
  unfold invalidTargets at h
  split at h
  · rename_i ho
    simp only [List.mem_append, List.mem_map] at h
    rcases h with h | ⟨_, _, h⟩
    · split at h
      · simp at h
      · simp at h; exact ⟨h.1, h.2, ho⟩
    · cases h
  · simp at h

/-- No target of the service is only an own-only command's refusal of its caller: `targets` lists a caller refusal only
for a request some outside caller is listed for, and no two requests share a name. -/
theorem byOwn_of_targets {v : ServiceV} (hn : (v.commands.map (·.name) ++ v.queries.map (·.name)).Nodup)
    {rules : RuleNames} {g : BehaviorTarget} (h : g ∈ targets v rules) : g.byOwn v = false := by
  cases g with
  | invalidCallers k r =>
    cases k with
    | query => rfl
    | command =>
      simp only [BehaviorTarget.byOwn, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', not_and]
      intro y hy hyn hyo
      obtain ⟨hcn, -, -⟩ := List.nodup_append.1 hn
      simp only [targets, List.mem_append, List.mem_flatMap, List.mem_map] at h
      rcases h with ((⟨x, hx, h⟩ | ⟨q, hq, h⟩) | ⟨_, _, h⟩) | h
      · rcases h with h | h
        · split at h <;> simp at h
        · obtain ⟨-, rfl, ho⟩ := invalidCaller_of_invalidTargets h
          have := nodup_map_inj hcn hy hx hyn
          subst this; simp_all
      · rcases h with h | h
        · split at h <;> simp at h
        · cases (invalidCaller_of_invalidTargets h).1
      · cases h
      · obtain ⟨_, _, h⟩ := (mem_dedupBy (fun _ _ => beq_iff_eq) _ _).1 h |> List.mem_map.1
        cases h
  | _ => rfl

end Tazuna.Ir
