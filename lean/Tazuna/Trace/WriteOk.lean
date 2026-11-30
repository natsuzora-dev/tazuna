import Tazuna.Trace.WireThm
import Tazuna.Trace.Run
import Tazuna.Semantics.Checked
import Tazuna.Semantics.GenTarget

/-! Writing never fails where check's facts hold: a value of a type that `encodes` has a wire form once every id it holds
has a name (`enc_isSome`), every type a run writes is one of the service's wire types, whose values check found to
encode, and the writer names every fresh id; an id from outside is written as itself. So a run that faults nowhere
writes a trace (`traceOf_ok`). -/

namespace Tazuna.Trace

open Tazuna.Ir Tazuna.Ir.Step

theorem mapM_isSome {α β : Type} {f : α → Option β} : (xs : List α) → (∀ x ∈ xs, (f x).isSome) →
    (xs.mapM f).isSome
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x List.mem_cons_self)
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.1 (mapM_isSome xs fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp [List.mapM_cons, hy, hys]

section
variable (T : List TypeDecl) (name : IdV → Option String)

theorem encs_length : (ts : List Ty) → (x : (Ty.semsWith Dsl.base ts).1) → (ws : List Wire) →
    encs T name ts x = some ws → ws.length = ts.length
  | [], (), ws, h => by simp only [encs, Option.some.injEq] at h; subst h; rfl
  | t :: ts, (y, ys), ws, h => by
    simp only [encs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, -, ws', hws', rfl⟩ := h
    simp only [List.length_cons, encs_length ts ys ws' hws']

-- One mutual block proves the theorems together.
set_option linter.unusedSectionVars false

mutual
theorem enc_isSome : (t : Ty) → t.encodes T = true → (x : t.den0) →
    (∀ a b, IdV.fresh a b ∈ idsOf T t x → (name (.fresh a b)).isSome) → (enc T name t x).isSome
  | .int, _, _, _ | .str, _, _, _ | .point .day, _, _, _ | .point .ms, _, _, _ | .span, _, _, _ | .bool, _, _, _ => rfl
  | .id, _, .fresh a b, h => by simpa [enc] using h a b (List.mem_singleton_self _)
  | .id, _, .named _, _ => rfl
  | .list t, he, xs, h => by
    simp only [enc, Option.isSome_map]
    exact mapM_isSome xs fun x hx => enc_isSome t he x fun a b hi => h a b (List.mem_flatMap.2 ⟨x, hx, hi⟩)
  | .bag t, he, xs, h => by
    simp only [enc, Option.isSome_map]
    exact mapM_isSome _ fun x hx => enc_isSome t he x fun a b hi => h a b (List.mem_flatMap.2 ⟨x, hx, hi⟩)
  | .tuple ts, he, x, h => by
    simp only [enc, Option.isSome_map]
    exact encs_isSome ts he x h
  | .adt 0 _ _, he, _, _ => by simp [Ty.encodes] at he
  | .adt 1 _ vs, he, x, _ => by
    simp only [Ty.encodes] at he
    split at he
    · match x with
      | .inl () => rfl
    · cases he
  | .adt (i + 2) _ vs, he, x, h => by
    simp only [Ty.encodes] at he
    exact encAlts_isSome vs _ 0 he x h
  | .table k v, he, x, h => by
    simp only [Ty.encodes, Bool.and_eq_true] at he
    simp only [enc, Option.isSome_map]
    refine mapM_isSome _ fun e he' => ?_
    have hk := enc_isSome k he.1 e.1 fun a b hi => h a b (List.mem_flatMap.2 ⟨e, he', List.mem_append_left _ hi⟩)
    have hv := enc_isSome v he.2 e.2 fun a b hi => h a b (List.mem_flatMap.2 ⟨e, he', List.mem_append_right _ hi⟩)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hv
    simp [ha, hb]
  | .fn .., he, _, _ | .param _, he, _, _ | .dsl .., he, _, _ => by simp [Ty.encodes] at he
theorem encs_isSome : (ts : List Ty) → Ty.encodess T ts = true → (x : (Ty.semsWith Dsl.base ts).1) →
    (∀ a b, IdV.fresh a b ∈ idsOfs T ts x → (name (.fresh a b)).isSome) → (encs T name ts x).isSome
  | [], _, (), _ => rfl
  | t :: ts, he, (x, xs), h => by
    simp only [Ty.encodess, Bool.and_eq_true] at he
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1
      (enc_isSome t he.1 x fun a b hi => h a b (List.mem_append_left _ hi))
    obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.1
      (encs_isSome ts he.2 xs fun a b hi => h a b (List.mem_append_right _ hi))
    simp [encs, hw, hws]
theorem encAlts_isSome : (vs : List (List Ty)) → (decl : List Variant) → (k : Nat) →
    Ty.encodesAlts T decl k vs = true → (x : (Ty.semAltsWith Dsl.base vs).1) →
    (∀ a b, IdV.fresh a b ∈ idsOfAlts T vs x → (name (.fresh a b)).isSome) →
    (encAlts T name decl k vs x).isSome
  | [], _, _, _, x, _ => nomatch x
  | fs :: _, decl, k, he, .inl x, h => by
    simp only [Ty.encodesAlts, Bool.and_eq_true] at he
    obtain ⟨⟨hv, hfs⟩, -⟩ := he
    split at hv
    · rename_i tag keys hvar
      simp only [beq_iff_eq] at hv
      obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.1 (encs_isSome fs hfs x h)
      have hlen := encs_length T name fs x ws hws
      simp [encAlts, hvar, hws, hv, hlen]
    · cases hv
  | _ :: vs, decl, k, he, .inr y, h => by
    simp only [Ty.encodesAlts, Bool.and_eq_true] at he
    exact encAlts_isSome vs decl (k + 1) he.2 y h
end

end

section
variable {T : List TypeDecl} {v : ServiceV}

/-- What writing one item keeps: names that keep `Names.Ok`, and a line. -/
def Keeps {α : Type} (f : Names → α → Names × Option Line) (a : α) : Prop :=
  ∀ ns : Names, ns.Ok → (f ns a).1.Ok ∧ (f ns a).2.isSome

theorem Names.enc_ok {ns : Names} (h : ns.Ok) {t : Ty} (he : t.encodes T = true) (x : t.den0) :
    (ns.enc T t x).1.Ok ∧ (ns.enc T t x).2.isSome := by
  obtain ⟨h1, -, h3⟩ := Names.bind_ok h (idsOf T t x)
  exact ⟨h1, enc_isSome T _ t he x h3⟩

theorem Names.wire_ok {ns : Names} (h : ns.Ok) (n : Nat) : (ns.wire n).1.Ok := by
  unfold Names.wire
  split
  · exact h
  · exact ⟨h.fresh, h.nodup⟩

theorem writeAll_ok {α : Type} {f : Names → α → Names × Option Line} :
    (as : List α) → (∀ a ∈ as, Keeps f a) → ∀ ns : Names, ns.Ok →
      (writeAll f ns as).1.Ok ∧ (writeAll f ns as).2.isSome
  | [], _, _, h => ⟨h, rfl⟩
  | a :: as, hk, ns, h => by
    obtain ⟨h1, h3⟩ := hk a List.mem_cons_self ns h
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h3
    have ih := writeAll_ok as (fun b hb => hk b (List.mem_cons_of_mem _ hb)) _ h1
    simp only [writeAll]
    revert h1 hl ih
    generalize f ns a = r
    obtain ⟨ns', l'⟩ := r
    intro h1 hl ih
    simp only at hl
    subst hl
    exact ⟨ih.1, by simp [Option.isSome_map, ih.2]⟩

theorem wire_encodes {P : List AnySite} {E : List AnyEffectSite} (chk : Ir.Checked P E T v) {t : Ty}
    (ht : t ∈ v.wireTys) : t.encodes T = true := by
  have h := chk.wire
  simp only [ServiceV.wireOk, List.all_eq_true, Bool.and_eq_true] at h
  exact (h t ht).1.1

theorem pendingOf_mem {e : Ty} : (shs : List (PendingShape e)) → (id : Nat) → (x : Ty.alts (shs.map PendingShape.fields)) →
    ∃ sh ∈ shs, ∃ y, pendingOf shs id x = sh.pending id y
  | sh :: _, _, .inl x => ⟨sh, List.mem_cons_self, x, rfl⟩
  | _ :: shs, id, .inr y => by
    obtain ⟨sh, hsh, z, hz⟩ := pendingOf_mem shs id y
    exact ⟨sh, List.mem_cons_of_mem _ hsh, z, hz⟩

/-- A request a state can hold is one an external declares, with its name and types. -/
theorem atShapes_declared {p : Step.Pending v.event} (h : AtShapes (shapes v) p) : ∃ d, (p.external, d) ∈ v.declared ∧
    d.name = p.request.name ∧ d.types = p.request.input :: p.request.output :: p.request.rejection.toList := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨sh, hsh, y, hy⟩ := pendingOf_mem _ _ x
  rw [hx] at hy
  rw [hy]
  simp only [PendingShape.pending]
  simp only [shapes, List.mem_flatMap] at hsh
  obtain ⟨⟨ks, snd, sites⟩, -, hsh⟩ := hsh
  split at hsh
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hsh
    simp only [requestShapes, requestShapesAt, List.mem_flatMap] at hr
    obtain ⟨⟨o, d⟩, hd, hr⟩ := hr
    cases d with
    | externalCommand n i o' j =>
      obtain ⟨⟨aΓ, a⟩, -, hr⟩ := List.mem_filterMap.1 hr
      split at hr
      · cases hr; exact ⟨_, hd, rfl, rfl⟩
      · cases hr
    | externalQuery n i o' f =>
      obtain ⟨_, -, hr⟩ := List.mem_flatMap.1 hr
      obtain ⟨⟨aΓ, a⟩, -, hr⟩ := List.mem_filterMap.1 hr
      split at hr
      · cases hr; exact ⟨_, hd, rfl, rfl⟩
      · cases hr
    | command | query | source => simp at hr
  · simp at hsh

/-- A request a state can hold asks with types the service may request, which are wire types. -/
theorem atShapes_tys {p : Step.Pending v.event} (h : AtShapes (shapes v) p) :
    p.request.input ∈ v.wireTys ∧ p.request.output ∈ v.wireTys ∧ ∀ j, p.request.rejection = some j → j ∈ v.wireTys := by
  obtain ⟨d, hd, -, hts⟩ := atShapes_declared h
  have hdecl : ∀ t ∈ d.types, t ∈ v.wireTys := fun t ht => by
    simp only [ServiceV.wireTys]
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨(p.external, d), hd, ?_⟩))))
    cases d <;> cases hrj : p.request.rejection <;> simp_all [DeclaredV.types]
  rw [hts] at hdecl
  exact ⟨hdecl _ (by simp), hdecl _ (by simp), fun j hj => hdecl _ (by simp [hj])⟩

end

section
variable (T : List TypeDecl) {v : ServiceV}

theorem finish_answers {s0 : State v} {r : Except Fault (Acc v)} {w : WireVal} :
    (finish T s0 r .accepted).outcome ≠ .answered w ∧ (finish T s0 r .accepted).outcome ≠ .rejected w := by
  rcases finish_outcome (T := T) s0 r .accepted with h | ⟨f, h⟩ <;> rw [h] <;> exact ⟨nofun, nofun⟩

/-- A step answers with a query's output and rejects with a command's rejection, which are wire types. -/
theorem step_outcome_tys (s : State v) (x : Input v) :
    (∀ w, (step T v s x).outcome = .answered w → w.1 ∈ v.wireTys) ∧
      (∀ w, (step T v s x).outcome = .rejected w → w.1 ∈ v.wireTys) := by
  have hc : ∀ i : Fin v.commands.length, (v.commands.get i).rejection ∈ v.wireTys := fun i => by
    simp only [ServiceV.wireTys]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.get_mem _ _,
        List.mem_cons_of_mem _ List.mem_cons_self⟩))))))
  have hq : ∀ i : Fin v.queries.length, (v.queries.get i).output ∈ v.wireTys := fun i => by
    simp only [ServiceV.wireTys]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.get_mem _ _,
        List.mem_cons_of_mem _ List.mem_cons_self⟩))))))
  cases x with
  | command i caller input =>
    simp only [step, Step.begin]
    split
    · exact ⟨nofun, nofun⟩
    · exact ⟨nofun, fun w h => by cases h; exact hc i⟩
    · exact ⟨nofun, nofun⟩
    · exact ⟨fun w h => absurd h (finish_answers T).1, fun w h => absurd h (finish_answers T).2⟩
  | query i caller input =>
    simp only [step, Step.begin]
    split
    · exact ⟨nofun, nofun⟩
    · exact ⟨fun w h => by cases h; exact hq i, nofun⟩
  | answer to w =>
    obtain ⟨t, value⟩ := w
    simp only [step, Step.begin]
    split
    · exact ⟨nofun, nofun⟩
    · split
      · exact ⟨nofun, nofun⟩
      · split
        · exact ⟨nofun, nofun⟩
        · exact ⟨fun w h => absurd h (finish_answers T).1, fun w h => absurd h (finish_answers T).2⟩
  | event i value => exact ⟨fun w h => absurd h (finish_answers T).1, fun w h => absurd h (finish_answers T).2⟩
  | clock t tm =>
    simp only [step, Step.begin]
    split
    · exact ⟨nofun, nofun⟩
    · split
      · exact ⟨nofun, nofun⟩
      · exact ⟨fun w h => absurd h (finish_answers T).1, fun w h => absurd h (finish_answers T).2⟩

end

section
variable {T : List TypeDecl} {v : ServiceV} {P : List AnySite} {E : List AnyEffectSite}

/-- The out lines of a result that faults nowhere, whose values are of wire types, are written. -/
theorem outLines_ok (chk : Ir.Checked P E T v) {ns : Names} (h : ns.Ok) (answerTo : Option String) (r : Result v)
    (hnf : r.outcome.taken = true) (hans : ∀ w, r.outcome = .answered w → w.1 ∈ v.wireTys)
    (hrej : ∀ w, r.outcome = .rejected w → w.1 ∈ v.wireTys) (hout : ∀ o ∈ r.out, o.input.1 ∈ v.wireTys) :
    (outLines T v ns answerTo r).1.Ok ∧ (outLines T v ns answerTo r).2.isSome := by
  have hev : v.event ∈ v.wireTys := List.mem_cons_of_mem _ List.mem_cons_self
  have rest : ∀ (ns1 : Names) (a : List Line), ns1.Ok →
      (match writeAll (eventLine T v r.state.now) ns1 r.events with
        | (ns, none) => (ns, none)
        | (ns, some evs) => let o := writeAll (sentLine T r.state.now) ns r.out; (o.1, o.2.map (a ++ evs ++ ·))).1.Ok ∧
      (match writeAll (eventLine T v r.state.now) ns1 r.events with
        | (ns, none) => (ns, none)
        | (ns, some evs) => let o := writeAll (sentLine T r.state.now) ns r.out;
          (o.1, o.2.map (a ++ evs ++ ·))).2.isSome := by
    intro ns1 a hok1
    have hevs := writeAll_ok (f := eventLine T v r.state.now) r.events (fun ev _ ns' h' => by
      obtain ⟨h1, h3⟩ := Names.enc_ok h' (wire_encodes chk hev) ev
      exact ⟨h1, by simpa [eventLine] using h3⟩) ns1 hok1
    revert hevs
    generalize writeAll (eventLine T v r.state.now) ns1 r.events = q
    obtain ⟨nsq, evq⟩ := q
    intro hevs
    obtain ⟨evs, rfl⟩ := Option.isSome_iff_exists.1 hevs.2
    have houts := writeAll_ok (f := sentLine T r.state.now) r.out (fun o ho ns' h' => by
      have hw1 := Names.wire_ok h' o.id
      obtain ⟨h1, h3⟩ := Names.enc_ok hw1 (wire_encodes chk (hout o ho)) o.input.2
      exact ⟨h1, by simpa [sentLine] using h3⟩) nsq hevs.1
    exact ⟨houts.1, by simp [Option.isSome_map, houts.2]⟩
  unfold outLines
  cases answerTo with
  | none => exact rest ns [] h
  | some to =>
    dsimp only
    have hl : (answerLine T ns r.state.now to r.outcome).1.Ok ∧
        (answerLine T ns r.state.now to r.outcome).2.isSome := by
      revert hnf hans hrej
      cases r.outcome with
      | accepted | invalid => intros; exact ⟨h, rfl⟩
      | refused _ | fault _ => intro hnf; cases hnf
      | answered w =>
        obtain ⟨t, x⟩ := w
        intro _ hans _
        obtain ⟨h1, h3⟩ := Names.enc_ok h (wire_encodes chk (hans _ rfl)) x
        simp only [answerLine]
        exact ⟨h1, by simpa using h3⟩
      | rejected w =>
        obtain ⟨t, x⟩ := w
        intro _ _ hrej
        obtain ⟨h1, h3⟩ := Names.enc_ok h (wire_encodes chk (hrej _ rfl)) x
        simp only [answerLine]
        exact ⟨h1, by simpa using h3⟩
    revert hl
    generalize answerLine T ns r.state.now to r.outcome = q
    obtain ⟨ns1, l⟩ := q
    intro hl
    obtain ⟨l, rfl⟩ := Option.isSome_iff_exists.1 hl.2
    exact rest ns1 [l] hl.1

end

section
variable {T : List TypeDecl} {v : ServiceV} {P : List AnySite} {E : List AnyEffectSite}

theorem answerWire_ok {ns : Names} (h : ns.Ok) (o : Ty) (rj : Option Ty) (ho : o.encodes T = true)
    (hj : ∀ j, rj = some j → j.encodes T = true) (x : (answerTy o rj).den0) :
    (ns.answerWire T o rj x).1.Ok ∧ (ns.answerWire T o rj x).2.isSome := by
  match rj, x with
  | some j, .inl (x, ()) =>
    have := Names.enc_ok h ho x
    simpa [Names.answerWire] using this
  | some j, .inr (.inl (x, ())) =>
    have := Names.enc_ok h (hj j rfl) x
    simpa [Names.answerWire] using this
  | none, x =>
    have := Names.enc_ok h ho x
    simpa [Names.answerWire] using this

/-- A run's step that takes place writes its out lines. -/
theorem finish'_ok (chk : Ir.Checked P E T v) {run : Run v} (hinv : Inv P run.state) (hok : run.names.Ok)
    (input : Input v) (inLines : List Line) (answerTo : Option String) (k : Nat)
    (hnf : (step T v run.state input).outcome.taken = true) :
    ∃ run', run.finish' T v input inLines answerTo k = .ok run' ∧ run'.state = (step T v run.state input).state ∧
      run'.names.Ok := by
  have hout : ∀ o ∈ (step T v run.state input).out, o.input.1 ∈ v.wireTys := fun o ho => by
    obtain ⟨p, hp, rfl⟩ := step_outsWait T run.state input o ho
    exact (atShapes_tys ((step_inv T chk.reach run.state hinv input).shaped p hp)).1
  have hw := outLines_ok chk hok answerTo _ hnf (step_outcome_tys T run.state input).1
    (step_outcome_tys T run.state input).2 hout
  unfold Run.finish'
  revert hnf hw
  generalize step T v run.state input = r
  intro hnf hw
  cases ho : r.outcome with
  | fault f => rw [ho] at hnf; cases hnf
  | refused w => rw [ho] at hnf; cases hnf
  | _ =>
    all_goals
      simp only [pure, Except.pure]
      revert hw
      generalize outLines T v run.names answerTo r = q
      obtain ⟨ns, outs⟩ := q
      intro hw
      obtain ⟨outs, rfl⟩ := Option.isSome_iff_exists.1 hw.2
      simp only [ho]
      exact ⟨_, rfl, rfl, hw.1⟩

end

section
variable {T : List TypeDecl} {v : ServiceV} {P : List AnySite} {E : List AnyEffectSite}

theorem caller_wire : v.caller ∈ v.wireTys := List.mem_cons_self

theorem command_wire (i : Fin v.commands.length) : (v.commands.get i).input ∈ v.wireTys := by
  simp only [ServiceV.wireTys]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.get_mem _ _, List.mem_cons_self⟩))))))

theorem query_wire (i : Fin v.queries.length) : (v.queries.get i).input ∈ v.wireTys := by
  simp only [ServiceV.wireTys]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.get_mem _ _, List.mem_cons_self⟩))))))

theorem subscribe_wire (i : Fin v.subscribes.length) : (v.subscribes.get i).event ∈ v.wireTys := by
  simp only [ServiceV.wireTys]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩)))))

theorem key_wire (j : Fin v.machines.length) : (v.machines.get j).key ∈ v.wireTys := by
  simp only [ServiceV.wireTys]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩)))

/-- One input of a run that faults nowhere and is refused nowhere is written: its in line, its step and its out lines. -/
theorem runInput_ok (chk : Ir.Checked P E T v) {run : Run v} (hinv : Inv P run.state) (hok : run.names.Ok)
    (k : Nat) (x : Input v) (hnf : (step T v run.state x).outcome.taken = true) :
    ∃ run', run.input T v k x = .ok run' ∧ run'.state = (step T v run.state x).state ∧ run'.names.Ok := by
  have request : ∀ (name : String) (caller : v.caller.den0) (value : WireVal), value.1 ∈ v.wireTys →
      ∀ inp : Input v, (step T v run.state inp).outcome.taken = true →
      ∃ run', Run.input.request T v run k name inp caller value = .ok run' ∧
        run'.state = (step T v run.state inp).state ∧ run'.names.Ok := by
    intro name caller value hv inp hnf'
    obtain ⟨h1, h3⟩ := Names.enc_ok hok (wire_encodes chk caller_wire) caller
    obtain ⟨h4, h6⟩ := Names.enc_ok h1 (wire_encodes chk hv) value.2
    unfold Run.input.request
    revert h1 h3 h4 h6
    generalize run.names.enc T v.caller caller = q1
    obtain ⟨ns1, c⟩ := q1
    intro h1 h3
    obtain ⟨c, rfl⟩ := Option.isSome_iff_exists.1 h3
    dsimp only
    generalize ns1.enc T value.1 value.2 = q2
    obtain ⟨ns2, i⟩ := q2
    intro h4 h6
    obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.1 h6
    dsimp only
    simp only at h1 h4
    exact finish'_ok chk (run := { run with names := ns2, requests := run.requests + 1 })
      hinv h4 inp _ (some (toString (run.requests + 1))) k hnf'
  cases x with
  | command i caller input =>
    exact request _ caller ⟨_, input⟩ (command_wire i) _ hnf
  | query i caller input =>
    exact request _ caller ⟨_, input⟩ (query_wire i) _ hnf
  | answer to w =>
    obtain ⟨ty, value⟩ := w
    unfold Run.input
    dsimp only
    cases hp : run.state.pending.find? (·.id == to) with
    | none =>
      have : (step T v run.state (.answer to ⟨ty, value⟩)).outcome = .refused .unmatched := by
        simp [step, Step.begin, Step.Begun.finish_done, hp]
      rw [this] at hnf; cases hnf
    | some p =>
      dsimp only
      cases hty : Ty.same ty (answerTy p.request.output p.request.rejection) with
      | none =>
        have : (step T v run.state (.answer to ⟨ty, value⟩)).outcome = .refused .unmatched := by
          simp [step, Step.begin, Step.Begun.finish_done, hp, hty]
        rw [this] at hnf; cases hnf
      | some e =>
        obtain ⟨e⟩ := e
        subst e
        dsimp only
        have hpm := List.mem_of_find?_eq_some hp
        obtain ⟨-, hso, hsj⟩ := atShapes_tys (hinv.shaped p hpm)
        have hw1 := Names.wire_ok hok p.id
        obtain ⟨h1, h3⟩ := answerWire_ok hw1 p.request.output p.request.rejection (wire_encodes chk hso)
          (fun j hj => wire_encodes chk (hsj j hj)) value
        revert hw1 h1 h3
        generalize run.names.wire p.id = q1
        obtain ⟨ns1, wn⟩ := q1
        intro hw1
        generalize ns1.answerWire T p.request.output p.request.rejection value = q2
        obtain ⟨ns2, a⟩ := q2
        intro h1 h3
        obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 h3
        simp only at h1
        exact finish'_ok chk (run := { run with names := ns2 }) hinv h1 _ _ none k hnf
  | event i value =>
    unfold Run.input
    dsimp only
    obtain ⟨src, hsrc⟩ := Option.isSome_iff_exists.1 (chk.sources _ (List.get_mem _ i))
    rw [hsrc]
    dsimp only
    obtain ⟨h1, h3⟩ := Names.enc_ok hok (wire_encodes chk (subscribe_wire i)) value
    revert h1 h3
    generalize run.names.enc T (v.subscribes.get i).event value = q
    obtain ⟨ns1, w⟩ := q
    intro h1 h3
    obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.1 h3
    dsimp only
    simp only at h1
    exact finish'_ok chk (run := { run with names := ns1 }) hinv h1 _ _ none k hnf
  | clock t tm =>
    rcases tm with _ | ⟨j, key⟩
    · unfold Run.input
      exact finish'_ok chk hinv hok _ _ none k hnf
    · unfold Run.input
      dsimp only
      obtain ⟨h1, h3⟩ := Names.enc_ok hok (wire_encodes chk (key_wire j)) key
      revert h1 h3
      generalize run.names.enc T (v.machines.get j).key key = q
      obtain ⟨ns1, w⟩ := q
      intro h1 h3
      obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.1 h3
      dsimp only
      simp only at h1
      exact finish'_ok chk (run := { run with names := ns1 }) hinv h1 _ _ none k hnf

end

section
variable {T : List TypeDecl} {v : ServiceV} {P : List AnySite} {E : List AnyEffectSite}

theorem foldInputs_ok (chk : Ir.Checked P E T v) : (xs : List (Input v)) → (w : Run v) → (k : Nat) →
    Inv P w.state → w.names.Ok → TakenRun T w.state xs →
    ∃ r, xs.foldlM (fun (run, k) x => do pure (← run.input T v (k + 1) x, k + 1)) (w, k) = .ok r
  | [], w, k, _, _, _ => ⟨(w, k), rfl⟩
  | x :: xs, w, k, hinv, hok, ⟨hnf, hrest⟩ => by
    obtain ⟨w', hw, hs, ho⟩ := runInput_ok chk hinv hok (k + 1) x hnf
    have hinv' : Inv P w'.state := hs ▸ step_inv T chk.reach w.state hinv x
    obtain ⟨r, hr⟩ := foldInputs_ok chk xs w' (k + 1) hinv' ho (hs ▸ hrest)
    refine ⟨r, ?_⟩
    rw [List.foldlM_cons]
    dsimp only
    rw [hw]
    exact hr

/-- A run from the initial state whose every step takes place writes a trace: check's facts make every value it writes
have a wire form. -/
theorem traceOf_ok (chk : Ir.Checked P E T v) {xs : List (Input v)} (hnf : TakenRun T (State.init v) xs) :
    ∃ tr, traceOf T v xs = .ok tr := by
  obtain ⟨r, hr⟩ := foldInputs_ok chk xs { state := State.init v } 0 init_inv Names.ok_empty hnf
  unfold traceOf
  rw [hr]
  exact ⟨_, rfl⟩

end

end Tazuna.Trace
