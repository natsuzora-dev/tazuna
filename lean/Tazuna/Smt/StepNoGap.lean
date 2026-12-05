import Tazuna.Smt.Step
import Tazuna.Smt.LayoutCovers

/-! No layout gap in the step: `encodeStep` has a gap only for the spec's reasons in each service's layout built from a
checked spec (`encodeStep_ofService`). Each encoder's lemma takes the types it looks up as `Got` or `Avail` facts and
the codes it applies as `CodeOk`, as `NoGap`'s expression encoder takes `Covers`; `ServiceGot` bundles them, and
`serviceGot_ofService` proves the builder supplies every one: the step's types are listed (`stepTys`, `useTys`),
every function the service keeps is a record of the program's sites (`ServiceV.Reach`), and every
request kind has an external that lists it (`kinds_owner`). -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite} {R : RulesLayout L}

theorem ofSorted_ok {t : Ty} {x : Term (L.sort t)} {h : t.termCoded = true} (ha : Avail L t) :
    CodeOk L P ds H t (Code.ofSorted t x h) :=
  codeOk_ofSorted? Code.ofSorted?_some ha


theorem apply_sound {ps : List Ty} {r : Ty} {f : Code L (.fn ps r)} (hf : CodeOk L P ds H (.fn ps r) f) {xs : Codes L ps}
    (hxs : CodesOk L P ds H ps xs) (hr : Avail L r) : Sound (fun p => CodeOk L P ds H r p.1) (f xs) :=
  hf xs hxs hr

/-- Reading the rules' literal names has a gap only by the limit `dynamicName`. -/
theorem litRules_sound : (raw : List (Term .str × Term .bool)) → Sound (fun _ => True) (litRules raw)
  | [] => trivial
  | (n, b) :: rs => by
    unfold litRules
    refine sound_bind (litRules_sound rs) fun rest _ => ?_
    split
    · trivial
    · split
      · trivial
      · rfl

mutual

theorem ordOf_some (T : List TypeDecl) : (t : Ty) → t.orderable = true → L.Has t → (ordOf? L T t).isSome = true
  | .int, _, _ | .point _, _, _ | .str, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .id, _, h => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (show (L.find? .id).isSome = true from h)
    simp [ordOf?, hx]
  | .tuple ts, ho, h => by
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 h.2
    simp only [ordOf?, hd, Option.bind_some]
    exact ordFields_some T _ ts (by simpa [Ty.orderable] using ho) h.1 0
  | .adt i a [fs], ho, h => by
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 h.2
    simp only [ordOf?, hd, Option.bind_some]
    exact ordFields_some T _ fs (by simpa [Ty.orderable] using ho) h.1.1 0
  | .adt i a [], ho, h => by
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 h.2
    simp [ordOf?, hd]
  | .adt i a (v1 :: v2 :: vs), ho, h => by
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 h.2
    have hv : (v1 :: v2 :: vs).all (·.isEmpty) = true := by simpa [Ty.orderable] using ho
    simp only [ordOf?, hv, ite_true, hd, Option.map_some, Option.isSome_some]
  | .list _, ho, _ | .bag _, ho, _ | .table .., ho, _ | .fn .., ho, _
  | .param _, ho, _ | .dsl .., ho, _ => by simp [Ty.orderable] at ho
theorem ordFields_some (T : List TypeDecl) (d : Nat) : (ts : List Ty) → Ty.orderables ts = true →
    Layout.HasWiths L (Layout.HasDsl L) ts → (j : Nat) → (ordFields? L T d ts j).isSome = true
  | [], _, _, _ => rfl
  | t :: ts, ho, h, j => by
    simp only [Ty.orderables, Bool.and_eq_true] at ho
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (ordOf_some T t ho.1 h.1)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (ordFields_some T d ts ho.2 h.2 (j + 1))
    simp [ordFields?, ha, hb]
end

/-- A request's admission, from an `accepts` code with no gap behind it, has none. -/
theorem encodeAdmit_sound (hL : SortedLayout L) {i c : Ty} {hit : i.termCoded = true} {hct : c.termCoded = true}
    {accepts : Code L (Ty.fn [i] Ty.rules)} (hacc : CodeOk L P ds H _ accepts) (hc : Avail L c) (hi : Avail L i)
    (hr : Got L Ty.rules) (callers : List (Term (L.sort c))) (caller : Term (L.sort c)) (input : Term (L.sort i)) :
    Sound (fun _ => True) (encodeAdmit (c := c) L R hit hct accepts callers caller input) := by
  unfold encodeAdmit
  refine sound_bind (sound_mapM callers fun k _ =>
    eqCode_sound hL _ _ (ofSorted_ok (P := P) (ds := ds) (H := H) hc)) fun _ _ => ?_
  refine sound_bind (apply_sound hacc ⟨ofSorted_ok (P := P) (ds := ds) (H := H) hi, trivial⟩ (avail_of_got hr)) fun _ _ => ?_
  exact sound_bind (litRules_sound _) fun _ _ => trivial

/-- A command's context type the layout lists is available where its fields' types are. -/
theorem avail_commandContext {r i c : Ty} (hr : Avail L r) (hc : Avail L (Ty.origin c)) (hi : Avail L i)
    (C : Found L (Ty.commandContext r c i)) : Avail L (Ty.commandContext r c i) := fun hs => by
  simp only [Ty.commandContext, Ty.sorted, Ty.sortedss, Ty.sorteds, Bool.and_eq_true] at hs
  exact ⟨⟨⟨hr hs.1.1, hc hs.1.2.1, hi hs.1.2.2.1, trivial, trivial, trivial⟩, trivial⟩, Option.isSome_iff_exists.2 ⟨_, C.h⟩⟩

/-- A result type the layout lists is available where its value and error types are. -/
theorem avail_result {a e : Ty} (ha : Avail L a) (he : Avail L e) (R : Found L (Ty.result a e)) :
    Avail L (Ty.result a e) := fun hs => by
  simp only [Ty.result, Ty.sorted, Ty.sortedss, Ty.sorteds, Bool.and_eq_true] at hs
  exact ⟨⟨⟨ha hs.1.1, trivial⟩, ⟨he hs.2.1.1, trivial⟩, trivial⟩, Option.isSome_iff_exists.2 ⟨_, R.h⟩⟩

/-- `Nil` is available where the layout lists it. -/
theorem avail_nil (N : Found L Ty.nil) : Avail L Ty.nil := fun _ =>
  ⟨⟨trivial, trivial⟩, Option.isSome_iff_exists.2 ⟨_, N.h⟩⟩

/-- A query's context type the layout lists is available where its fields' types are. -/
theorem avail_queryContext {r i c : Ty} (hr : Avail L r) (hc : Avail L (Ty.origin c)) (hi : Avail L i)
    (C : Found L (Ty.queryContext r c i)) : Avail L (Ty.queryContext r c i) := fun hs => by
  simp only [Ty.queryContext, Ty.sorted, Ty.sortedss, Ty.sorteds, Bool.and_eq_true] at hs
  exact ⟨⟨⟨hr hs.1.1, hc hs.1.2.1, hi hs.1.2.2.1, trivial, trivial⟩, trivial⟩, Option.isSome_iff_exists.2 ⟨_, C.h⟩⟩

/-- The service's invariants on a records term, from a code with no gap behind it, have none. -/
theorem encodeInvariants_sound {r : Ty} {hrT : r.termCoded = true} {inv : Code L (Ty.fn [r] Ty.rules)}
    (hinv : CodeOk L P ds H _ inv) (hr : Avail L r) (hR : Got L Ty.rules) (records : Term (L.sort r)) :
    Sound (fun _ => True) (encodeInvariants L R hrT inv records) := by
  unfold encodeInvariants
  refine sound_bind (apply_sound hinv ⟨ofSorted_ok (P := P) (ds := ds) (H := H) hr, trivial⟩ (avail_of_got hR)) fun _ _ => ?_
  exact sound_bind (litRules_sound _) fun _ _ => trivial

theorem encodeQuery_sound (hL : SortedLayout L) {c : Ty} {v : ServiceV} (O : Found L (Ty.origin c)) (q : QueryV v.records c)
    (C : Found L (Ty.queryContext v.records c q.input)) (qe : QueryEnv L q)
    (hacc : CodeOk L P ds H _ qe.code.accepts) (hres : CodeOk L P ds H _ qe.code.resolve) (hc : Avail L (Ty.origin c))
    (hi : Avail L q.input) (ho : Avail L q.output) (hr : Got L Ty.rules) (hrec : Avail L v.records)
    (S : SymState L v (shapes v)) (caller : Term (L.sort c)) (input : Term (L.sort q.input)) {hq : q.input.termCoded = true ∧ q.output.termCoded = true} :
    Sound (fun _ => True) (encodeQuery L R O q C hq qe S caller input) := by
  unfold encodeQuery
  refine sound_bind (encodeAdmit_sound hL hacc hc hi hr _ _ _) fun _ _ => ?_
  refine sound_bind (apply_sound hres ⟨ofSorted_ok (P := P) (ds := ds) (H := H) (avail_queryContext hrec hc hi C), trivial⟩ ho)
    fun _ _ => ?_
  exact trivial

end


section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite} {r e : Ty} {R : RulesLayout L}

/-- The types a machine's step looks up are in the layout. -/
structure MachineGot (L : Layout) (m : MachineV r e) : Prop where
  table : Got L m.table
  context : Avail L (Ty.machineContext r m.key m.state)
  tctx : Avail L (Ty.timerContext r m.key m.state)
  next : Got L (Ty.next m.state)
  timer : Got L (Ty.option (Ty.timer m.state))
  bag : Got L (.bag m.key)
  orderable : m.key.orderable = true
  slots : ∀ x y, L.find? (.bag m.key) = some x → L.find? m.table = some y → x.2 ≤ y.2
  records : Avail L r
  event : Avail L e
  effect : Got L (.list (.dsl .effect [e]))
  rules : Got L Ty.rules
  keyTuple : Got L (.tuple [m.key])

/-- A machine's kept functions have codes with no gap behind them. -/
structure MachineCodes (L : Layout) (P : List AnySite) (ds : List (String × ExternalDeclaredV)) (H : List HandleSite)
    (m : MachineV r e) : Prop where
  instances : Sound (fun p => CodeOk L P ds H _ p.1) (m.instances.code L)
  on : Sound (fun p => CodeOk L P ds H _ p.1) (m.on.code L)
  timer : Sound (fun p => CodeOk L P ds H _ p.1) (m.timerCode L)
  effect : Sound (fun p => CodeOk L P ds H _ p.1) (m.effect.code L)
  invariants : Sound (fun p => CodeOk L P ds H _ p.1) (m.invariants.code L)

theorem has_find {i : Nat} {a : List Ty} {vs : List (List Ty)} (h : L.Has (.adt i a vs)) :
    (L.find? (.adt i a vs)).isSome = true := h.2

theorem has_find_tuple {ts : List Ty} (h : L.Has (.tuple ts)) : (L.find? (.tuple ts)).isSome = true := h.2

namespace MachineGot
variable {m : MachineV r e} (h : MachineGot L m)
include h

theorem key : Got L m.key := (got_table h.table).1
theorem entry : Got L m.state := (got_table h.table).2.1
theorem timerOne : Got L (Ty.timer m.state) := got_adt h.timer ⟨0, by simp⟩ _ (by simp)
theorem table_find : (L.find? m.table).isSome = true ∧ (L.find? (.tuple [Ty.bool, m.key, m.state])).isSome = true :=
  ⟨(got_table h.table).2.2.1, (got_table h.table).2.2.2⟩

/-- A machine whose step's types are in the layout has its environment there. -/
theorem env (hL : SortedLayout L) (hk : m.key.termCoded = true) : ∃ me, MachineEnv.of L m hk = .ok me := by
  obtain ⟨⟨dd, n, dt⟩, hT⟩ : ∃ x, collD L m.table [m.key, m.state] = .ok x := collD_of_has_table h.table.1
  obtain ⟨⟨dn, nn⟩, hn⟩ : ∃ x, L.find? (Ty.next m.state) = some x := Option.isSome_iff_exists.1 (has_find h.next.1)
  obtain ⟨⟨db, nb⟩, hbf⟩ := Option.isSome_iff_exists.1 h.bag.1.2.2
  obtain ⟨⟨dtb, mb⟩, hbt⟩ := Option.isSome_iff_exists.1 h.bag.1.2.1
  have hb : collD L (.bag m.key) [m.key] = .ok (db, nb, dtb) := by simp [collD, Layout.coll?_of hbf hbt, need]
  obtain ⟨sd, hsd⟩ := Option.isSome_iff_exists.1 (defaultT_isSome hL h.entry.1 h.entry.2)
  obtain ⟨kd, hkd⟩ := Option.isSome_iff_exists.1 (defaultT_isSome hL h.key.1 h.key.2)
  obtain ⟨⟨dto, nto⟩, hto⟩ : ∃ x, L.find? (Ty.option (Ty.timer m.state)) = some x :=
    Option.isSome_iff_exists.1 (has_find h.timer.1)
  obtain ⟨⟨dtm, ntm⟩, htm⟩ : ∃ x, L.find? (Ty.timer m.state) = some x :=
    Option.isSome_iff_exists.1 (has_find h.timerOne.1)
  obtain ⟨⟨dk, nk⟩, hk⟩ := Option.isSome_iff_exists.1 (has_find_tuple h.keyTuple.1)
  obtain ⟨⟨dL, nL, dtL⟩, hLc⟩ := collD_of_has_list h.effect.1
  have hsl : nb ≤ n := h.slots _ _ hbf (collD_ok hT).1
  simp only [MachineEnv.of, FoundColl.of_eq hT, Found.of_eq hn, FoundColl.of_eq hb, FoundDefault.of_eq hsd,
    FoundDefault.of_eq hkd, Found.of_eq hto, Found.of_eq htm, Found.of_eq hk, FoundColl.of_eq hLc,
    bind, Except.bind, dite_eq_left_of_eq_true (eq_true hsl)]
  exact ⟨_, rfl⟩

end MachineGot

theorem collD_table_sound (hL : SortedLayout L) {m : MachineV r e} (h : MachineGot L m) :
    Sound (fun x => L.find? m.table = some (x.1, x.2.1)) (collD L m.table [m.key, m.state]) :=
  sound_mono (collD_sound hL (avail_of_got h.table) fun _ => h.table_find) fun _ hx => hx.1

theorem instContextT_sound {m : MachineV r e} (h : MachineGot L m) (key : Term (L.sort m.key)) (state : Term (L.sort m.state)) (records : Term (L.sort r)) (now : Term .int) :
    Sound (fun _ => True) (instContextT L m key state records now) :=
  ctorOf_sound h.context _ _

theorem ordKey_sound (T : List TypeDecl) {m : MachineV r e} (h : MachineGot L m) :
    Sound (fun _ => True) (need (lacks m.key) (ordOf? L T m.key)) := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (ordOf_some T m.key h.orderable h.key.1)
  rw [hz]; trivial

theorem encodeInstInvariants_sound (T : List TypeDecl) {m : MachineV r e}
    (h : MachineGot L m) (me : MachineEnv L m) {inv : Code L (Ty.fn [Ty.machineContext r m.key m.state] Ty.rules)}
    (hinv : CodeOk L P ds H _ inv) (tbl : Term (L.sort m.table)) (records : Term (L.sort r)) (now : Term .int) :
    Sound (fun _ => True) (encodeInstInvariants L T R m me inv tbl records now) := by
  unfold encodeInstInvariants
  refine sound_bind (sound_mapM _ fun ⟨f, key, entry⟩ _ => ?_) fun _ _ =>
    sound_bind (ordKey_sound T h) fun _ _ => trivial
  simp only [instCheckAt]
  refine sound_bind (instContextT_sound h _ _ _ _) fun _ _ => ?_
  refine sound_bind (apply_sound hinv ⟨h.context, trivial⟩ (avail_of_got h.rules)) fun _ _ => ?_
  exact sound_bind (litRules_sound _) fun _ _ => trivial

theorem reactCode_sound {m : MachineV r e} (hc : MachineCodes L P ds H m) :
    Sound (fun p => CodeOk L P ds H _ p.1.instances ∧ CodeOk L P ds H _ p.1.on ∧
      CodeOk L P ds H _ p.1.effect) (ReactCode.of L m) := by
  unfold ReactCode.of
  exact sound_bind hc.instances fun _ h1 => sound_bind hc.on fun _ h2 =>
    sound_bind hc.effect fun _ h4 => ⟨h1, h2, h4⟩

theorem firstSlots_sound (hL : SortedLayout L) {t : Ty} (ht : Avail L t) (htc : t.termCoded = true) :
    (prev S : List (Slot [L.sort t])) → Sound (fun _ => True) (firstSlots L t htc prev S)
  | _, [] => trivial
  | prev, (f, x, ()) :: rest => by
    simp only [firstSlots]
    refine sound_bind (sound_mapM prev fun ⟨f', x', _⟩ _ => ?_) fun _ _ =>
      sound_bind (firstSlots_sound hL ht htc _ rest) fun _ _ => trivial
    exact sound_bind (eqCode_sound hL _ _ (ofSorted_ok (P := []) (ds := []) (H := []) ht))
      fun _ _ => trivial

theorem reactAt_sound (hL : SortedLayout L) {m : MachineV r e} (h : MachineGot L m) {rc : ReactCode L m}
    (hon : CodeOk L P ds H _ rc.on) (hfx : CodeOk L P ds H _ rc.effect)
    (N : Found L (Ty.next m.state)) (So : List (InstanceSlot L m)) (init dflt : Term (L.sort m.state))
    (nilT : Term (L.sort (.list (.dsl .effect [e])))) (records : Term (L.sort r)) (now : Term .int) (evc : Code L e)
    (hevc : CodeOk L P ds H e evc) (x : Slot [L.sort m.key] × Term .bool) {hk : m.key.termCoded = true} :
    Sound (fun _ => True) (reactAt L m hk rc N So init dflt nilT records now evc x) := by
  obtain ⟨⟨f, key, ⟨⟩⟩, first⟩ := x
  simp only [reactAt]
  refine sound_bind (sound_mapM So fun ⟨g, key, entry⟩ _ => ?_) fun _ _ => ?_
  · simp only [hitAt]
    exact sound_bind (eqCode_sound hL _ _
      (ofSorted_ok (P := P) (ds := ds) (H := H) (avail_of_got h.key))) fun _ _ => trivial
  refine sound_bind (instContextT_sound h _ _ _ _) fun _ _ => ?_
  refine sound_bind (apply_sound hon ⟨h.context, hevc, trivial⟩ (avail_of_got h.next)) fun _ _ => ?_
  refine sound_bind (instContextT_sound h _ _ _ _) fun _ _ => ?_
  refine sound_bind (apply_sound hfx ⟨h.context, trivial⟩ (avail_of_got h.effect)) fun _ _ => ?_
  exact trivial

theorem encodeReact_sound (hL : SortedLayout L) {m : MachineV r e} (h : MachineGot L m) (me : MachineEnv L m)
    {rc : ReactCode L m} (hin : CodeOk L P ds H _ rc.instances) (hon : CodeOk L P ds H _ rc.on)
    (hfx : CodeOk L P ds H _ rc.effect) (tbl : Term (L.sort m.table)) (records : Term (L.sort r)) (now : Term .int) (ev : Term (L.sort e)) {hrT : r.termCoded = true}
    {heT : e.termCoded = true} :
    Sound (fun _ => True) (encodeReact L hrT heT m me rc tbl records now ev) := by
  unfold encodeReact
  refine sound_bind (listOf_sound hL [] (avail_of_got h.effect)) fun _ _ => ?_
  refine sound_bind (apply_sound hin ⟨ofSorted_ok (P := P) (ds := ds) (H := H) h.records, trivial⟩ (avail_of_got h.bag)) fun _ _ => ?_
  refine sound_bind sound_need_unencodable fun _ _ => ?_
  refine sound_bind (firstSlots_sound hL (avail_of_got h.key) me.key _ _) fun _ _ => ?_
  exact sound_bind (sound_mapM _ fun x _ => reactAt_sound hL h hon hfx _ _ _ _ _ _ _ _ (ofSorted_ok (P := P) (ds := ds) (H := H) h.event) x) fun _ _ => trivial

theorem encodeMachine_sound (hL : SortedLayout L) {m : MachineV r e} (h : MachineGot L m) (me : MachineEnv L m)
    (hc : MachineCodes L P ds H m) (tbl : Term (L.sort m.table)) (records : Term (L.sort r)) (now : Term .int) (ev : Term (L.sort e)) {hrT : r.termCoded = true} {heT : e.termCoded = true} :
    Sound (fun _ => True) (encodeMachine L hrT heT m me tbl records now ev) := by
  unfold encodeMachine
  exact sound_bind (reactCode_sound hc) fun _ ⟨h1, h2, h4⟩ =>
    sound_bind (encodeReact_sound hL h me h1 h2 h4 _ _ _ _) fun _ _ => trivial

theorem encodeMachines_sound (hL : SortedLayout L) {hrT : r.termCoded = true} {heT : e.termCoded = true} :
    (ms : List (MachineV r e)) → (∀ m ∈ ms, MachineGot L m ∧ MachineCodes L P ds H m) →
    (mes : PerMachine (MachineEnv L) ms) → (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (records : Term (L.sort r)) → (now : Term .int) → (ev : Term (L.sort e)) →
    Sound (fun _ => True) (encodeMachines L hrT heT ms mes xs records now ev)
  | [], _, .nil, .nil, _, _, _ => trivial
  | m :: ms, h, .cons me mes, .cons x xs, records, now, ev => by
    simp only [encodeMachines]
    have hm := h m (by simp)
    exact sound_bind (encodeMachine_sound hL hm.1 me hm.2 _ _ _ _) fun _ _ =>
      sound_bind (encodeMachines_sound hL ms (fun m' hm' => h m' (by simp [hm'])) mes xs _ _ _) fun _ _ => trivial

theorem encodeInstChecks_sound (T : List TypeDecl) :
    (ms : List (MachineV r e)) → (∀ m ∈ ms, MachineGot L m ∧ MachineCodes L P ds H m) →
    (mes : PerMachine (MachineEnv L) ms) → (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (records : Term (L.sort r)) → (now : Term .int) →
    Sound (fun _ => True) (encodeInstChecks L T R ms mes xs records now)
  | [], _, .nil, .nil, _, _ => trivial
  | m :: ms, h, .cons me mes, .cons x xs, records, now => by
    simp only [encodeInstChecks]
    have hm := h m (by simp)
    exact sound_bind hm.2.invariants fun _ hinv =>
      sound_bind (encodeInstInvariants_sound T hm.1 me hinv _ _ _) fun _ _ =>
      sound_bind (encodeInstChecks_sound T ms (fun m' hm' => h m' (by simp [hm'])) mes xs _ _) fun _ _ => trivial

end


section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite} {r e : Ty}

/-- Every request kind of the layout of the event type `e` has an external in `ds`. -/
def OwnersOk (L : Layout) (e : Ty) (ds : List (String × ExternalDeclaredV)) : Prop :=
  ∀ key ∈ L.effectsOf e, ∃ x, key.owner ds = some x

theorem shapeIdxs_sound {shs : List (PendingShape e)} {snd : (ks : List Ty) × RequesterShape ks}
    (h : OwnersOk L e ds) : Sound (fun _ => True) (shapeIdxs shs ds snd (L.effectsOf e)) := by
  unfold shapeIdxs
  refine sound_mapM _ fun key hk => ?_
  obtain ⟨x, hx⟩ := h key hk
  exact sound_bind_ok (need_ok.2 hx) trivial

theorem encodeStarts_sound (hL : SortedLayout L) (T : List TypeDecl) {shs : List (PendingShape e)}
    (senv : StepEnv L shs) :
    (ms : List (MachineV r e)) →
    (∀ m ∈ ms, MachineGot L m ∧ OwnersOk L e ds) → (mes : PerMachine (MachineEnv L) ms) →
    (sts : PerMachine (fun m => List (StartSlot L m)) ms) → (n q : Term .int) →
    Sound (fun _ => True) (encodeStarts L T shs ds senv ms mes sts n q)
  | [], _, .nil, .nil, _, _ => trivial
  | m :: ms, h, .cons me mes, .cons st sts, n, q => by
    have hm := h m (by simp)
    simp only [encodeStarts]
    refine sound_bind (shapeIdxs_sound hm.2) fun _ _ => ?_
    refine sound_bind (ordKey_sound T hm.1) fun _ _ => ?_
    exact sound_bind (encodeStarts_sound hL T senv ms (fun m' hm' => h m' (by simp [hm'])) mes sts _ _) fun _ _ =>
      trivial

theorem encodePending_sound (hL : SortedLayout L) {shs : List (PendingShape e)} (ht : Got L (pendingTable shs))
    (pending : Term (L.sort (pendingTable shs))) (news : List (PendingSlot L shs)) : Sound (fun _ => True) (encodePending L shs pending news) := by
  unfold encodePending
  exact sound_bind (collD_sound hL (avail_of_got ht) fun g => ⟨g.2.2.2, g.2.2.1⟩) fun _ _ => trivial

/-- The types and codes a reaction's step needs. -/
structure ReactionOk (L : Layout) (P : List AnySite) (ds : List (String × ExternalDeclaredV)) (H : List HandleSite)
    (shs : List (PendingShape e)) (ds' : List (String × ExternalDeclaredV)) (x : ReactionV r e) : Prop where
  code : Sound (fun p => CodeOk L P ds H _ p.1) (x.react.code L)
  shapes : OwnersOk L e ds'
  context : Avail L (Ty.reactionContext r)
  effects : Got L (.list (.dsl .effect [e]))

theorem reactionSlots_sound {shs : List (PendingShape e)} {ds' : List (String × ExternalDeclaredV)}
    (senv : StepEnv L shs) (nl dt dU : Nat) {cx : Code L (Ty.reactionContext r)} {evc : Code L e}
    (hcx : CodeOk L P ds H _ cx) (hevc : CodeOk L P ds H e evc) :
    (xs : List (ReactionV r e)) → (∀ x ∈ xs, ReactionOk L P ds H shs ds' x) → (n q : Term .int) →
    Sound (fun _ => True) (reactionSlots L shs ds' senv nl dt dU cx evc xs n q)
  | [], _, _, _ => trivial
  | x :: xs, h, n, q => by
    have hx := h x (by simp)
    simp only [reactionSlots]
    refine sound_bind hx.code fun _ hrc => ?_
    refine sound_bind (apply_sound hrc ⟨hcx, hevc, trivial⟩ (avail_of_got hx.effects)) fun _ _ => ?_
    refine sound_bind (shapeIdxs_sound hx.shapes) fun _ _ => ?_
    exact sound_bind (reactionSlots_sound senv nl dt dU hcx hevc xs (fun y hy => h y (by simp [hy])) _ _)
      fun _ _ => trivial

theorem encodeReactions_sound (hL : SortedLayout L) {shs : List (PendingShape e)} {ds' : List (String × ExternalDeclaredV)}
    (senv : StepEnv L shs) (hev : Avail L e) (hu : Got L (.tuple [])) {heT : e.termCoded = true} :
    (xs : List (ReactionV r e)) → (∀ x ∈ xs, ReactionOk L P ds H shs ds' x) → (records : Term (L.sort r)) → (now : Term .int) → (ev : Term (L.sort e)) → (n : Term .int) →
    (q : Term .int) →
    Sound (fun _ => True) (encodeReactions L shs ds' senv heT xs records now ev n q)
  | [], _, _, _, _, _, _ => trivial
  | x :: xs, h, records, now, ev, n, q => by
    have hx := h x (by simp)
    simp only [encodeReactions]
    refine sound_bind (ctorOf_sound hx.context _ _) fun _ _ => ?_
    refine sound_bind (collD_sound hL (avail_of_got hx.effects) fun g => ⟨g.2.2, g.2.1⟩) fun _ _ => ?_
    refine sound_bind (findE_sound hL (avail_of_got hu) has_find_tuple) fun _ _ => ?_
    exact reactionSlots_sound senv _ _ _ (ofSorted_ok (P := P) (ds := ds) (H := H) hx.context) (ofSorted_ok (P := P) (ds := ds) (H := H) hev) (x :: xs) h _ _

end


section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite} {v : ServiceV}
  {live : Option (List SiteId)}

/-- The types and codes a command's step needs. -/
structure CommandOk (L : Layout) (P : List AnySite) (ds : List (String × ExternalDeclaredV)) (H : List HandleSite)
    (v : ServiceV) (x : CommandV v.records v.event v.caller) : Prop where
  accepts : Sound (fun p => CodeOk L P ds H _ p.1) (x.accepts.code L)
  decide : Sound (fun p => CodeOk L P ds H _ p.1) (x.decide.code L)
  ensures : Sound (fun p => CodeOk L P ds H _ p.1) (x.ensures.code L)
  input : Avail L x.input
  rejection : Avail L x.rejection

/-- The types and codes a query's step needs. -/
structure QueryOk (L : Layout) (P : List AnySite) (ds : List (String × ExternalDeclaredV)) (H : List HandleSite)
    (v : ServiceV) (q : QueryV v.records v.caller) : Prop where
  accepts : Sound (fun p => CodeOk L P ds H _ p.1) (q.accepts.code L)
  resolve : Sound (fun p => CodeOk L P ds H _ p.1) (q.resolve.code L)
  input : Avail L q.input
  output : Avail L q.output

/-- What an own kind's internal step needs: its command's or query's, the captured values' tuple, and its site. -/
def OwnOk (L : Layout) (P : List AnySite) (ds : List (String × ExternalDeclaredV)) (H : List HandleSite) (v : ServiceV)
    (key : OwnKey) : Prop :=
  match ownShape v P key with
  | some (.command x _ Γ site _) => CommandOk L P ds H v x ∧ Got L (.tuple Γ) ∧ SiteCodeOk L P ds H site.any
  | some (.query x _ Γ site _) => QueryOk L P ds H v x ∧ Got L (.tuple Γ) ∧ SiteCodeOk L P ds H site.any
  | some (.unreached _) => True
  | none => False

/-- Everything a step of the service looks up is in the layout, and every code it applies has no gap behind it. -/
structure ServiceGot (L : Layout) (P : List AnySite) (ds : List (String × ExternalDeclaredV)) (H : List HandleSite)
    (v : ServiceV) (shs : List (PendingShape v.event)) : Prop where
  sorted : SortedLayout L
  records : Got L v.records
  event : Got L v.event
  caller : Got L v.caller
  origin : Got L (Ty.origin v.caller)
  rules : Got L Ty.rules
  events : Got L (.list v.event)
  unit : Got L (.tuple [])
  table : Got L (pendingTable shs)
  apply : Sound (fun p => CodeOk L P ds H _ p.1) (v.apply.code L)
  applyContext : Avail L (Ty.applyContext v.records)
  invariants : Sound (fun p => CodeOk L P ds H _ p.1) (v.invariants.code L)
  machines : ∀ m ∈ v.machines, (MachineGot L m ∧ MachineCodes L P ds H m) ∧ OwnersOk L v.event v.declared
  reactions : ∀ x ∈ v.reactions, ReactionOk L P ds H shs v.declared x
  commands : ∀ x ∈ v.commands, CommandOk L P ds H v x
  queries : ∀ q ∈ v.queries, QueryOk L P ds H v q
  subscriptions : ∀ i : Fin v.subscriptions.length, Avail L (v.subscriptions.get i).event ∧
    Sound (fun p => CodeOk L P ds H _ p.1) ((v.subscriptions.get i).wrap.code L)
  owns : ∀ key ∈ L.ownsOf v.event, OwnOk L P ds H v key

theorem encodeEvents_sound {shs : List (PendingShape v.event)} (h : ServiceGot L P ds H v shs) (T : List TypeDecl)
    (senv : ServiceEnv L v shs) {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} (happ : CodeOk L P ds H _ apply)
    (now : Term .int) : (S : List (Slot [L.sort v.event])) → (records : Term (L.sort v.records)) → (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) →
    (n q : Term .int) → Sound (fun _ => True) (encodeEvents L T v shs senv apply now S records xs n q)
  | [], _, _, _, _ => trivial
  | (f, ys) :: S, records, xs, n, q => by
    have hL := h.sorted
    simp only [encodeEvents]
    refine sound_bind (ctorOf_sound h.applyContext _ _) fun _ _ => ?_
    refine sound_bind (apply_sound happ ⟨ofSorted_ok (P := P) (ds := ds) (H := H) h.applyContext, (ofSorted_ok (P := P) (ds := ds) (H := H) (avail_of_got h.event)), trivial⟩ (avail_of_got h.records)) fun _ _ => ?_
    refine sound_bind (encodeMachines_sound hL _ (fun m hm => (h.machines m hm).1) senv.machines _ _ _ _)
      fun _ _ => ?_
    refine sound_bind (encodeStarts_sound hL T senv.toStepEnv _
      (fun m hm => ⟨(h.machines m hm).1.1, (h.machines m hm).2⟩) senv.machines _ _ _) fun _ _ => ?_
    refine sound_bind (encodeReactions_sound hL senv.toStepEnv (avail_of_got h.event) h.unit _ h.reactions _ _ _ _ _) fun _ _ => ?_
    exact sound_bind (encodeEvents_sound h T senv happ now S _ _ _ _) fun _ _ => trivial

theorem commandCode_sound {x : CommandV v.records v.event v.caller} (hx : CommandOk L P ds H v x) :
    Sound (fun p => CodeOk L P ds H _ p.1.accepts ∧ CodeOk L P ds H _ p.1.decide ∧
      CodeOk L P ds H _ p.1.ensures) (CommandCode.of L x) := by
  unfold CommandCode.of
  exact sound_bind hx.accepts fun _ h1 => sound_bind hx.decide fun _ h2 => sound_bind hx.ensures fun _ h3 =>
    ⟨h1, h2, h3⟩

theorem queryCode_sound {q : QueryV v.records v.caller} (hq : QueryOk L P ds H v q) :
    Sound (fun p => CodeOk L P ds H _ p.1.accepts ∧ CodeOk L P ds H _ p.1.resolve) (QueryCode.of L q) := by
  unfold QueryCode.of
  exact sound_bind hq.accepts fun _ h1 => sound_bind hq.resolve fun _ h2 => ⟨h1, h2⟩

theorem encodeDecide_sound {shs : List (PendingShape v.event)} (h : ServiceGot L P ds H v shs) (T : List TypeDecl)
    (senv : ServiceEnv L v shs) {x : CommandV v.records v.event v.caller} (hm : x ∈ v.commands)
    (hx : CommandOk L P ds H v x)
    {cc : CommandCode L x} (hdec : CodeOk L P ds H _ cc.decide) (hens : CodeOk L P ds H _ cc.ensures)
    {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} (happ : CodeOk L P ds H _ apply)
    {ctx : Code L (Ty.commandContext v.records v.caller x.input)} (hctx : CodeOk L P ds H _ ctx) (records : Term (L.sort v.records)) (now : Term .int)
    (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) (n q : Term .int) :
    Sound (fun _ => True) (encodeDecide L T v shs senv x hm cc apply ctx now records xs n q) := by
  unfold encodeDecide
  refine sound_bind (apply_sound hdec ⟨hctx, trivial⟩
    (avail_result (avail_of_got h.events) hx.rejection (senv.commandResults x hm))) fun _ _ => ?_
  refine sound_bind (encodeEvents_sound h T senv happ _ _ _ _ _ _) fun _ _ => ?_
  refine sound_bind (apply_sound hens ⟨hctx, (ofSorted_ok (P := P) (ds := ds) (H := H) (avail_of_got h.records)), trivial⟩ (avail_of_got h.rules)) fun _ _ => ?_
  exact sound_bind (litRules_sound _) fun _ _ => trivial

end


section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite} {v : ServiceV}
  {live : Option (List SiteId)}

theorem tupleCodes_ok (d : Nat) (x : Term (.dt d)) : (Γ : List Ty) → (hd : Ty.isDatas Γ = true) → (hf : Ty.holdsFns Γ = false) →
    (i : Nat) → (∀ u ∈ Γ, Avail L u) → CodesOk L P ds H Γ (tupleCodes d Γ hd hf x i)
  | [], _, _, _, _ => trivial
  | t :: Γ, hd, hf, i, ha =>
    ⟨codeOk_ofSorted? Code.ofSorted?_some (ha t (by simp)),
      tupleCodes_ok d x Γ (isDatas_cons hd).2 (holdsFns_cons hf).2 (i + 1) fun u hu => ha u (by simp [hu])⟩

/-- The codes of a site's captured values read from a tuple field have no gap behind them, given the tuple's type. -/
theorem capturedCodes_ok {Γ : List Ty} (hg : Got L (.tuple Γ)) (d : Nat) (hd : Ty.isDatas Γ = true)
    (hf : Ty.holdsFns Γ = false) (x : Term (.dt d)) : CodesOk L P ds H Γ (tupleCodes d Γ hd hf x 0) :=
  tupleCodes_ok d x Γ hd hf 0 fun u hu => avail_of_got (got_tuple hg u hu)

theorem encodeOnAnswer_sound {e t : Ty} (he : Got L (.list e)) (EL : FoundColl L (.list e) [e]) {Γ : List Ty}
    (site : DataSite Γ (Ty.fn [t] (.list e))) (hs : SiteCodeOk L P ds H site.any) {σ : Codes L Γ}
    (hσ : CodesOk L P ds H Γ σ) {ac : Code L t} (hac : CodeOk L P ds H t ac) :
    Sound (fun _ => True) (encodeOnAnswer L EL site σ ac) := by
  unfold encodeOnAnswer
  refine sound_bind (hs σ hσ) fun _ hoa => ?_
  refine sound_bind (apply_sound hoa ⟨hac, trivial⟩ (avail_of_got he)) fun _ _ => ?_
  exact trivial

theorem encodeOwnCommand_sound {shs : List (PendingShape v.event)} (h : ServiceGot L P ds H v shs) (T : List TypeDecl)
    (senv : ServiceEnv L v shs) {x : CommandV v.records v.event v.caller} (hx : CommandOk L P ds H v x)
    {cc : CommandCode L x} (hacc : CodeOk L P ds H _ cc.accepts) (hdec : CodeOk L P ds H _ cc.decide)
    (hens : CodeOk L P ds H _ cc.ensures) {Γ : List Ty}
    (site : DataSite Γ (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))) (hs : SiteCodeOk L P ds H site.any)
    (N : Found L Ty.nil) (R : Found L (Ty.result Ty.nil x.rejection)) {σ : Codes L Γ} (hσ : CodesOk L P ds H Γ σ) {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)}
    (happ : CodeOk L P ds H _ apply) (callers : List (Term (L.sort (Ty.origin v.caller)))) (records : Term (L.sort v.records)) (now : Term .int) (fresh n q : Term .int) (caller : Term (L.sort (Ty.origin v.caller))) (input : Term (L.sort x.input))
    (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) (hm : x ∈ v.commands) :
    Sound (fun _ => True)
      (encodeOwnCommand L T v shs senv x hm cc N R site σ apply callers records now fresh n q caller input xs) := by
  have hL := h.sorted
  unfold encodeOwnCommand
  refine sound_bind (encodeAdmit_sound hL hacc (avail_of_got h.origin) hx.input h.rules _ _ _) fun _ _ => ?_
  refine sound_bind (encodeDecide_sound h T senv hm hx hdec hens happ (ofSorted_ok (P := P) (ds := ds) (H := H)
    (avail_commandContext (avail_of_got h.records) (avail_of_got h.origin) hx.input (senv.commandContexts x hm)))
    _ _ _ _ _) fun _ _ => ?_
  refine sound_bind (encodeOnAnswer_sound h.events senv.events site hs hσ (ofSorted_ok (P := P) (ds := ds) (H := H)
    (avail_result (avail_nil N) hx.rejection R))) fun _ _ => ?_
  exact sound_bind (encodeEvents_sound h T senv happ _ _ _ _ _ _) fun _ _ => trivial

theorem encodeOwnQuery_sound {shs : List (PendingShape v.event)} (h : ServiceGot L P ds H v shs) (T : List TypeDecl)
    (senv : ServiceEnv L v shs) {x : QueryV v.records v.caller} (hx : QueryOk L P ds H v x)
    {qc : QueryCode L x} (hacc : CodeOk L P ds H _ qc.accepts) (hres : CodeOk L P ds H _ qc.resolve) {Γ : List Ty}
    (site : DataSite Γ (Ty.fn [x.output] (.list v.event))) (hs : SiteCodeOk L P ds H site.any)
    {σ : Codes L Γ} (hσ : CodesOk L P ds H Γ σ) {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)}
    (happ : CodeOk L P ds H _ apply) (callers : List (Term (L.sort (Ty.origin v.caller)))) (records : Term (L.sort v.records)) (now : Term .int) (n q : Term .int) (caller : Term (L.sort (Ty.origin v.caller))) (input : Term (L.sort x.input))
    (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) (hm : x ∈ v.queries) :
    Sound (fun _ => True)
      (encodeOwnQuery L T v shs senv x hm qc site σ apply callers records now n q caller input xs) := by
  have hL := h.sorted
  unfold encodeOwnQuery
  refine sound_bind (encodeAdmit_sound hL hacc (avail_of_got h.origin) hx.input h.rules _ _ _) fun _ _ => ?_
  refine sound_bind (apply_sound hres ⟨ofSorted_ok (P := P) (ds := ds) (H := H)
    (avail_queryContext (avail_of_got h.records) (avail_of_got h.origin) hx.input (senv.queryContexts x hm)), trivial⟩ hx.output)
    fun _ hout => ?_
  refine sound_bind (encodeOnAnswer_sound h.events senv.events site hs hσ hout) fun _ _ => ?_
  exact sound_bind (encodeEvents_sound h T senv happ _ _ _ _ _ _) fun _ _ => trivial

theorem encodeOwnKind_sound {shs : List (PendingShape v.event)} (h : ServiceGot L P ds H v shs) (T : List TypeDecl)
    (senv : ServiceEnv L v shs) (nR : Nat) {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)}
    (happ : CodeOk L P ds H _ apply) (records : Term (L.sort v.records)) (now : Term .int) (fresh n q : Term .int) (eff : Term (.dt senv.dE)) (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines)
    (j : Nat) {key : OwnKey} (hk : key ∈ L.ownsOf v.event) :
    Sound (fun _ => True) (encodeOwnKind L T P v shs senv nR apply records now fresh n q eff xs j key hk) := by
  have hL := h.sorted
  have ho := h.owns key hk
  unfold OwnOk at ho
  unfold encodeOwnKind
  cases hsh : ownShape v P key with
  | none => rw [hsh] at ho; exact ho.elim
  | some sh =>
  rw [hsh] at ho
  refine sound_bind_ok rfl ?_
  cases sh with
  | unreached _ => trivial
  | command x hm Γ site _ =>
    obtain ⟨hx, hg, hs⟩ := ho
    refine sound_bind (commandCode_sound hx) fun _ ⟨h1, h2, h3⟩ => ?_
    refine sound_bind sound_need_unencodable fun _ _ => ?_
    exact sound_bind (encodeOwnCommand_sound h T senv hx h1 h2 h3 site hs _ _ (capturedCodes_ok hg _ _ _ _) happ
      _ _ _ _ _ _ _ _ _ hm)
      fun _ _ => trivial
  | query x hm Γ site _ =>
    obtain ⟨hx, hg, hs⟩ := ho
    refine sound_bind (queryCode_sound hx) fun _ ⟨h1, h2⟩ => ?_
    refine sound_bind sound_need_unencodable fun _ _ => ?_
    exact sound_bind (encodeOwnQuery_sound h T senv hx h1 h2 site hs (capturedCodes_ok hg _ _ _ _) happ _ _ _ _ _ _ _ _ hm)
      fun _ _ => trivial

theorem ownCodesT_sound {shs : List (PendingShape v.event)} (h : ServiceGot L P ds H v shs) {key : OwnKey}
    (hk : key ∈ L.ownsOf v.event) : Sound (fun _ => True) (ownCodesT L P v key) := by
  have ho := h.owns key hk
  unfold OwnOk at ho
  unfold ownCodesT
  cases hsh : ownShape v P key with
  | none => rw [hsh] at ho; exact ho.elim
  | some sh =>
  rw [hsh] at ho
  refine sound_bind_ok rfl ?_
  cases sh with
  | unreached _ => trivial
  | command x _ Γ site _ => exact sound_bind (commandCode_sound ho.1) fun _ _ => trivial
  | query x _ Γ site _ => exact sound_bind (queryCode_sound ho.1) fun _ _ => trivial

theorem sitesT_sound {shs : List (PendingShape v.event)} (h : ServiceGot L P ds H v shs) :
    Sound (fun _ => True) (sitesT L P v) := by
  unfold sitesT
  split
  · trivial
  · exact sound_bind (sound_mapM _ fun _ hk => ownCodesT_sound h hk) fun _ _ => trivial

theorem encodeOwnStep_sound {shs : List (PendingShape v.event)} (h : ServiceGot L P ds H v shs) (T : List TypeDecl)
    (senv : ServiceEnv L v shs) {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} (happ : CodeOk L P ds H _ apply)
    (records : Term (L.sort v.records)) (now : Term .int) (fresh n q : Term .int) (eff : Term (L.sort (.dsl .effect [v.event]))) (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) :
    Sound (fun _ => True) (encodeOwnStep L T P live v shs senv apply records now fresh n q eff xs) := by
  unfold encodeOwnStep
  refine sound_bind (sound_mapM _ fun k _ => ?_) fun _ _ => trivial
  exact sound_bind (encodeOwnKind_sound h T senv _ happ _ _ _ _ _ _ _ _ (List.getElem_mem k.2)) fun _ _ => trivial

end


section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite} {v : ServiceV}
  {live : Option (List SiteId)}

theorem encodeSettle_sound {shs : List (PendingShape v.event)} (h : ServiceGot L P ds H v shs) (T : List TypeDecl)
    (senv : ServiceEnv L v shs) {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} (happ : CodeOk L P ds H _ apply)
    (dflt : Term (L.sort (.dsl .effect [v.event]))) (now : Term .int) : (fuel k : Nat) → (S : List (OwnSlot L v.event)) → (t : StepTerms L v shs) →
    Sound (fun _ => True) (encodeSettle L T P live v shs senv apply dflt now fuel k S t)
  | 0, _, _, _ => trivial
  | f + 1, k, S, t => by
    simp only [encodeSettle]
    exact sound_bind (encodeOwnStep_sound h T senv happ _ _ _ _ _ _ _) fun _ _ =>
      sound_bind (encodeSettle_sound h T senv happ dflt now f (k + 1) _ _) fun _ _ => trivial

theorem instFitsT_sound {r e : Ty} {hrT : r.termCoded = true} :
    (ms : List (MachineV r e)) → (∀ m ∈ ms, MachineGot L m ∧ MachineCodes L P ds H m) →
    (records : Term (L.sort r)) → Sound (fun _ => True) (instFitsT L hrT ms records)
  | [], _, _ => trivial
  | m :: ms, h, records => by
    have hm := h m (List.mem_cons_self ..)
    simp only [instFitsT]
    refine sound_bind hm.2.instances fun ⟨ic, _⟩ hin => ?_
    refine sound_bind (apply_sound hin ⟨ofSorted_ok (P := P) (ds := ds) (H := H) hm.1.records, trivial⟩ (avail_of_got hm.1.bag)) fun _ _ => ?_
    exact sound_bind (instFitsT_sound ms (fun m' hm' => h m' (List.mem_cons_of_mem _ hm')) records) fun _ _ => trivial

theorem encodeFinish_sound {shs : List (PendingShape v.event)} (h : ServiceGot L P ds H v shs) (T : List TypeDecl)
    (senv : ServiceEnv L v shs) {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} (happ : CodeOk L P ds H _ apply)
    {inv : Code L (Ty.fn [v.records] Ty.rules)} (hinv : CodeOk L P ds H _ inv) (now : Term .int) (fresh : Term .int) (pending : Term (L.sort (pendingTable shs)))
    (o : EventsOut L v shs) : Sound (fun _ => True) (encodeFinish L T P live v shs senv apply inv now fresh pending o) := by
  have hL := h.sorted
  unfold encodeFinish
  refine sound_bind (encodeSettle_sound h T senv happ _ _ _ _ _ _) fun _ _ => ?_
  refine sound_bind (encodePending_sound hL h.table _ _) fun _ _ => ?_
  refine sound_bind (encodeInvariants_sound hinv (avail_of_got h.records) h.rules _) fun _ _ => ?_
  exact sound_bind (encodeInstChecks_sound T _ (fun m hm => (h.machines m hm).1) senv.machines _ _ _) fun _ _ =>
    sound_bind (instFitsT_sound _ (fun m hm => (h.machines m hm).1) _) fun _ _ => trivial

theorem encodeCommand_sound {shs : List (PendingShape v.event)} (h : ServiceGot L P ds H v shs) (T : List TypeDecl)
    (senv : ServiceEnv L v shs) {x : CommandV v.records v.event v.caller} (hx : CommandOk L P ds H v x)
    {ce : CommandEnv L v x} (hacc : CodeOk L P ds H _ ce.code.accepts) (hdec : CodeOk L P ds H _ ce.code.decide)
    (hens : CodeOk L P ds H _ ce.code.ensures) {fin : ServiceCode L v} (happ : CodeOk L P ds H _ fin.apply)
    (hinv : CodeOk L P ds H _ fin.invariants) (S : SymState L v shs) (caller : Term (L.sort v.caller)) (input : Term (L.sort x.input)) (hm : x ∈ v.commands) :
    Sound (fun _ => True) (encodeCommand L T P live v shs senv x hm ce fin S caller input) := by
  have hL := h.sorted
  unfold encodeCommand
  refine sound_bind (encodeAdmit_sound hL hacc (avail_of_got h.origin) hx.input h.rules _ _ _) fun _ _ => ?_
  refine sound_bind (encodeDecide_sound h T senv hm hx hdec hens happ (ofSorted_ok (P := P) (ds := ds) (H := H)
    (avail_commandContext (avail_of_got h.records) (avail_of_got h.origin) hx.input (senv.commandContexts x hm)))
    _ _ _ _ _) fun _ _ => ?_
  exact sound_bind (encodeFinish_sound h T senv happ hinv _ _ _ _) fun _ _ => trivial

theorem encodeWrap_sound {i : Fin v.subscriptions.length} {w : Code L (Ty.fn [(v.subscriptions.get i).event] v.event)}
    (hw : CodeOk L P ds H _ w) (hu : Avail L (v.subscriptions.get i).event) (he : Avail L v.event) (value : Term (L.sort (v.subscriptions.get i).event))
    {tys : TermTys v} : Sound (fun _ => True) (encodeWrap tys w value) := by
  unfold encodeWrap
  refine sound_bind (apply_sound hw ⟨ofSorted_ok (P := P) (ds := ds) (H := H) hu, trivial⟩ he) fun _ _ => ?_
  exact trivial

theorem encodeEvent_sound {shs : List (PendingShape v.event)} (h : ServiceGot L P ds H v shs) (T : List TypeDecl)
    (senv : ServiceEnv L v shs) {fin : ServiceCode L v} (ha : CodeOk L P ds H _ fin.apply)
    (hn : CodeOk L P ds H _ fin.invariants) {i : Fin v.subscriptions.length}
    {w : Code L (Ty.fn [(v.subscriptions.get i).event] v.event)} (hw : CodeOk L P ds H _ w) (S : SymState L v shs) (value : Term (L.sort (v.subscriptions.get i).event)) :
    Sound (fun _ => True) (encodeEvent L T P live v shs senv fin w S value) := by
  unfold encodeEvent
  refine sound_bind (encodeWrap_sound hw (h.subscriptions i).1 (avail_of_got h.event) _) fun _ _ => ?_
  refine sound_bind (encodeEvents_sound h T senv ha _ _ _ _ _ _) fun _ _ => ?_
  exact sound_bind (encodeFinish_sound h T senv ha hn _ _ _ _) fun _ _ => trivial

end


section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite} {v : ServiceV} {R : RulesLayout L}
  {live : Option (List SiteId)}

/-- What an answer to a request of the shape needs: the captured values' tuples, the input's and answer's types and
the shape's sites. -/
structure AnswerOk (L : Layout) (P : List AnySite) (ds : List (String × ExternalDeclaredV)) (H : List HandleSite)
    {e : Ty} (sh : PendingShape e) : Prop where
  answerΓ : Got L (.tuple sh.answerΓ)
  ensuresΓ : Got L (.tuple sh.ensuresΓ)
  input : Avail L sh.input
  answer : Avail L (answerTy sh.output sh.rejection)
  onAnswer : SiteCodeOk L P ds H sh.onAnswer.any
  ensures : ∀ s ∈ sh.ensures.get?, SiteCodeOk L P ds H s.2.any

theorem ensuresTerms_sound (hr : Got L Ty.rules) {e : Ty}
    {sh : PendingShape e} (ha : AnswerOk L P ds H sh) (E : Found L (.tuple sh.ensuresΓ)) (de k : Nat) (entry : Term (.dt de))
    {vc : Code L (answerTy sh.output sh.rejection)} (hvc : CodeOk L P ds H _ vc) {hi : sh.input.termCoded = true} :
    Sound (fun _ => True) (ensuresTerms L R sh hi E de k entry vc) := by
  unfold ensuresTerms
  split
  · trivial
  · rename_i Γ es hes
    have hg : Got L (.tuple Γ) := by
      have h := ha.ensuresΓ
      rwa [RequestShape.ensuresΓ, Ensures.capturedΓ_of_get? hes] at h
    refine sound_bind (ha.ensures ⟨Γ, es⟩ (by simp [hes]) _ (capturedCodes_ok hg _ _ _ _)) fun _ hoe => ?_
    refine sound_bind (apply_sound hoe ⟨ofSorted_ok (P := P) (ds := ds) (H := H) ha.input, hvc, trivial⟩ (avail_of_got hr)) fun _ _ => ?_
    exact sound_bind (litRules_sound _) fun _ _ => trivial

theorem encodeAnswer_sound {shs : List (PendingShape v.event)} (h : ServiceGot L P ds H v shs) (T : List TypeDecl)
    (k : Nat) {sh : PendingShape v.event} (ha : AnswerOk L P ds H sh) (senv : ServiceEnv L v shs) (j : Fin senv.nT)
    {fin : ServiceCode L v} (happ : CodeOk L P ds H _ fin.apply) (hinv : CodeOk L P ds H _ fin.invariants) (S : SymState L v shs)
    (to : Term .int) (value : Term (L.sort (answerTy sh.output sh.rejection))) {hm : sh ∈ shs} {hsh : sh.input.termCoded = true ∧ sh.output.termCoded = true} :
    Sound (fun _ => True) (encodeAnswer L T P live shs k sh hm hsh senv j fin S to value) := by
  unfold encodeAnswer
  refine sound_bind (encodeOnAnswer_sound h.events senv.events sh.onAnswer ha.onAnswer (capturedCodes_ok ha.answerΓ _ _ _ _)
    (ofSorted_ok (P := P) (ds := ds) (H := H) ha.answer)) fun _ _ => ?_
  refine sound_bind (ensuresTerms_sound h.rules ha _ _ _ _ (ofSorted_ok (P := P) (ds := ds) (H := H) ha.answer)) fun _ _ => ?_
  refine sound_bind (encodeEvents_sound h T senv happ _ _ _ _ _ _) fun _ _ => ?_
  exact sound_bind (encodeFinish_sound h T senv happ hinv _ _ _ _) fun _ _ => trivial

end


section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite} {r e : Ty}

theorem encodeTimers_sound {m : MachineV r e} (h : MachineGot L m) (me : MachineEnv L m)
    {tc : Code L (Ty.fn [Ty.timerContext r m.key m.state] (Ty.option (Ty.timer m.state)))} (htc : CodeOk L P ds H _ tc)
    (tbl : Term (L.sort m.table)) (records : Term (L.sort r)) : Sound (fun _ => True) (encodeTimers L m me tc tbl records) := by
  unfold encodeTimers
  refine sound_bind (sound_mapM _ fun ⟨f, key, st⟩ _ => ?_) fun _ _ => trivial
  simp only [timerSlot]
  refine sound_bind (ctorOf_sound h.tctx _ _) fun _ _ => ?_
  refine sound_bind (apply_sound htc ⟨h.tctx, trivial⟩ (avail_of_got h.timer)) fun _ _ => ?_
  exact trivial

theorem encodeFire_sound (hL : SortedLayout L) {m : MachineV r e} (h : MachineGot L m) (me : MachineEnv L m)
    {fx : Code L (Ty.fn [Ty.machineContext r m.key m.state] (.list (.dsl .effect [e])))} (hfx : CodeOk L P ds H _ fx)
    (St : List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))) (kc? : Option (Code L m.key)) (records : Term (L.sort r))
    (now : Term .int) :
    Sound (fun _ => True) (encodeFire L m me fx St kc? records now) := by
  unfold encodeFire
  refine sound_bind (listOf_sound hL [] (avail_of_got h.effect)) fun _ _ => ?_
  refine sound_bind (sound_mapM _ fun ⟨⟨f, key, entry⟩, tm⟩ _ => ?_) fun _ _ => trivial
  simp only [fireAt]
  refine sound_bind (p := fun _ => True) ?_ fun _ _ => ?_
  · unfold firesT
    cases kc? with
    | none => trivial
    | some kc =>
      exact sound_bind (eqCode_sound hL _ _
        (ofSorted_ok (P := P) (ds := ds) (H := H) (avail_of_got h.key))) fun _ _ => trivial
  refine sound_bind (instContextT_sound h _ _ _ _) fun _ _ => ?_
  refine sound_bind (apply_sound hfx ⟨h.context, trivial⟩ (avail_of_got h.effect)) fun _ _ => ?_
  exact trivial

theorem timersAll_sound :
    (ms : List (MachineV r e)) → (∀ m ∈ ms, MachineGot L m ∧ MachineCodes L P ds H m) →
    (mes : PerMachine (MachineEnv L) ms) → (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (records : Term (L.sort r)) →
    Sound (fun _ => True) (timersAll L ms mes xs records)
  | [], _, .nil, .nil, _ => trivial
  | m :: ms, h, .cons me mes, .cons x xs, records => by
    have hm := h m (by simp)
    simp only [timersAll]
    refine sound_bind hm.2.timer fun _ htc => ?_
    exact sound_bind (encodeTimers_sound hm.1 me htc _ _) fun _ _ =>
      sound_bind (timersAll_sound ms (fun m' hm' => h m' (by simp [hm'])) mes xs _) fun _ _ => trivial

theorem encodeFires_sound (hL : SortedLayout L) :
    (ms : List (MachineV r e)) → (∀ m ∈ ms, MachineGot L m ∧ MachineCodes L P ds H m) →
    (mes : PerMachine (MachineEnv L) ms) →
    (tmss : PerMachine (fun m => List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))) ms) → (tm : Option ((j : Fin ms.length) × Term (L.sort (ms.get j).key))) →
    (records : Term (L.sort r)) → (now : Term .int) → Sound (fun _ => True) (encodeFires L ms mes tmss tm records now)
  | [], _, .nil, .nil, _, _, _ => trivial
  | m :: ms, h, .cons me mes, .cons tms tmss, tm, records, now => by
    have hm := h m (by simp)
    simp only [encodeFires]
    refine sound_bind hm.2.effect fun _ hfx => ?_
    exact sound_bind (encodeFire_sound hL hm.1 me hfx _ _ _ _) fun _ _ =>
      sound_bind (encodeFires_sound hL ms (fun m' hm' => h m' (by simp [hm'])) mes tmss _ _ _) fun _ _ => trivial

theorem roundStarts_sound {shs : List (PendingShape e)} (senv : StepEnv L shs) :
    (ms : List (MachineV r e)) → (∀ m ∈ ms, OwnersOk L e ds) → (mes : PerMachine (MachineEnv L) ms) →
    (sts : PerMachine (fun m => List (StartSlot L m)) ms) → (nid q : Term .int) →
    Sound (fun _ => True) (roundStarts L shs ds senv ms mes sts nid q)
  | [], _, .nil, .nil, _, _ => trivial
  | m :: ms, h, .cons me mes, .cons st sts, nid, q => by
    simp only [roundStarts]
    refine sound_bind (shapeIdxs_sound (h m (by simp))) fun _ _ => ?_
    exact sound_bind (roundStarts_sound senv ms (fun m' hm' => h m' (by simp [hm'])) mes sts _ _) fun _ _ =>
      trivial

end

section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite} {v : ServiceV}
  {live : Option (List SiteId)}

theorem encodeClock_sound {shs : List (PendingShape v.event)} (h : ServiceGot L P ds H v shs) (T : List TypeDecl)
    (senv : ServiceEnv L v shs) {fin : ServiceCode L v} (happ : CodeOk L P ds H _ fin.apply)
    (hinv : CodeOk L P ds H _ fin.invariants) (S : SymState L v shs) (time : Term .int) (tm : Option ((j : Fin v.machines.length) × Term (L.sort (v.machines.get j).key))) :
    Sound (fun _ => True) (encodeClock L T P live v shs senv fin S time tm) := by
  unfold encodeClock
  refine sound_bind (timersAll_sound _ (fun m hm => (h.machines m hm).1) senv.machines _ _) fun _ _ => ?_
  refine sound_bind (encodeFires_sound h.sorted _ (fun m hm => (h.machines m hm).1) senv.machines _ _ _ _)
    fun _ _ => ?_
  refine sound_bind (roundStarts_sound senv.toStepEnv _ (fun m hm => (h.machines m hm).2) senv.machines _ _ _)
    fun _ _ => ?_
  exact sound_bind (encodeFinish_sound h T senv happ hinv _ _ _ _) fun _ _ => trivial

end


section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite} {v : ServiceV}
  {live : Option (List SiteId)}

theorem serviceCode_sound {shs : List (PendingShape v.event)} (h : ServiceGot L P ds H v shs) :
    Sound (fun p => CodeOk L P ds H _ p.apply ∧ CodeOk L P ds H _ p.invariants) (ServiceCode.of L v) := by
  unfold ServiceCode.of
  exact sound_bind h.apply fun _ happ => sound_bind h.invariants fun _ hinv => ⟨happ, hinv⟩

theorem commandEnv_sound {x : CommandV v.records v.event v.caller} (hx : CommandOk L P ds H v x) :
    Sound (fun p => CodeOk L P ds H _ p.1.code.accepts ∧ CodeOk L P ds H _ p.1.code.decide ∧
      CodeOk L P ds H _ p.1.code.ensures) (CommandEnv.of L v x) := by
  unfold CommandEnv.of
  exact sound_bind (commandCode_sound hx) fun _ hc => sound_bind sound_need_unencodable fun _ _ => hc

theorem queryEnv_sound {q : QueryV v.records v.caller} (hq : QueryOk L P ds H v q) :
    Sound (fun p => CodeOk L P ds H _ p.1.code.accepts ∧ CodeOk L P ds H _ p.1.code.resolve) (QueryEnv.of L q) := by
  unfold QueryEnv.of
  exact sound_bind (queryCode_sound hq) fun _ hc => sound_bind sound_need_unencodable fun _ _ => hc

/-- The step encoding has a gap only for the spec's reasons where the layout has every type the step looks up and the
pending shapes' types and sites. -/
theorem encodeStep_sound (h : ServiceGot L P ds H v (shapes v))
    (hans : ∀ sh ∈ shapes v, AnswerOk L P ds H sh) (T : List TypeDecl) (senv : ServiceEnv L v (shapes v))
    (S : SymState L v (shapes v)) (inp : SymInput L v (shapes v) senv.nT) :
    Sound (fun _ => True) (encodeStep L T P v senv S inp) := by
  unfold encodeStep
  refine sound_bind (serviceCode_sound h) fun fin ⟨happ, hinv⟩ => ?_
  cases inp with
  | command i caller input =>
    have hx := h.commands _ (List.get_mem v.commands i)
    refine sound_bind (commandEnv_sound hx) fun _ ⟨h1, h2, h3⟩ => ?_
    exact sound_bind (encodeCommand_sound h T senv hx h1 h2 h3 happ hinv _ _ _ (List.get_mem v.commands i)) fun ⟨_, _⟩ _ =>
      sound_bind (sitesT_sound h) fun _ _ => trivial
  | query i caller input =>
    have hq := h.queries _ (List.get_mem v.queries i)
    refine sound_bind (queryEnv_sound hq) fun _ ⟨h1, h2⟩ => ?_
    exact sound_bind (encodeQuery_sound h.sorted _ _ _ _ h1 h2 (avail_of_got h.origin) hq.input hq.output h.rules
      (avail_of_got h.records) _ _ _) fun _ _ => trivial
  | answer k j to value =>
    exact sound_bind (encodeAnswer_sound h T k (hans _ (List.getElem_mem k.2)) senv j happ hinv _ _ _) fun ⟨_, _⟩ _ =>
      sound_bind (sitesT_sound h) fun _ _ => trivial
  | unmatched t to value => trivial
  | event i value =>
    refine sound_bind (h.subscriptions i).2 fun _ hw => ?_
    exact sound_bind (encodeEvent_sound h T senv happ hinv hw _ _) fun ⟨_, _⟩ _ =>
      sound_bind (sitesT_sound h) fun _ _ => trivial
  | clock time tm =>
    exact sound_bind (encodeClock_sound h T senv happ hinv _ _ _) fun ⟨_, _⟩ _ =>
      sound_bind (sitesT_sound h) fun _ _ => trivial

end


/-! The service's layout has every type the step looks up, and every code it applies has no gap behind it. -/

section
variable (v : ServiceV) {bnd : BoundsV v.records}

theorem avail_use {t : Ty} (ht : t ∈ useTys v (Layout.kindsOf v)) :
    Avail (Layout.ofService v bnd) t := fun hs =>
  ofService_has v bnd t (List.mem_filter.2 ⟨List.mem_append_right _ ht, sortable_of_sorted t hs⟩)

theorem avail_stepTy {t : Ty} (ht : t ∈ stepTys v) : Avail (Layout.ofService v bnd) t := fun hs =>
  ofService_has v bnd t (List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_append_left _ ht), sortable_of_sorted t hs⟩)

theorem got_of_avail {L : Layout} {t : Ty} (h : Avail L t) (hs : t.sorted = true) : Got L t := ⟨h hs, hs⟩

theorem count_ofService {t : Ty} {x : Nat × Nat} (h : (Layout.ofService v bnd).find? t = some x) :
    x.2 = Layout.effectSlots (stepSlots v bnd (reachLits v) (reachCaps v)) (Layout.kindsOf v) t := by
  have := ofService_count v bnd (t := t) (by simp [h])
  simpa [Layout.count, h] using this

end

section
variable {c : CheckedSpec} {v : ServiceV} {bnd : BoundsV v.records} (hv : v ∈ c.spec.services)
include hv

theorem machineGot_ofService {m : MachineV v.records v.event} (hm : m ∈ v.machines) :
    MachineGot (Layout.ofService v bnd) m := by
  have chk := c.checked v hv
  obtain ⟨⟨her, -⟩, hms, -, -, ⟨hee, -⟩, -⟩ := stateTysOk_iff.1 chk.stateTysOk
  have ht := sorted_of_embeddable _ (hms m hm).1
  have hkey : m.key.sorted = true := by simp only [MachineV.table, Ty.sorted, Bool.and_eq_true] at ht; exact ht.1
  have hst : m.state.sorted = true := by
    simp only [MachineV.table, Ty.sorted, Bool.and_eq_true] at ht; exact ht.2
  have hu : ∀ t ∈ [Ty.machineContext v.records m.key m.state, Ty.next m.state, Ty.option (Ty.timer m.state), .bag m.key,
      Ty.timerContext v.records m.key m.state],
      t ∈ useTys v (Layout.kindsOf v) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inl (.inr ⟨m, hm, ht⟩)))))
  refine ⟨got_of_avail (avail_stepTy v (table_mem_stepTys hm)) ht, avail_use v (hu _ (by simp)),
    avail_use v (hu _ (by simp)),
    got_of_avail (avail_use v (hu _ (by simp))) (by simp [Ty.next, Ty.sorted, Ty.sortedss, Ty.sorteds, hst]),
    got_of_avail (avail_use v (hu _ (by simp)))
      (by simp [Ty.option, Ty.timer, Ty.sorted, Ty.sortedss, Ty.sorteds, hst]),
    got_of_avail (avail_use v (hu _ (by simp))) (by simp [Ty.sorted, hkey]), (chk.keys m hm).1, ?_,
    avail_stepTy v (by simp [stepTys]), avail_stepTy v (by simp [stepTys]),
    got_of_avail (avail_stepTy v (effects_mem_stepTys hm)) (by simp [Ty.sorted, sorted_of_embeddable _ hee]),
    got_of_avail (avail_use v (by simp [useTys])) (by decide),
    got_of_avail (avail_stepTy v (keyTuple_mem_stepTys hm)) (by simp [Ty.sorted, Ty.sorteds, hkey])⟩
  intro x y hx hy
  rw [count_ofService v hx, count_ofService v hy]
  have hany : v.machines.any (fun m' => (Ty.same m'.table m.table).isSome) = true :=
    List.any_eq_true.2 ⟨m, hm, Ty_same_self _⟩
  simp only [Layout.effectSlots, MachineV.table]
  exact stepSlots_instances v bnd (reachLits v) (reachCaps v) hany

end


/-- A request shape of the service's effects has an external in `declared`. -/
theorem kinds_owner {v : ServiceV} {P : List AnySite} {rs : RequestShape v.event}
    (hrs : rs ∈ requestShapesAt v.declared v.event P) : ∃ x, rs.key.owner v.declared = some x := by
  simp only [requestShapesAt, List.mem_flatMap] at hrs
  obtain ⟨⟨x0, d0⟩, hd0, hrs⟩ := hrs
  cases d0 with
  | externalCommand n i o j =>
    simp only [List.mem_filterMap] at hrs
    obtain ⟨⟨aΓ, a⟩, -, hrs⟩ := hrs
    split at hrs
    · obtain rfl := Option.some.inj hrs
      cases hown : (RequestShape.key _ : EffectKey).owner v.declared with
      | none =>
        simp only [EffectKey.owner, Step.requestOwner] at hown
        rw [Option.map_eq_none_iff, List.find?_eq_none] at hown
        exact absurd (hown _ hd0) (by simp [RequestShape.key, Step.requestDeclaredBy, HandleKey.same_iff, DeclaredV.key, DeclaredV.kind,
          DeclaredV.name, DeclaredV.types])
      | some x1 => exact ⟨x1, rfl⟩
    · cases hrs
  | externalQuery n i o f =>
    obtain ⟨s1, -, hrs⟩ := List.mem_flatMap.1 hrs
    obtain ⟨⟨aΓ, a⟩, -, hrs⟩ := List.mem_filterMap.1 hrs
    split at hrs
    · obtain rfl := Option.some.inj hrs
      cases hown : (RequestShape.key _ : EffectKey).owner v.declared with
      | none =>
        simp only [EffectKey.owner, Step.requestOwner] at hown
        rw [Option.map_eq_none_iff, List.find?_eq_none] at hown
        exact absurd (hown _ hd0) (by simp [RequestShape.key, Step.requestDeclaredBy, HandleKey.same_iff, DeclaredV.key, DeclaredV.kind,
          DeclaredV.name, DeclaredV.types])
      | some x1 => exact ⟨x1, rfl⟩
    · cases hrs
  | command _ | query _ | source _ _ => simp at hrs

theorem ownersOk_ofService (v : ServiceV) {bnd : BoundsV v.records} :
    OwnersOk (Layout.ofService v bnd) v.event v.declared := by
  intro key hk
  simp only [Layout.effectsOf, List.mem_filter] at hk
  obtain ⟨hk, hev⟩ := hk
  rw [(allSorted_ofService v).2.1] at hk
  simp only [Layout.kindsOf] at hk
  rw [mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter] at hk
  obtain ⟨e, -, hk⟩ := List.mem_flatMap.1 hk.1
  obtain ⟨rs, hrs, rfl⟩ := List.mem_map.1 hk
  obtain rfl : e = v.event := eq_of_same hev
  exact kinds_owner hrs


theorem ownShape_command {v : ServiceV} {P : List AnySite} {key : OwnKey} {x : CommandV v.records v.event v.caller}
    {hx : x ∈ v.commands} {Γ : List Ty} {site : DataSite Γ (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))}
    {htys : key.stepTys = [Ty.nil, Ty.result Ty.nil x.rejection, .tuple Γ]}
    (h : ownShape v P key = some (.command x hx Γ site htys)) :
    site.any ∈ P ∧
      ∃ e n c i a, key = .command e n c i x.rejection a ∧ Γ = a.Γ ∧ site.site = a.site := by
  cases key with
  | command e n c i j a =>
    unfold ownShape at h
    dsimp only at h
    revert h
    generalize hoc : Ty.same c v.caller = oc
    generalize Step.ownCommand (v := v) n i j = ox
    intro h
    cases oc with
    | none => cases ox <;> (dsimp only at h; cases h)
    | some hc =>
      cases ox with
      | none => dsimp only at h; cases h
      | some xx =>
        obtain ⟨x', hx', hi, hj⟩ := xx
        dsimp only at h
        split at h
        case h_2 => cases h
        rename_i Γ' s' hsf
        cases h
        obtain ⟨hm, hsite, hΓ⟩ := siteFor_spec hsf
        exact ⟨hm, e, n, c, i, a, by rw [hj], hΓ, hsite⟩
  | query e n c i o a =>
    unfold ownShape at h
    dsimp only at h
    revert h
    generalize Ty.same c v.caller = oc
    generalize Step.ownQuery (v := v) n i o = ox
    intro h
    cases oc with
    | none => cases ox <;> (dsimp only at h; cases h)
    | some hc =>
      cases ox with
      | none => dsimp only at h; cases h
      | some xx =>
        dsimp only at h
        split at h <;> cases h

theorem ownShape_query {v : ServiceV} {P : List AnySite} {key : OwnKey} {x : QueryV v.records v.caller}
    {hx : x ∈ v.queries} {Γ : List Ty} {site : DataSite Γ (Ty.fn [x.output] (.list v.event))}
    {htys : key.stepTys = [.tuple Γ]}
    (h : ownShape v P key = some (.query x hx Γ site htys)) :
    site.any ∈ P ∧
      ∃ e n c i o a, key = .query e n c i o a ∧ Γ = a.Γ ∧ site.site = a.site := by
  cases key with
  | query e n c i o a =>
    unfold ownShape at h
    dsimp only at h
    revert h
    generalize hoc : Ty.same c v.caller = oc
    generalize Step.ownQuery (v := v) n i o = ox
    intro h
    cases oc with
    | none => cases ox <;> (dsimp only at h; cases h)
    | some hc =>
      cases ox with
      | none => dsimp only at h; cases h
      | some xx =>
        obtain ⟨x', hx', hi, ho⟩ := xx
        dsimp only at h
        split at h
        case h_2 => cases h
        rename_i Γ' s' hsf
        cases h
        obtain ⟨hm, hsite, hΓ⟩ := siteFor_spec hsf
        exact ⟨hm, e, n, c, i, o, a, rfl, hΓ, hsite⟩
  | command e n c i j a =>
    unfold ownShape at h
    dsimp only at h
    revert h
    generalize Ty.same c v.caller = oc
    generalize Step.ownCommand (v := v) n i j = ox
    intro h
    cases oc with
    | none => cases ox <;> (dsimp only at h; cases h)
    | some hc =>
      cases ox with
      | none => dsimp only at h; cases h
      | some xx =>
        dsimp only at h
        split at h <;> cases h


/-- A pending shape asks with the input and output types of an external's command or query the service may request,
which are wire types. -/
theorem shapes_wire {v : ServiceV} {sh : PendingShape v.event} (h : sh ∈ shapes v) :
    sh.input ∈ v.wireTys ∧ sh.output ∈ v.wireTys := by
  replace h := allShapes_of_mem h
  simp only [allShapes, List.mem_flatMap] at h
  obtain ⟨⟨ks, snd, sites⟩, -, h⟩ := h
  split at h
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
    simp only [requestShapes, requestShapesAt, List.mem_flatMap] at hr
    obtain ⟨⟨o, d⟩, hd, hr⟩ := hr
    have hw : ∀ t ∈ d.types, t ∈ v.wireTys := fun t ht => by
      simp only [ServiceV.wireTys]
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨(o, d), hd, ?_⟩))
      cases d <;> simp_all [DeclaredV.types]
    cases d with
    | externalCommand n i o' j =>
      obtain ⟨⟨aΓ, a⟩, -, hr⟩ := List.mem_filterMap.1 hr
      split at hr
      · cases hr; exact ⟨hw _ (by simp [DeclaredV.types]), hw _ (by simp [DeclaredV.types])⟩
      · cases hr
    | externalQuery n i o' f =>
      obtain ⟨_, -, hr⟩ := List.mem_flatMap.1 hr
      obtain ⟨⟨aΓ, a⟩, -, hr⟩ := List.mem_filterMap.1 hr
      split at hr
      · cases hr; exact ⟨hw _ (by simp [DeclaredV.types]), hw _ (by simp [DeclaredV.types])⟩
      · cases hr
    | command | query | source => simp at hr
  · simp at h

mutual
/-- A type with a wire form has an SMT sort: neither holds a function, a type variable or a structure type. -/
theorem sorted_of_encodes {T : List TypeDecl} : (t : Ty) → t.encodes T = true → t.sorted = true
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .list t, he | .bag t, he => by
    simp only [Ty.encodes] at he
    simpa only [Ty.sorted] using sorted_of_encodes t he
  | .tuple ts, he => by
    simp only [Ty.encodes] at he
    simpa only [Ty.sorted] using sorteds_of_encodess ts he
  | .adt 0 _ _, he => by simp [Ty.encodes] at he
  | .adt 1 _ [[]], _ => rfl
  | .adt 1 _ [], he | .adt 1 _ ((_ :: _) :: _), he | .adt 1 _ ([] :: _ :: _), he => by simp [Ty.encodes] at he
  | .adt (i + 2) _ vs, he => by
    simp only [Ty.encodes] at he
    simpa only [Ty.sorted] using sortedss_of_encodesAlts _ _ vs he
  | .table k v, he => by
    simp only [Ty.encodes, Bool.and_eq_true] at he
    simp only [Ty.sorted, Bool.and_eq_true]
    exact ⟨sorted_of_encodes k he.1, sorted_of_encodes v he.2⟩
  | .fn .., he | .param _, he | .dsl .., he => by simp [Ty.encodes] at he
theorem sorteds_of_encodess {T : List TypeDecl} : (ts : List Ty) → Ty.encodess T ts = true → Ty.sorteds ts = true
  | [], _ => rfl
  | t :: ts, he => by
    simp only [Ty.encodess, Bool.and_eq_true] at he
    simp only [Ty.sorteds, Bool.and_eq_true]
    exact ⟨sorted_of_encodes t he.1, sorteds_of_encodess ts he.2⟩
theorem sortedss_of_encodesAlts {T : List TypeDecl} : (decl : List Variant) → (k : Nat) → (vs : List (List Ty)) →
    Ty.encodesAlts T decl k vs = true → Ty.sortedss vs = true
  | _, _, [], _ => rfl
  | decl, k, fs :: vs, he => by
    simp only [Ty.encodesAlts, Bool.and_eq_true] at he
    simp only [Ty.sortedss, Bool.and_eq_true]
    exact ⟨sorteds_of_encodess fs he.1.2, sortedss_of_encodesAlts decl (k + 1) vs he.2⟩
end

/-- Check's stateType and wireType rules give the types a step codes by terms. -/
theorem _root_.Tazuna.Ir.Checked.termTys {P : List AnySite} {T : List TypeDecl} {v : ServiceV} (hk : Checked P T v) : TermTys v := by
  have hs := stateTysOk_iff.1 hk.stateTysOk
  have hw : ∀ t ∈ v.wireTys, t.termCoded = true := fun t ht => by
    have h := hk.wire
    simp only [ServiceV.wireOk, List.all_eq_true, Bool.and_eq_true] at h
    exact Ty.termCoded_of_comparable (h t ht).2
  have hl : ∀ what t, (what, t) ∈ v.lineTypes → t.termCoded = true := fun _ _ h => hw _ (ServiceV.wire_of_line h)
  refine ⟨Ty.termCoded_of_comparable (comparable_of_embeddable _ hs.1.1),
    Ty.termCoded_of_comparable (comparable_of_embeddable _ hs.2.2.2.2.1.1),
    Ty.termCoded_of_comparable (comparable_of_embeddable _ hs.2.2.2.2.2.1),
    fun m hm => Ty.termCoded_of_comparable (hk.machinesComparable m hm).1,
    fun x hx => hl (x.name ++ " input") _ ?_, fun q hq => ⟨hl (q.name ++ " input") _ ?_, hl (q.name ++ " output") _ ?_⟩,
    fun sub hsub => hw _ ?_, fun sh hsh => ⟨hw _ (shapes_wire hsh).1, hw _ (shapes_wire hsh).2⟩⟩
  · simp only [ServiceV.lineTypes, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨x, hx, by simp⟩)
  · simp only [ServiceV.lineTypes, List.mem_append, List.mem_flatMap]; exact .inr ⟨q, hq, by simp⟩
  · simp only [ServiceV.lineTypes, List.mem_append, List.mem_flatMap]; exact .inr ⟨q, hq, by simp⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hsub)))

section
variable {c : CheckedSpec} {v : ServiceV} {bnd : BoundsV v.records} (hv : v ∈ c.spec.services)
include hv

/-- A type that crosses the wire has a sort. -/
theorem sorted_of_line {what : String} {t : Ty} (h : (what, t) ∈ v.lineTypes) : t.sorted = true := by
  have he := (c.checked v hv).wire
  simp only [ServiceV.wireOk, List.all_eq_true, Bool.and_eq_true] at he
  exact sorted_of_encodes _ (he _ (ServiceV.wire_of_line h)).1.1

/-- A command's context and result types are in its service's layout: its input and rejection cross the wire, so
they have sorts. -/
theorem commandTys_ofService {x : CommandV v.records v.event v.caller} (hx : x ∈ v.commands) :
    Got (Layout.ofService v bnd) (Ty.commandContext v.records v.caller x.input) ∧
      Got (Layout.ofService v bnd) (Ty.result (.list v.event) x.rejection) := by
  obtain ⟨⟨her, -⟩, -, -, -, ⟨hee, -⟩, ⟨hec, -⟩⟩ := stateTysOk_iff.1 (c.checked v hv).stateTysOk
  have hl : ∀ what t, (what, t) ∈ [(x.name ++ " input", x.input), (x.name ++ " rejection", x.rejection)] →
      t.sorted = true := fun what t ht => sorted_of_line hv (what := what) (by
    simp only [ServiceV.lineTypes, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨x, hx, ht⟩))
  have hu : ∀ t ∈ [Ty.commandContext v.records v.caller x.input, Ty.result (.list v.event) x.rejection, x.input],
      t ∈ useTys v (Layout.kindsOf v) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inr ⟨x, hx, ht⟩))))
  exact ⟨got_of_avail (avail_use v (hu _ (by simp))) (by
      simp [Ty.commandContext, Ty.origin, Ty.sorted, Ty.sortedss, Ty.sorteds, sorted_of_embeddable _ her,
        sorted_of_embeddable _ hec, hl (x.name ++ " input") x.input (by simp)]),
    got_of_avail (avail_use v (hu _ (by simp))) (by
      simp [Ty.result, Ty.sorted, Ty.sortedss, Ty.sorteds, sorted_of_embeddable _ hee, hl (x.name ++ " rejection") x.rejection (by simp)])⟩

theorem commandOk_ofService {x : CommandV v.records v.event v.caller} (hx : x ∈ v.commands) :
    CommandOk (Layout.ofService v bnd) c.P v.declared c.program.defs.handles v x := by
  have chk := c.checked v hv
  have hr := chk.reach.commands x hx
  have hx' := root_command hx
  exact ⟨Fun.code_ofService c hv _ hr.accepts hx'.1, Fun.code_ofService c hv _ hr.decide hx'.2.1,
    Fun.code_ofService c hv _ hr.ensures hx'.2.2,
    avail_use v (by simp only [useTys, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inl (.inl (.inr ⟨x, hx, by simp⟩))))),
    fun _ => (got_adt (commandTys_ofService hv hx).2 ⟨1, by simp⟩ x.rejection (by simp)).1⟩

theorem queryOk_ofService {q : QueryV v.records v.caller} (hq : q ∈ v.queries) :
    QueryOk (Layout.ofService v bnd) c.P v.declared c.program.defs.handles v q := by
  have chk := c.checked v hv
  have hu : ∀ t ∈ [Ty.queryContext v.records v.caller q.input, q.output, q.input],
      t ∈ useTys v (Layout.kindsOf v) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inr ⟨q, hq, ht⟩)))
  have hr := chk.reach.queries q hq
  have hq' := root_query hq
  exact ⟨Fun.code_ofService c hv _ hr.accepts hq'.1, Fun.code_ofService c hv _ hr.resolve hq'.2,
    avail_use v (hu _ (by simp)), avail_use v (hu _ (by simp))⟩

/-- A query's context type is in its service's layout: its input crosses the wire, so it has a sort. -/
theorem queryContext_ofService {q : QueryV v.records v.caller} (hq : q ∈ v.queries) :
    Got (Layout.ofService v bnd) (Ty.queryContext v.records v.caller q.input) := by
  obtain ⟨⟨her, -⟩, -, -, -, -, ⟨hec, -⟩⟩ := stateTysOk_iff.1 (c.checked v hv).stateTysOk
  refine got_of_avail (avail_use v ?_) ?_
  · simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inr ⟨q, hq, by simp⟩)))
  · simp [Ty.queryContext, Ty.origin, Ty.sorted, Ty.sortedss, Ty.sorteds, sorted_of_embeddable _ her,
      sorted_of_embeddable _ hec, sorted_of_line hv (what := q.name ++ " input") (t := q.input) (by
        simp only [ServiceV.lineTypes, List.mem_append, List.mem_flatMap]; exact .inr ⟨q, hq, by simp⟩)]

theorem Closure.uses_sub {t : Ty} {f : Closure t} (hf : f.asSite ∈ c.P) : ∀ s ∈ f.uses sitesC, s ∈ c.P := by
  have h := sites_spec c hv _ hf
  exact usesSites_of_defsOk h.2.2 h.1

/-- What the step's and the response goals' functions use is the program's. -/
theorem rootFuns_sub : ∀ r ∈ rootFuns v, ∀ s ∈ r.2.uses sitesC, s ∈ c.P := by
  have chk := c.checked v hv
  intro r hr
  simp only [rootFuns, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false,
    or_assoc] at hr
  rcases hr with rfl | rfl | ⟨x, hx, rfl | rfl | rfl⟩ | ⟨q, hq, rfl | rfl⟩ | ⟨m, hm, rfl | rfl | ⟨t, ht, rfl⟩ | rfl | rfl⟩ |
    ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl | rfl | rfl⟩
  · exact Closure.uses_sub hv chk.reach.apply
  · exact Closure.uses_sub hv chk.reach.invariants
  · exact Closure.uses_sub hv (chk.reach.commands x hx).accepts
  · exact Closure.uses_sub hv (chk.reach.commands x hx).decide
  · exact Closure.uses_sub hv (chk.reach.commands x hx).ensures
  · exact Closure.uses_sub hv (chk.reach.queries q hq).accepts
  · exact Closure.uses_sub hv (chk.reach.queries q hq).resolve
  · exact Closure.uses_sub hv (chk.reach.machines m hm).instances
  · exact Closure.uses_sub hv (chk.reach.machines m hm).on
  · exact Closure.uses_sub hv ((chk.reach.machines m hm).timer t (Option.mem_toList.1 ht))
  · exact Closure.uses_sub hv (chk.reach.machines m hm).invariants
  · exact Closure.uses_sub hv (chk.reach.machines m hm).effect.site
  · exact Closure.uses_sub hv (chk.reach.reactions x hx).site
  · exact Closure.uses_sub hv (chk.reach.subscriptions x hx)
  · exact Closure.uses_sub hv (chk.reach.responses x hx).after
  · exact Closure.uses_sub hv (chk.reach.responses x hx).then_
  · exact Closure.uses_sub hv (chk.reach.responses x hx).deadline

/-- A site of the program at an own kind's `on_answer` is one a function of the step uses: the kind pairs a handle with
a site that function uses, and the program's sites are unique. -/
theorem own_root {key : OwnKey} (hk : key ∈ (Layout.kindsOf v).owns) {Γ : List Ty} {t : Ty}
    {site : DataSite Γ t} (hm : site.any ∈ c.P) (hsite : site.site = key.answer.site) :
    ∃ r ∈ rootFuns v, site.any ∈ r.2.uses sitesC := by
  have chk := c.checked v hv
  simp only [Layout.kindsOf] at hk
  rw [mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter] at hk
  obtain ⟨r, hr, hk⟩ := List.mem_flatMap.1 hk.1
  obtain ⟨w, -, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨h, -, hk⟩ := List.mem_flatMap.1 hk
  refine ⟨r, hr, ?_⟩
  have hfin : ∀ {u : Ty} {s' : (Γ : List Ty) × DataSite Γ u}, s' ∈ sitesOf (w.sitesIn (r.2.uses sitesC)) u →
      s'.2.site = key.answer.site → site.any ∈ r.2.uses sitesC := by
    intro u s' hs' he
    have hs'm := mem_sitesOf.1 (sitesOf_mono (fun _ h => sitesIn_sub h) hs')
    rw [site_eq chk.sites hm (rootFuns_sub hv r hr _ hs'm) (hsite.trans he.symm)]
    exact hs'm
  unfold ownKeys at hk
  split at hk
  · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hk
    exact hfin hs' rfl
  · obtain ⟨_, -, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hk
    exact hfin hs' rfl
  · cases hk

/-- Every own kind of a checked service's layout names a command or query the service lists: the kinds come from the
handles its sends can name, which check's unknownHandle rule compares with what it lists. -/
theorem ownShape_some {key : OwnKey} (hk : key ∈ (Layout.kindsOf v).owns) (P : List AnySite) :
    ownShape v P key ≠ none := by
  have chk := c.checked v hv
  simp only [Layout.kindsOf] at hk
  rw [mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter] at hk
  obtain ⟨r, hr, hk⟩ := List.mem_flatMap.1 hk.1
  obtain ⟨w, hw, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨h, hh, hk⟩ := List.mem_flatMap.1 hk
  have hl := chk.sends h (List.mem_flatMap.2 ⟨r, hr, List.mem_flatMap.2 ⟨w, hw, hh⟩⟩)
  unfold ownKeys at hk
  split at hk
  · rename_i n _ e cc i j
    obtain ⟨s', -, rfl⟩ := List.mem_map.1 hk
    simp only [ServiceV.lists, Bool.and_eq_true] at hl
    obtain ⟨⟨hc⟩, ec⟩ := Option.isSome_iff_exists.1 hl.1
    obtain ⟨x0, hx0, hp⟩ := List.any_eq_true.1 hl.2
    obtain ⟨⟨x, hx⟩, ex⟩ := Option.isSome_iff_exists.1 (ownCommand_isSome ⟨x0, hx0, HandleSite.names_command.1 hp⟩)
    unfold ownShape
    simp only [ec, ex]
    split <;> simp
  · rename_i n _ cc i o
    obtain ⟨e, -, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨s', -, rfl⟩ := List.mem_map.1 hk
    simp only [ServiceV.lists, Bool.and_eq_true] at hl
    obtain ⟨⟨hc⟩, ec⟩ := Option.isSome_iff_exists.1 hl.1
    obtain ⟨x0, hx0, hp⟩ := List.any_eq_true.1 hl.2
    obtain ⟨⟨x, hx⟩, ex⟩ := Option.isSome_iff_exists.1 (ownQuery_isSome ⟨x0, hx0, HandleSite.names_query.1 hp⟩)
    unfold ownShape
    simp only [ec, ex]
    split <;> simp
  · cases hk

/-- An own command kind of a checked service's layout has the rejection type of a command the service lists. -/
theorem ownKey_rejection {e : Ty} {n : String} {cc i j : Ty} {a : SiteKey}
    (hk : OwnKey.command e n cc i j a ∈ (Layout.kindsOf v).owns) : ∃ x ∈ v.commands, j = x.rejection := by
  have chk := c.checked v hv
  simp only [Layout.kindsOf] at hk
  rw [mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter] at hk
  obtain ⟨r, hr, hk⟩ := List.mem_flatMap.1 hk.1
  obtain ⟨w, hw, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨h, hh, hk⟩ := List.mem_flatMap.1 hk
  have hl := chk.sends h (List.mem_flatMap.2 ⟨r, hr, List.mem_flatMap.2 ⟨w, hw, hh⟩⟩)
  unfold ownKeys at hk
  split at hk
  · obtain ⟨_, -, he⟩ := List.mem_map.1 hk
    cases he
    simp only [ServiceV.lists, Bool.and_eq_true] at hl
    obtain ⟨x, hx, hp⟩ := List.any_eq_true.1 hl.2
    exact ⟨x, hx, (HandleSite.names_command.1 hp).2.2.symm⟩
  · obtain ⟨_, -, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨_, -, he⟩ := List.mem_map.1 hk
    cases he
  · cases hk

/-- The types an own kind of a checked service's layout builds values of are in the layout. -/
theorem ownTys_ofService {key : OwnKey} (hk : key ∈ (Layout.ofService v bnd).ownsOf v.event) :
    ∀ t ∈ key.stepTys, ((Layout.ofService v bnd).find? t).isSome = true := by
  have hkK : key ∈ (Layout.kindsOf v).owns := by
    rw [← (allSorted_ofService v).2.2]; exact (List.mem_filter.1 hk).1
  have hf := ((kindsOf_fields v).2 key hkK).1
  have hu : ∀ t ∈ key.stepTys, t ∈ useTys v (Layout.kindsOf v) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inr ⟨key, hkK, ht⟩
  cases key with
  | command e n cc i j a =>
    obtain ⟨x, hx, rfl⟩ := ownKey_rejection hv hkK
    have hrj : x.rejection.sorted = true := by
      have := (commandTys_ofService (bnd := bnd) hv hx).2.2
      simp only [Ty.result, Ty.sorted, Ty.sortedss, Ty.sorteds, Bool.and_eq_true] at this
      exact this.2.1.1
    simp only [OwnKey.fields, Ty.sorteds, Bool.and_eq_true] at hf
    intro t ht
    have hut := hu t ht
    simp only [OwnKey.stepTys, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact has_find (avail_use v hut (by decide))
    · exact has_find (avail_use v hut (by simp [Ty.nil, Ty.sorted, Ty.sortedss, Ty.sorteds, hrj]))
    · exact has_find_tuple (avail_use v hut (by simpa [Ty.sorted] using hf.2.1))
  | query e n cc i o a =>
    simp only [OwnKey.fields, Ty.sorteds, Bool.and_eq_true] at hf
    intro t ht
    have hut := hu t ht
    simp only [OwnKey.stepTys, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    exact has_find_tuple (avail_use v hut (by simpa [Ty.sorted] using hf.2.1))

theorem ownOk_ofService {key : OwnKey} (hk : key ∈ (Layout.ofService v bnd).ownsOf v.event) :
    OwnOk (Layout.ofService v bnd) c.P v.declared c.program.defs.handles v key := by
  have hkK : key ∈ (Layout.kindsOf v).owns := by
    rw [← (allSorted_ofService v).2.2]; exact (List.mem_filter.1 hk).1
  have hf := ((kindsOf_fields v).2 key hkK).1
  have hu : ∀ t ∈ key.stepTys, t ∈ useTys v (Layout.kindsOf v) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inr ⟨key, hkK, ht⟩
  unfold OwnOk
  split
  · rename_i x hx Γ site _ hsh
    obtain ⟨hm, e, n, cc, i, a, rfl, rfl, hsite⟩ := ownShape_command hsh
    simp only [OwnKey.fields, Ty.sorteds, Bool.and_eq_true] at hf
    exact ⟨commandOk_ofService hv hx, got_of_avail (avail_use v (hu _ (by simp [OwnKey.stepTys]))) (by simpa [Ty.sorted] using hf.2.1),
      DataSite.code_ofService c hv _ hm (own_root hv hkK hm hsite)⟩
  · rename_i x hx Γ site _ hsh
    obtain ⟨hm, e, n, cc, i, o, a, rfl, rfl, hsite⟩ := ownShape_query hsh
    simp only [OwnKey.fields, Ty.sorteds, Bool.and_eq_true] at hf
    exact ⟨queryOk_ofService hv hx, got_of_avail (avail_use v (hu _ (by simp [OwnKey.stepTys]))) (by simpa [Ty.sorted] using hf.2.1),
      DataSite.code_ofService c hv _ hm (own_root hv hkK hm hsite)⟩
  · trivial
  · rename_i hsh
    exact ownShape_some hv hkK _ hsh

omit hv in
/-- A pending request's `on_answer` and `ensures` sites are ones its requester's effect function uses. -/
theorem shapes_root {sh : PendingShape v.event} (hsh : sh ∈ shapes v) :
    ∃ r ∈ rootFuns v, sh.InSites (r.2.uses sitesC) := by
  obtain ⟨⟨ks, snd, S⟩, hS, -, hin, -⟩ := shapes_from (allShapes_of_mem hsh)
  simp only [requesterShapes, List.mem_append, List.mem_map] at hS
  rcases hS with ⟨m, hm, he⟩ | ⟨x, hx, he⟩ <;> cases he
  · exact ⟨_, (root_machine hm).2.2.2.2, hin⟩
  · exact ⟨_, root_reaction hx, hin⟩

theorem entry_ofService : Got (Layout.ofService v bnd) (pendingEntry (shapes v)) := by
  have chk := c.checked v hv
  obtain ⟨-, -, hep, -, -, -⟩ := stateTysOk_iff.1 chk.stateTysOk
  exact (got_table (got_of_avail (avail_stepTy v (t := pendingTable (shapes v)) (by simp [stepTys]))
    (sorted_of_embeddable _ (embeddable_pending hep)))).2.1

theorem answerOk_ofService {sh : PendingShape v.event} (hsh : sh ∈ shapes v) :
    AnswerOk (Layout.ofService v bnd) c.P v.declared c.program.defs.handles sh := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsh
  have hf := got_adt (entry_ofService (bnd := bnd) hv) ⟨k, by simpa using hk⟩
  simp only [List.get_eq_getElem, List.getElem_map, PendingShape.fields, RequestShape.fields] at hf
  have hin := shapes_inSites (c.checked v hv).reach hsh
  obtain ⟨r, hr, hr1⟩ := shapes_root hsh
  exact ⟨hf _ (by simp), hf _ (by simp), avail_of_got (hf _ (by simp)),
    avail_use v (by simp only [useTys, List.mem_append, List.mem_map]; exact .inl (.inr ⟨_, hsh, rfl⟩)),
    DataSite.code_ofService c hv _ hin.1 ⟨r, hr, hr1.1⟩,
    fun s hs => DataSite.code_ofService c hv _ (hin.2 s hs) ⟨r, hr, hr1.2 s hs⟩⟩

/-- A machine's timer code has no gap behind it: its `due`'s, as any kept function's, or the none a machine without
timers gives, whose type the layout has for every machine (`useTys`). -/
theorem timerCode_ofService {m : MachineV v.records v.event} (hm : m ∈ v.machines) :
    Sound (fun p => CodeOk (Layout.ofService v bnd) c.P v.declared c.program.defs.handles _ p.1)
      (m.timerCode (Layout.ofService v bnd)) := by
  have hr := (c.checked v hv).reach.machines m hm
  unfold MachineV.timerCode
  split
  · rename_i t ht
    exact Fun.code_ofService c hv _ (hr.timer t ht) ((root_machine hm).2.2.1 t ht)
  · exact sound_bind (foundOf_sound (sorted_ofService v) (avail_of_got (machineGot_ofService hv hm).timer) has_find)
      fun _ _ _ _ hr' => hr'

theorem serviceGot_ofService :
    ServiceGot (Layout.ofService v bnd) c.P v.declared c.program.defs.handles v (shapes v) := by
  have chk := c.checked v hv
  obtain ⟨⟨her, -⟩, hms, hep, -, ⟨hee, -⟩, ⟨hec, -⟩⟩ := stateTysOk_iff.1 chk.stateTysOk
  have hev := sorted_of_embeddable _ hee
  refine ⟨sorted_ofService v, got_of_avail (avail_stepTy v (by simp [stepTys])) (sorted_of_embeddable _ her),
    got_of_avail (avail_stepTy v (by simp [stepTys])) hev,
    got_of_avail (avail_stepTy v (by simp [stepTys])) (sorted_of_embeddable _ hec),
    got_of_avail (avail_stepTy v (by simp [stepTys]))
      (by simp [Ty.origin, Ty.sorted, Ty.sortedss, Ty.sorteds, sorted_of_embeddable _ hec]),
    got_of_avail (avail_use v (by simp [useTys])) (by decide),
    got_of_avail (avail_use v (by simp [useTys])) (by simpa [Ty.sorted] using hev),
    got_of_avail (avail_stepTy v (by simp [stepTys])) rfl,
    got_of_avail (avail_stepTy v (t := pendingTable (shapes v)) (by simp [stepTys]))
      (sorted_of_embeddable _ (embeddable_pending hep)),
    Fun.code_ofService c hv _ chk.reach.apply root_apply, avail_use v (by simp [useTys]),
    Fun.code_ofService c hv _ chk.reach.invariants root_invariants,
    fun m hm => ?_, fun x hx => ?_, fun x hx => commandOk_ofService hv hx, fun q hq => queryOk_ofService hv hq,
    fun i => ?_, fun key hk => ownOk_ofService hv hk⟩
  · have hr := chk.reach.machines m hm
    have hkey : m.key.sorted = true := by
      have ht := sorted_of_embeddable _ (hms m hm).1
      simp only [MachineV.table, Ty.sorted, Bool.and_eq_true] at ht; exact ht.1
    have hm' := root_machine hm
    refine ⟨⟨machineGot_ofService hv hm, Fun.code_ofService c hv _ hr.instances hm'.1,
      Fun.code_ofService c hv _ hr.on hm'.2.1, timerCode_ofService hv hm,
      Closure.code_ofService c hv _ hr.effect.site hm'.2.2.2.2 rfl, Fun.code_ofService c hv _ hr.invariants hm'.2.2.2.1⟩,
      ownersOk_ofService v⟩
  · have hu : ∀ t ∈ [Ty.reactionContext v.records, .list (.dsl .effect [v.event])],
        t ∈ useTys v (Layout.kindsOf v) := fun t ht => by
      simp only [useTys, List.mem_append, List.mem_flatMap]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨x, hx, ht⟩))))))
    exact ⟨Closure.code_ofService c hv _ (chk.reach.reactions x hx).site (root_reaction hx)
      (by simp [Ty.phFree, Ty.phFrees, phFree_of_data _ v.event_data, Ty.reactionContext]),
      ownersOk_ofService v,
      avail_use v (hu _ (by simp)), got_of_avail (avail_use v (hu _ (by simp))) (by simpa [Ty.sorted] using hev)⟩
  · exact ⟨avail_use v (by simp only [useTys, List.mem_append, List.mem_map]; exact .inl (.inl (.inr ⟨_, List.get_mem _ i, rfl⟩))),
      Fun.code_ofService c hv _ (chk.reach.subscriptions _ (List.get_mem _ i)) (root_subscribe (List.get_mem _ i))⟩

/-- The service's layout holds its step's datatypes and every machine's, so its service environment is found. -/
theorem serviceEnv_ofService :
    ∃ senv, ServiceEnv.of (Layout.ofService v bnd) v (c.checked v hv).termTys (shapes v) = .ok senv := by
  obtain ⟨s, hs⟩ := stepEnv_ofService (bnd := bnd) c.program.defs (c.checked v hv)
  have hL : SortedLayout (Layout.ofService v bnd) := sorted_ofService v
  have tys := (c.checked v hv).termTys
  have hms : ∀ ms : List (MachineV v.records v.event), (h : ∀ m ∈ ms, m ∈ v.machines) →
      ∃ mes, machineEnvs (Layout.ofService v bnd) ms (fun m hm => tys.keys m (h m hm)) = .ok mes := by
    intro ms
    induction ms with
    | nil => exact fun _ => ⟨.nil, rfl⟩
    | cons m ms ih =>
      intro h
      obtain ⟨me, hme⟩ := (machineGot_ofService hv (h m (by simp))).env hL (tys.keys m (h m (by simp)))
      obtain ⟨mes, hmes⟩ := ih fun m' hm' => h m' (by simp [hm'])
      exact ⟨.cons me mes, by simp [machineEnvs, hme, hmes, bind, Except.bind, pure, Except.pure]⟩
  obtain ⟨mes, hmes⟩ := hms v.machines fun _ h => h
  have hg := serviceGot_ofService (bnd := bnd) hv
  obtain ⟨⟨d, n⟩, hd⟩ : ∃ x, (Layout.ofService v bnd).find? (Ty.origin v.caller) = some x :=
    Option.isSome_iff_exists.1 (has_find hg.origin.1)
  obtain ⟨⟨de, ne, dte⟩, he⟩ := collD_of_has_list hg.events.1
  obtain ⟨cs, hcs⟩ := Found.all_of (L := Layout.ofService v bnd)
    (t := fun x : CommandV v.records v.event v.caller => Ty.commandContext v.records v.caller x.input)
    (xs := v.commands) fun x hx => has_find (commandTys_ofService hv hx).1.1
  obtain ⟨rs, hrs⟩ := Found.all_of (L := Layout.ofService v bnd)
    (t := fun x : CommandV v.records v.event v.caller => Ty.result (.list v.event) x.rejection)
    (xs := v.commands) fun x hx => has_find (commandTys_ofService hv hx).2.1
  obtain ⟨qs, hqs⟩ := Found.all_of (L := Layout.ofService v bnd)
    (t := fun q : QueryV v.records v.caller => Ty.queryContext v.records v.caller q.input) (xs := v.queries)
    fun q hq => has_find (queryContext_ofService hv hq).1
  obtain ⟨os, hos⟩ := Found.all_of (L := Layout.ofService v bnd) (t := id)
    (xs := ((Layout.ofService v bnd).ownsOf v.event).flatMap OwnKey.stepTys) fun t ht => by
      obtain ⟨key, hk, ht⟩ := List.mem_flatMap.1 ht
      exact ownTys_ofService hv hk t ht
  obtain ⟨as, has⟩ := Found.all_of (L := Layout.ofService v bnd) (t := fun sh => .tuple sh.answerΓ) (xs := shapes v)
    fun _ hsh => has_find_tuple (answerOk_ofService hv hsh).answerΓ.1
  obtain ⟨ns, hns⟩ := Found.all_of (L := Layout.ofService v bnd) (t := fun sh => .tuple sh.ensuresΓ) (xs := shapes v)
    fun _ hsh => has_find_tuple (answerOk_ofService hv hsh).ensuresΓ.1
  exact ⟨⟨s, tys, mes, ⟨d, n, hd⟩, ⟨de, ne, dte, he⟩, cs, rs, qs, os, as, ns⟩, by
    rw [ServiceEnv.of, hs, hmes, Found.of_eq hd, FoundColl.of_eq he, hcs, hrs, hqs, hos, has, hns]; rfl⟩

/-- In each service's layout, built from a checked spec's program, the step encoding never ends in a layout gap:
every gap is the spec's (an unencodable construct, a string outside SMT-LIB's). -/
theorem encodeStep_ofService (T : List TypeDecl) (senv : ServiceEnv (Layout.ofService v bnd) v (shapes v))
    (S : SymState (Layout.ofService v bnd) v (shapes v)) (inp : SymInput (Layout.ofService v bnd) v (shapes v) senv.nT) :
    Sound (fun _ => True) (encodeStep (Layout.ofService v bnd) T c.P v senv S inp) :=
  encodeStep_sound (serviceGot_ofService hv) (fun _ hsh => answerOk_ofService hv hsh) T senv S inp

end

end Tazuna.Smt
