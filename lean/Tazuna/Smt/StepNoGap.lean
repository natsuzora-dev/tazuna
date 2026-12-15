import Tazuna.Semantics.NamedTys
import Tazuna.Smt.Step
import Tazuna.Smt.LayoutDatatypes

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

variable {ks : Array Ir.DeclKey}

open Tazuna.Ir

variable {tb : Nat}

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

theorem ofSorted_ok {t : Ty} {x : Term (L.sort t)} {h : t.termCoded = true} (ha : Avail tb L t) :
    CodeOk tb L P ds H t (Code.ofSorted t x h) :=
  codeOk_ofSorted? Code.ofSorted?_some ha


theorem apply_sound {ps : List Ty} {r : Ty} {f : Code L (.fn ps r)} (hf : CodeOk tb L P ds H (.fn ps r) f) {xs : Codes L ps}
    (hxs : CodesOk tb L P ds H ps xs) (hr : Avail tb L r) : Sound tb (fun p => CodeOk tb L P ds H r p.1) (f xs) :=
  hf xs hxs hr

def RulesOk (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite) {t : Ty}
    (rc : RulesCode L t) : Prop :=
  ∀ x ∈ rc, CodeOk tb L P ds H (.fn [t] .bool) x.2

theorem rulesApply_sound {t : Ty} {x : Code L t} (hx : CodeOk tb L P ds H t x) :
    {rc : RulesCode L t} → RulesOk tb L P ds H rc → Sound tb (fun _ => True) (rc.apply x)
  | [], _ => trivial
  | (_, f) :: rc, hrc => by
    simp only [RulesCode.apply]
    exact sound_bind (apply_sound (hrc _ List.mem_cons_self) ⟨hx, trivial⟩ avail_bool) fun _ _ =>
      sound_bind (rulesApply_sound hx fun y hy => hrc y (List.mem_cons_of_mem _ hy)) fun _ _ => trivial

theorem ruleCodes_sound {t : Ty} : {rs : List (RuleV T t)} →
    (∀ r ∈ rs, Sound tb (fun p => CodeOk tb L P ds H _ p.1) (r.holds.code L)) →
    Sound tb (fun p => RulesOk tb L P ds H p.1) (RuleV.codes L rs)
  | [], _ => fun _ h => nomatch h
  | r :: rs, h => by
    simp only [RuleV.codes]
    exact sound_bind (h r List.mem_cons_self) fun _ h1 =>
      sound_bind (ruleCodes_sound fun y hy => h y (List.mem_cons_of_mem _ hy)) fun _ h2 => by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h1
        · exact h2 x hx

mutual

theorem ordOf_some : (t : Ty) → t.orderable = true → L.Has t → (ordOf? L t).isSome = true
  | .int, _, _ | .point _, _, _ | .str, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .id, _, h => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (show (L.find? .id).isSome = true from h)
    simp [ordOf?, hx]
  | .tuple ts, ho, h => by
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 h.2
    simp only [ordOf?, hd, Option.bind_some]
    exact ordFields_some _ ts (by simpa [Ty.orderable] using ho) h.1 0
  | .adt i a [⟨_, fs⟩], ho, h => by
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 h.2
    simp only [ordOf?, hd, Option.bind_some, ordVariant?_eq]
    exact ordFields_some _ _ (by simpa [Ty.orderable, ← Ty.orderableFields_iff] using ho)
      ((Layout.HasWithFields_iff _ _ fs).1 h.1.1) 0
  | .adt i a [], ho, h => by
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 h.2
    simp [ordOf?, hd]
  | .adt i a (v1 :: v2 :: vs), ho, h => by
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 h.2
    have hv : (v1 :: v2 :: vs).all (·.fields.isEmpty) = true := by simpa [Ty.orderable] using ho
    simp only [ordOf?, hv, ite_true, hd, Option.map_some, Option.isSome_some]
  | .list _, ho, _ | .bag _, ho, _ | .table .., ho, _ | .fn .., ho, _
  | .param _, ho, _ | .dsl .., ho, _ => by simp [Ty.orderable] at ho
termination_by t => sizeOf t
decreasing_by all_goals first
  | decreasing_tactic
  | (simp_wf; simp only [] at *; have := Field.sizeOf_map_ty fs; omega)
theorem ordFields_some (d : Nat) : (ts : List Ty) → Ty.orderables ts = true →
    Layout.HasWiths L (Layout.HasDsl L) ts → (j : Nat) → (ordFields? L d ts j).isSome = true
  | [], _, _, _ => rfl
  | t :: ts, ho, h, j => by
    simp only [Ty.orderables, Bool.and_eq_true] at ho
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (ordOf_some t ho.1 h.1)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (ordFields_some d ts ho.2 h.2 (j + 1))
    simp [ordFields?, ha, hb]
termination_by ts => sizeOf ts
end

theorem encodeAdmit_sound (hL : SortedLayout L) {i c : Ty} {hit : i.termCoded = true} {hct : c.termCoded = true}
    {validates : RulesCode L i} (hacc : RulesOk tb L P ds H validates) (hc : Avail tb L c) (hi : Avail tb L i) (callers : List (Term (L.sort c))) (caller : Term (L.sort c)) (payload : Term (L.sort i)) :
    Sound tb (fun _ => True) (encodeAdmit (c := c) L hit hct validates callers caller payload) := by
  unfold encodeAdmit
  refine sound_bind (sound_mapM callers fun k _ =>
    eqCode_sound hL _ _ (ofSorted_ok (P := P) (ds := ds) (H := H) hc) hc.within) fun _ _ => ?_
  exact sound_bind (rulesApply_sound (ofSorted_ok (P := P) (ds := ds) (H := H) hi) hacc) fun _ _ => trivial

theorem encodeOwnAdmit_sound {i : Ty} {hit : i.termCoded = true}
    {validates : RulesCode L i} (hacc : RulesOk tb L P ds H validates) (hi : Avail tb L i) (payload : Term (L.sort i)) :
    Sound tb (fun _ => True) (encodeOwnAdmit L hit validates payload) := by
  unfold encodeOwnAdmit
  exact sound_bind (rulesApply_sound (ofSorted_ok (P := P) (ds := ds) (H := H) hi) hacc) fun _ _ => trivial

theorem avail_ownCommandContext (hn : PreludeIn tb) {d i : Ty} (hd : Avail tb L d) (hi : Avail tb L i)
    (C : Found L (Ty.ownCommandContext d i)) : Avail tb L (Ty.ownCommandContext d i) :=
  ⟨(Ty.within_ownCommandContext hn).2 ⟨hd.within, hi.within⟩, fun hs => by
  simp only [Ty.ownCommandContext, Ty.sorted, Ty.sortedss, Ty.sortedFields, Bool.and_eq_true] at hs
  exact ⟨⟨⟨hd hs.1.1, hi hs.1.2.1, trivial, trivial, trivial⟩, trivial⟩, Option.isSome_iff_exists.2 ⟨_, C.h⟩⟩⟩

theorem avail_ownAfter (hn : PreludeIn tb) {d i : Ty} (hctx : Avail tb L (Ty.ownCommandContext d i)) (hd : Avail tb L d)
    (A : Found L (Ty.ownAfter d i)) : Avail tb L (Ty.ownAfter d i) :=
  ⟨(Ty.within_ownAfter hn).2 ((Ty.within_ownCommandContext hn).1 hctx.within), fun hs => by
  simp only [Ty.ownAfter, Ty.sorted, Ty.sortedss, Ty.sortedFields, Bool.and_eq_true] at hs
  exact ⟨⟨⟨hctx hs.1.1, hd hs.1.2.1, trivial⟩, trivial⟩, Option.isSome_iff_exists.2 ⟨_, A.h⟩⟩⟩

theorem avail_ownQueryContext (hn : PreludeIn tb) {d i : Ty} (hd : Avail tb L d) (hi : Avail tb L i)
    (C : Found L (Ty.ownQueryContext d i)) : Avail tb L (Ty.ownQueryContext d i) :=
  ⟨(Ty.within_ownQueryContext hn).2 ⟨hd.within, hi.within⟩, fun hs => by
  simp only [Ty.ownQueryContext, Ty.sorted, Ty.sortedss, Ty.sortedFields, Bool.and_eq_true] at hs
  exact ⟨⟨⟨hd hs.1.1, hi hs.1.2.1, trivial, trivial⟩, trivial⟩, Option.isSome_iff_exists.2 ⟨_, C.h⟩⟩⟩

theorem avail_commandContext (hn : PreludeIn tb) {d i c : Ty} (hd : Avail tb L d) (hc : Avail tb L c) (hi : Avail tb L i)
    (C : Found L (Ty.commandContext d c i)) : Avail tb L (Ty.commandContext d c i) :=
  ⟨(Ty.within_commandContext hn).2 ⟨hd.within, hc.within, hi.within⟩, fun hs => by
  simp only [Ty.commandContext, Ty.sorted, Ty.sortedss, Ty.sortedFields, Bool.and_eq_true] at hs
  exact ⟨⟨⟨hd hs.1.1, hc hs.1.2.1, hi hs.1.2.2.1, trivial, trivial, trivial⟩, trivial⟩, Option.isSome_iff_exists.2 ⟨_, C.h⟩⟩⟩

theorem avail_after (hn : PreludeIn tb) {d i c : Ty} (hctx : Avail tb L (Ty.commandContext d c i)) (hd : Avail tb L d)
    (A : Found L (Ty.after d c i)) : Avail tb L (Ty.after d c i) :=
  ⟨(Ty.within_after hn).2 ((Ty.within_commandContext hn).1 hctx.within), fun hs => by
  simp only [Ty.after, Ty.sorted, Ty.sortedss, Ty.sortedFields, Bool.and_eq_true] at hs
  exact ⟨⟨⟨hctx hs.1.1, hd hs.1.2.1, trivial⟩, trivial⟩, Option.isSome_iff_exists.2 ⟨_, A.h⟩⟩⟩

theorem avail_result (hn : PreludeIn tb) {a e : Ty} (ha : Avail tb L a) (he : Avail tb L e) (R : Found L (Ty.result a e)) :
    Avail tb L (Ty.result a e) :=
  ⟨(Ty.within_result hn).2 ⟨ha.within, he.within⟩, fun hs => by
  simp only [Ty.result, Ty.sorted, Ty.sortedss, Ty.sortedFields, Bool.and_eq_true] at hs
  exact ⟨⟨⟨ha hs.1.1, trivial⟩, ⟨he hs.2.1.1, trivial⟩, trivial⟩, Option.isSome_iff_exists.2 ⟨_, R.h⟩⟩⟩

theorem avail_nil (hn : PreludeIn tb) (N : Found L Ty.nil) : Avail tb L Ty.nil :=
  ⟨Ty.within_nil hn, fun _ => ⟨⟨trivial, trivial⟩, Option.isSome_iff_exists.2 ⟨_, N.h⟩⟩⟩

theorem avail_queryContext (hn : PreludeIn tb) {d i c : Ty} (hd : Avail tb L d) (hc : Avail tb L c) (hi : Avail tb L i)
    (C : Found L (Ty.queryContext d c i)) : Avail tb L (Ty.queryContext d c i) :=
  ⟨(Ty.within_queryContext hn).2 ⟨hd.within, hc.within, hi.within⟩, fun hs => by
  simp only [Ty.queryContext, Ty.sorted, Ty.sortedss, Ty.sortedFields, Bool.and_eq_true] at hs
  exact ⟨⟨⟨hd hs.1.1, hc hs.1.2.1, hi hs.1.2.2.1, trivial, trivial⟩, trivial⟩, Option.isSome_iff_exists.2 ⟨_, C.h⟩⟩⟩

theorem encodeInvariants_sound {d : Ty} {hdT : d.termCoded = true} {inv : RulesCode L d}
    (hinv : RulesOk tb L P ds H inv) (hd : Avail tb L d) (data : Term (L.sort d)) :
    Sound tb (fun _ => True) (encodeInvariants L hdT inv data) :=
  rulesApply_sound (ofSorted_ok (P := P) (ds := ds) (H := H) hd) hinv

theorem encodeQuery_sound (hL : SortedLayout L) (hn : PreludeIn tb) {c : Ty} {v : ServiceV T} (hct : c.termCoded = true) (q : QueryV T v.data c)
    (C : Found L (Ty.queryContext v.data c q.payload)) (qe : QueryEnv L q)
    (hacc : RulesOk tb L P ds H qe.code.validates) (hres : CodeOk tb L P ds H _ qe.code.resolve) (hc : Avail tb L c)
    (hi : Avail tb L q.payload) (ho : Avail tb L q.result) (hdata : Avail tb L v.data)
    (S : SymState L v (shapes v)) (caller : Term (L.sort c)) (payload : Term (L.sort q.payload)) {hq : q.payload.termCoded = true ∧ q.result.termCoded = true} :
    Sound tb (fun _ => True) (encodeQuery L hct q C hq qe S caller payload) := by
  unfold encodeQuery
  refine sound_bind (encodeAdmit_sound hL hacc hc hi _ _ _) fun _ _ => ?_
  refine sound_bind (apply_sound hres ⟨ofSorted_ok (P := P) (ds := ds) (H := H) (avail_queryContext hn hdata hc hi C), trivial⟩ ho)
    fun _ _ => ?_
  exact trivial

end


section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {d e : Ty}

structure MachineGot (tb : Nat) (L : Layout) (m : MachineV T d e) : Prop where
  table : Got tb L m.table
  context : Avail tb L (Ty.machineContext d m.key m.state)
  tctx : Avail tb L (Ty.timerContext d m.key m.state)
  next : Got tb L (Ty.next m.state)
  timer : Got tb L (Ty.option (Ty.timer m.state))
  bag : Got tb L (.bag m.key)
  orderable : m.key.orderable = true
  slots : ∀ x y, L.find? (.bag m.key) = some x → L.find? m.table = some y → x.2 ≤ y.2
  data : Avail tb L d
  event : Avail tb L e
  request : Got tb L (.list (.dsl .request [e]))
  keyTuple : Got tb L (.tuple [m.key])

structure MachineCodes (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite)
    (m : MachineV T d e) : Prop where
  instances : Sound tb (fun p => CodeOk tb L P ds H _ p.1) (m.instances.code L)
  on : Sound tb (fun p => CodeOk tb L P ds H _ p.1) (m.on.code L)
  timer : Sound tb (fun p => CodeOk tb L P ds H _ p.1) (m.timerCode L)
  entry : Sound tb (fun p => CodeOk tb L P ds H _ p.1) (m.entry.code L)
  invariants : Sound tb (fun p => RulesOk tb L P ds H p.1) (RuleV.codes L m.invariants)

theorem has_find {i : Nat} {a : List Ty} {vs : List (Alt Ty)} (h : L.Has (.adt i a vs)) :
    (L.find? (.adt i a vs)).isSome = true := h.2

theorem has_find_tuple {ts : List Ty} (h : L.Has (.tuple ts)) : (L.find? (.tuple ts)).isSome = true := h.2

namespace MachineGot
variable {m : MachineV T d e} (h : MachineGot tb L m)
include h

theorem key : Got tb L m.key := (got_table h.table).1
theorem entry : Got tb L m.state := (got_table h.table).2.1
theorem timerOne : Got tb L (Ty.timer m.state) := got_adt h.timer ⟨0, by simp⟩ _ (by simp)
theorem table_find : (L.find? m.table).isSome = true ∧ (L.find? (.tuple [Ty.bool, m.key, m.state])).isSome = true :=
  ⟨(got_table h.table).2.2.1, (got_table h.table).2.2.2⟩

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
  obtain ⟨⟨dL, nL, dtL⟩, hLc⟩ := collD_of_has_list h.request.1
  have hsl : nb ≤ n := h.slots _ _ hbf (collD_ok hT).1
  simp only [MachineEnv.of, FoundColl.of_eq hT, Found.of_eq hn, FoundColl.of_eq hb, FoundDefault.of_eq hsd,
    FoundDefault.of_eq hkd, Found.of_eq hto, Found.of_eq htm, Found.of_eq hk, FoundColl.of_eq hLc,
    bind, Except.bind, dite_eq_left_of_eq_true (eq_true hsl)]
  exact ⟨_, rfl⟩

end MachineGot

theorem collD_table_sound (hL : SortedLayout L) {m : MachineV T d e} (h : MachineGot tb L m) :
    Sound tb (fun x => L.find? m.table = some (x.1, x.2.1)) (collD L m.table [m.key, m.state]) :=
  sound_mono (collD_sound hL (avail_of_got h.table) fun _ => h.table_find) fun _ hx => hx.1

theorem instContextT_sound {m : MachineV T d e} (h : MachineGot tb L m) (key : Term (L.sort m.key)) (state : Term (L.sort m.state)) (data : Term (L.sort d)) (now : Term .int) :
    Sound tb (fun _ => True) (instContextT L m key state data now) :=
  ctorOf_sound h.context _ _

theorem ordKey_sound {m : MachineV T d e} (h : MachineGot tb L m) :
    Sound tb (fun _ => True) (need (lacks m.key) (ordOf? L m.key)) := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (ordOf_some m.key h.orderable h.key.1)
  rw [hz]; trivial

theorem encodeInstInvariants_sound {m : MachineV T d e}
    (h : MachineGot tb L m) (me : MachineEnv L m) {inv : RulesCode L (Ty.machineContext d m.key m.state)}
    (hinv : RulesOk tb L P ds H inv) (tbl : Term (L.sort m.table)) (data : Term (L.sort d)) (now : Term .int) :
    Sound tb (fun _ => True) (encodeInstInvariants L m me inv tbl data now) := by
  unfold encodeInstInvariants
  refine sound_bind (sound_mapM _ fun ⟨f, key, entry⟩ _ => ?_) fun _ _ =>
    sound_bind (ordKey_sound h) fun _ _ => trivial
  simp only [instCheckAt]
  refine sound_bind (instContextT_sound h _ _ _ _) fun cx _ => ?_
  exact sound_bind (rulesApply_sound (x := cx) h.context hinv) fun _ _ => trivial

theorem reactCode_sound {m : MachineV T d e} (hc : MachineCodes tb L P ds H m) :
    Sound tb (fun p => CodeOk tb L P ds H _ p.1.instances ∧ CodeOk tb L P ds H _ p.1.on ∧
      CodeOk tb L P ds H _ p.1.entry) (ReactCode.of L m) := by
  unfold ReactCode.of
  exact sound_bind hc.instances fun _ h1 => sound_bind hc.on fun _ h2 =>
    sound_bind hc.entry fun _ h4 => ⟨h1, h2, h4⟩

theorem firstSlots_sound (hL : SortedLayout L) {t : Ty} (ht : Avail tb L t) (htc : t.termCoded = true) :
    (prev S : List (Slot [L.sort t])) → Sound tb (fun _ => True) (firstSlots L t htc prev S)
  | _, [] => trivial
  | prev, (f, x, ()) :: rest => by
    simp only [firstSlots]
    refine sound_bind (sound_mapM prev fun ⟨f', x', _⟩ _ => ?_) fun _ _ =>
      sound_bind (firstSlots_sound hL ht htc _ rest) fun _ _ => trivial
    exact sound_bind (eqCode_sound (T := []) hL _ _ (ofSorted_ok (P := []) (ds := []) (H := []) ht) ht.within)
      fun _ _ => trivial

theorem reactAt_sound (hL : SortedLayout L) {m : MachineV T d e} (h : MachineGot tb L m) {rc : ReactCode L m}
    (hon : CodeOk tb L P ds H _ rc.on) (hfx : CodeOk tb L P ds H _ rc.entry)
    (N : Found L (Ty.next m.state)) (So : List (InstanceSlot L m)) (init dflt : Term (L.sort m.state))
    (nilT : Term (L.sort (.list (.dsl .request [e])))) (data : Term (L.sort d)) (now : Term .int) (evc : Code L e)
    (hevc : CodeOk tb L P ds H e evc) (x : Slot [L.sort m.key] × Term .bool) {hk : m.key.termCoded = true} :
    Sound tb (fun _ => True) (reactAt L m hk rc N So init dflt nilT data now evc x) := by
  obtain ⟨⟨f, key, ⟨⟩⟩, first⟩ := x
  simp only [reactAt]
  refine sound_bind (sound_mapM So fun ⟨g, key, entry⟩ _ => ?_) fun _ _ => ?_
  · simp only [hitAt]
    exact sound_bind (eqCode_sound hL _ _
      (ofSorted_ok (P := P) (ds := ds) (H := H) (avail_of_got h.key)) h.key.within) fun _ _ => trivial
  refine sound_bind (instContextT_sound h _ _ _ _) fun _ _ => ?_
  refine sound_bind (apply_sound hon ⟨h.context, hevc, trivial⟩ (avail_of_got h.next)) fun _ _ => ?_
  refine sound_bind (instContextT_sound h _ _ _ _) fun _ _ => ?_
  refine sound_bind (apply_sound hfx ⟨h.context, trivial⟩ (avail_of_got h.request)) fun _ _ => ?_
  exact trivial

theorem encodeReact_sound (hL : SortedLayout L) {m : MachineV T d e} (h : MachineGot tb L m) (me : MachineEnv L m)
    {rc : ReactCode L m} (hin : CodeOk tb L P ds H _ rc.instances) (hon : CodeOk tb L P ds H _ rc.on)
    (hfx : CodeOk tb L P ds H _ rc.entry) (tbl : Term (L.sort m.table)) (data : Term (L.sort d)) (now : Term .int) (ev : Term (L.sort e)) {hdT : d.termCoded = true}
    {heT : e.termCoded = true} :
    Sound tb (fun _ => True) (encodeReact L hdT heT m me rc tbl data now ev) := by
  unfold encodeReact
  refine sound_bind (listOf_sound hL [] (avail_of_got h.request)) fun _ _ => ?_
  refine sound_bind (apply_sound hin ⟨ofSorted_ok (P := P) (ds := ds) (H := H) h.data, trivial⟩ (avail_of_got h.bag)) fun _ _ => ?_
  refine sound_bind (sound_need_unencodable h.entry.within) fun _ _ => ?_
  refine sound_bind (firstSlots_sound hL (avail_of_got h.key) me.key _ _) fun _ _ => ?_
  exact sound_bind (sound_mapM _ fun x _ => reactAt_sound hL h hon hfx _ _ _ _ _ _ _ _ (ofSorted_ok (P := P) (ds := ds) (H := H) h.event) x) fun _ _ => trivial

theorem encodeMachine_sound (hL : SortedLayout L) {m : MachineV T d e} (h : MachineGot tb L m) (me : MachineEnv L m)
    (hc : MachineCodes tb L P ds H m) (tbl : Term (L.sort m.table)) (data : Term (L.sort d)) (now : Term .int) (ev : Term (L.sort e)) {hdT : d.termCoded = true} {heT : e.termCoded = true} :
    Sound tb (fun _ => True) (encodeMachine L hdT heT m me tbl data now ev) := by
  unfold encodeMachine
  exact sound_bind (reactCode_sound hc) fun _ ⟨h1, h2, h4⟩ =>
    sound_bind (encodeReact_sound hL h me h1 h2 h4 _ _ _ _) fun _ _ => trivial

theorem encodeMachines_sound (hL : SortedLayout L) {hdT : d.termCoded = true} {heT : e.termCoded = true} :
    (ms : List (MachineV T d e)) → (∀ m ∈ ms, MachineGot tb L m ∧ MachineCodes tb L P ds H m) →
    (mes : PerMachine (MachineEnv L) ms) → (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (data : Term (L.sort d)) → (now : Term .int) → (ev : Term (L.sort e)) →
    Sound tb (fun _ => True) (encodeMachines L hdT heT ms mes xs data now ev)
  | [], _, .nil, .nil, _, _, _ => trivial
  | m :: ms, h, .cons me mes, .cons x xs, data, now, ev => by
    simp only [encodeMachines]
    have hm := h m (by simp)
    exact sound_bind (encodeMachine_sound hL hm.1 me hm.2 _ _ _ _) fun _ _ =>
      sound_bind (encodeMachines_sound hL ms (fun m' hm' => h m' (by simp [hm'])) mes xs _ _ _) fun _ _ => trivial

theorem encodeInstChecks_sound :
    (ms : List (MachineV T d e)) → (∀ m ∈ ms, MachineGot tb L m ∧ MachineCodes tb L P ds H m) →
    (mes : PerMachine (MachineEnv L) ms) → (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (data : Term (L.sort d)) → (now : Term .int) →
    Sound tb (fun _ => True) (encodeInstChecks L ms mes xs data now)
  | [], _, .nil, .nil, _, _ => trivial
  | m :: ms, h, .cons me mes, .cons x xs, data, now => by
    simp only [encodeInstChecks]
    have hm := h m (by simp)
    exact sound_bind hm.2.invariants fun _ hinv =>
      sound_bind (encodeInstInvariants_sound hm.1 me hinv _ _ _) fun _ _ =>
      sound_bind (encodeInstChecks_sound ms (fun m' hm' => h m' (by simp [hm'])) mes xs _ _) fun _ _ => trivial

end


section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {d e : Ty}

theorem encodeStarts_sound (hL : SortedLayout L) {shs : List (PendingShape T e)} (os : Owners L e ds)
    (senv : StepEnv L shs) :
    (ms : List (MachineV T d e)) →
    (∀ m ∈ ms, MachineGot tb L m) → (mes : PerMachine (MachineEnv L) ms) →
    (sts : PerMachine (fun m => List (StartSlot L m)) ms) → (n q : Term .int) →
    Sound tb (fun _ => True) (encodeStarts L shs os senv ms mes sts n q)
  | [], _, .nil, .nil, _, _ => trivial
  | m :: ms, h, .cons me mes, .cons st sts, n, q => by
    have hm := h m (by simp)
    simp only [encodeStarts]
    refine sound_bind (ordKey_sound hm) fun _ _ => ?_
    exact sound_bind (encodeStarts_sound hL os senv ms (fun m' hm' => h m' (by simp [hm'])) mes sts _ _) fun _ _ =>
      trivial

theorem encodePending_sound (hL : SortedLayout L) {shs : List (PendingShape T e)} (ht : Got tb L (pendingTable shs))
    (pending : Term (L.sort (pendingTable shs))) (news : List (PendingSlot L shs)) : Sound tb (fun _ => True) (encodePending L shs pending news) := by
  unfold encodePending
  exact sound_bind (collD_sound hL (avail_of_got ht) fun g => ⟨g.2.2.2, g.2.2.1⟩) fun _ _ => trivial

structure ReactionOk (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite)
    (shs : List (PendingShape T e)) (x : ReactionV T d e) : Prop where
  code : Sound tb (fun p => CodeOk tb L P ds H _ p.1) (x.react.code L)
  context : Avail tb L (Ty.reactionContext d)
  requests : Got tb L (.list (.dsl .request [e]))

theorem reactionSlots_sound {shs : List (PendingShape T e)} {ds' : List (String × (ExternalDeclaredV T))} (os : Owners L e ds')
    (senv : StepEnv L shs) (nl dt dU : Nat) {cx : Code L (Ty.reactionContext d)} {evc : Code L e}
    (hcx : CodeOk tb L P ds H _ cx) (hevc : CodeOk tb L P ds H e evc) :
    (xs : List (ReactionV T d e)) → (∀ x ∈ xs, ReactionOk tb L P ds H shs x) → (n q : Term .int) →
    Sound tb (fun _ => True) (reactionSlots L shs os senv nl dt dU cx evc xs n q)
  | [], _, _, _ => trivial
  | x :: xs, h, n, q => by
    have hx := h x (by simp)
    simp only [reactionSlots]
    refine sound_bind hx.code fun _ hrc => ?_
    refine sound_bind (apply_sound hrc ⟨hcx, hevc, trivial⟩ (avail_of_got hx.requests)) fun _ _ => ?_
    exact sound_bind (reactionSlots_sound os senv nl dt dU hcx hevc xs (fun y hy => h y (by simp [hy])) _ _)
      fun _ _ => trivial

theorem encodeReactions_sound (hL : SortedLayout L) {shs : List (PendingShape T e)} {ds' : List (String × (ExternalDeclaredV T))}
    (os : Owners L e ds')
    (senv : StepEnv L shs) (hev : Avail tb L e) (hu : Got tb L (.tuple [])) {heT : e.termCoded = true} :
    (xs : List (ReactionV T d e)) → (∀ x ∈ xs, ReactionOk tb L P ds H shs x) → (data : Term (L.sort d)) → (now : Term .int) → (ev : Term (L.sort e)) → (n : Term .int) →
    (q : Term .int) →
    Sound tb (fun _ => True) (encodeReactions L shs os senv heT xs data now ev n q)
  | [], _, _, _, _, _, _ => trivial
  | x :: xs, h, data, now, ev, n, q => by
    have hx := h x (by simp)
    simp only [encodeReactions]
    refine sound_bind (ctorOf_sound hx.context _ _) fun _ _ => ?_
    refine sound_bind (collD_sound hL (avail_of_got hx.requests) fun g => ⟨g.2.2, g.2.1⟩) fun _ _ => ?_
    refine sound_bind (findE_sound hL (avail_of_got hu) has_find_tuple) fun _ _ => ?_
    exact reactionSlots_sound os senv _ _ _ (ofSorted_ok (P := P) (ds := ds) (H := H) hx.context) (ofSorted_ok (P := P) (ds := ds) (H := H) hev) (x :: xs) h _ _

end


section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {v : ServiceV T}
  {live : Option (List SiteId)}

structure CommandOk (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite)
    (v : ServiceV T) {s : Side} (x : CommandEntry T v.data v.event s) : Prop where
  validates : Sound tb (fun p => RulesOk tb L P ds H p.1) (RuleV.codes L x.validates)
  decide : Sound tb (fun p => CodeOk tb L P ds H _ p.1) (x.decide.code L)
  ensures : Sound tb (fun p => RulesOk tb L P ds H p.1) (RuleV.codes L x.ensures)
  payload : Avail tb L x.payload
  rejection : Avail tb L x.rejection

structure QueryOk (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite)
    (v : ServiceV T) {s : Side} (q : QueryEntry T v.data s) : Prop where
  validates : Sound tb (fun p => RulesOk tb L P ds H p.1) (RuleV.codes L q.validates)
  resolve : Sound tb (fun p => CodeOk tb L P ds H _ p.1) (q.resolve.code L)
  payload : Avail tb L q.payload
  result : Avail tb L q.result

def OwnOk (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite) (v : ServiceV T)
    (key : OwnKey) : Prop :=
  match ownShape v P key with
  | some (.command x _ Γ site _) => CommandOk tb L P ds H v x ∧ Got tb L (.tuple Γ) ∧ SiteCodeOk tb L P ds H site.any
  | some (.query x _ Γ site _) => QueryOk tb L P ds H v x ∧ Got tb L (.tuple Γ) ∧ SiteCodeOk tb L P ds H site.any
  | none => False

structure ServiceGot (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite)
    (v : ServiceV T) (shs : List (PendingShape T v.event)) : Prop where
  prelude : PreludeIn tb
  sorted : SortedLayout L
  data : Got tb L v.data
  event : Got tb L v.event
  caller : Got tb L v.caller
  events : Got tb L (.list v.event)
  unit : Got tb L (.tuple [])
  table : Got tb L (pendingTable shs)
  apply : Sound tb (fun p => CodeOk tb L P ds H _ p.1) (v.apply.code L)
  applyContext : Avail tb L (Ty.applyContext v.data)
  invariants : Sound tb (fun p => RulesOk tb L P ds H p.1) (RuleV.codes L v.invariants)
  machines : ∀ m ∈ v.machines, MachineGot tb L m ∧ MachineCodes tb L P ds H m
  reactions : ∀ x ∈ v.reactions, ReactionOk tb L P ds H shs x
  commands : ∀ x ∈ v.commands, CommandOk tb L P ds H v x
  queries : ∀ q ∈ v.queries, QueryOk tb L P ds H v q
  ownCommands : ∀ x ∈ v.ownCommands, CommandOk tb L P ds H v x
  ownQueries : ∀ q ∈ v.ownQueries, QueryOk tb L P ds H v q
  subscriptions : ∀ i : Fin v.subscriptions.length, Avail tb L (v.subscriptions.get i).event ∧
    Sound tb (fun p => CodeOk tb L P ds H _ p.1) ((v.subscriptions.get i).wrap.code L)
  owns : ∀ key ∈ L.ownsOf v.event, OwnOk tb L P ds H v key

theorem encodeEvents_sound {shs : List (PendingShape T v.event)} (h : ServiceGot tb L P ds H v shs)
    (senv : ServiceEnv L P v shs) {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : CodeOk tb L P ds H _ apply)
    (now : Term .int) : (S : List (Slot [L.sort v.event])) → (data : Term (L.sort v.data)) → (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) →
    (n q : Term .int) → Sound tb (fun _ => True) (encodeEvents L v shs senv apply now S data xs n q)
  | [], _, _, _, _ => trivial
  | (f, ys) :: S, data, xs, n, q => by
    have hL := h.sorted
    simp only [encodeEvents]
    refine sound_bind (ctorOf_sound h.applyContext _ _) fun _ _ => ?_
    refine sound_bind (apply_sound happ ⟨ofSorted_ok (P := P) (ds := ds) (H := H) h.applyContext, (ofSorted_ok (P := P) (ds := ds) (H := H) (avail_of_got h.event)), trivial⟩ (avail_of_got h.data)) fun _ _ => ?_
    refine sound_bind (encodeMachines_sound hL _ h.machines senv.machines _ _ _ _)
      fun _ _ => ?_
    refine sound_bind (encodeStarts_sound hL senv.owners senv.toStepEnv _ (fun m hm => (h.machines m hm).1)
      senv.machines _ _ _) fun _ _ => ?_
    refine sound_bind (encodeReactions_sound hL senv.owners senv.toStepEnv (avail_of_got h.event) h.unit _ h.reactions _ _ _ _ _) fun _ _ => ?_
    exact sound_bind (encodeEvents_sound h senv happ now S _ _ _ _) fun _ _ => trivial

theorem commandCode_sound {s : Side} {x : CommandEntry T v.data v.event s} (hx : CommandOk tb L P ds H v x) :
    Sound tb (fun p => RulesOk tb L P ds H p.1.validates ∧ CodeOk tb L P ds H _ p.1.decide ∧
      RulesOk tb L P ds H p.1.ensures) (CommandCode.of L x) := by
  unfold CommandCode.of
  exact sound_bind hx.validates fun _ h1 => sound_bind hx.decide fun _ h2 => sound_bind hx.ensures fun _ h3 =>
    ⟨h1, h2, h3⟩

theorem queryCode_sound {s : Side} {q : QueryEntry T v.data s} (hq : QueryOk tb L P ds H v q) :
    Sound tb (fun p => RulesOk tb L P ds H p.1.validates ∧ CodeOk tb L P ds H _ p.1.resolve) (QueryCode.of L q) := by
  unfold QueryCode.of
  exact sound_bind hq.validates fun _ h1 => sound_bind hq.resolve fun _ h2 => ⟨h1, h2⟩

theorem encodeDecide_sound {shs : List (PendingShape T v.event)} (h : ServiceGot tb L P ds H v shs)
    (senv : ServiceEnv L P v shs) {side : Side} {x : CommandEntry T v.data v.event side}
    (hx : CommandOk tb L P ds H v x) (D : Found L (Ty.result (.list v.event) x.rejection))
    (A : Found L (side.after v.data x.payload)) (hA : Avail tb L (side.after v.data x.payload))
    {cc : CommandCode L x} (hdec : CodeOk tb L P ds H _ cc.decide) (hens : RulesOk tb L P ds H cc.ensures)
    {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : CodeOk tb L P ds H _ apply)
    {ctx : Code L (side.commandContext v.data x.payload)} (hctx : CodeOk tb L P ds H _ ctx) (data : Term (L.sort v.data)) (now : Term .int)
    (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) (n q : Term .int) :
    Sound tb (fun _ => True) (encodeDecide L v shs senv x cc D A apply ctx now data xs n q) := by
  unfold encodeDecide encodeDecideWith
  refine sound_bind (apply_sound hdec ⟨hctx, trivial⟩
    (avail_result h.prelude (avail_of_got h.events) hx.rejection D)) fun _ _ => ?_
  refine sound_bind (encodeEvents_sound h senv happ _ _ _ _ _ _) fun _ _ => ?_
  exact sound_bind (rulesApply_sound (by cases side <;> exact ofSorted_ok (P := P) (ds := ds) (H := H) (h := rfl) hA) hens)
    fun _ _ => trivial

end


section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {v : ServiceV T}
  {live : Option (List SiteId)}

theorem tupleCodes_ok (d : Nat) (x : Term (.dt d)) : (Γ : List Ty) → (hd : Ty.isStructureFrees Γ = true) → (hf : Ty.holdsFns Γ = false) →
    (i : Nat) → (∀ u ∈ Γ, Avail tb L u) → CodesOk tb L P ds H Γ (tupleCodes d Γ hd hf x i)
  | [], _, _, _, _ => trivial
  | t :: Γ, hd, hf, i, ha =>
    ⟨codeOk_ofSorted? Code.ofSorted?_some (ha t (by simp)),
      tupleCodes_ok d x Γ (isStructureFrees_cons hd).2 (holdsFns_cons hf).2 (i + 1) fun u hu => ha u (by simp [hu])⟩

theorem capturedCodes_ok {Γ : List Ty} (hg : Got tb L (.tuple Γ)) (d : Nat) (hd : Ty.isStructureFrees Γ = true)
    (hf : Ty.holdsFns Γ = false) (x : Term (.dt d)) : CodesOk tb L P ds H Γ (tupleCodes d Γ hd hf x 0) :=
  tupleCodes_ok d x Γ hd hf 0 fun u hu => avail_of_got (got_tuple hg u hu)

theorem encodeOnResponse_sound {e t : Ty} (he : Got tb L (.list e)) (EL : FoundColl L (.list e) [e]) {Γ : List Ty}
    (site : StructureFreeSite T Γ (Ty.fn [t] (.list e))) (hs : SiteCodeOk tb L P ds H site.any) {σ : Codes L Γ}
    (hσ : CodesOk tb L P ds H Γ σ) {ac : Code L t} (hac : CodeOk tb L P ds H t ac) :
    Sound tb (fun _ => True) (encodeOnResponse L EL site σ ac) := by
  unfold encodeOnResponse
  refine sound_bind (hs σ hσ) fun _ hoa => ?_
  refine sound_bind (apply_sound hoa ⟨hac, trivial⟩ (avail_of_got he)) fun _ _ => ?_
  exact trivial

theorem encodeOwnCommand_sound {shs : List (PendingShape T v.event)} (h : ServiceGot tb L P ds H v shs)
    (senv : ServiceEnv L P v shs) {x : OwnCommandV T v.data v.event} (hx : CommandOk tb L P ds H v x)
    {cc : CommandCode L x} (hacc : RulesOk tb L P ds H cc.validates) (hdec : CodeOk tb L P ds H _ cc.decide)
    (hens : RulesOk tb L P ds H cc.ensures) {Γ : List Ty}
    (site : StructureFreeSite T Γ (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))) (hs : SiteCodeOk tb L P ds H site.any)
    (N : Found L Ty.nil) (R : Found L (Ty.result Ty.nil x.rejection)) {σ : Codes L Γ} (hσ : CodesOk tb L P ds H Γ σ) {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)}
    (happ : CodeOk tb L P ds H _ apply) (data : Term (L.sort v.data)) (now : Term .int) (fresh n q : Term .int) (payload : Term (L.sort x.payload))
    (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) (hm : x ∈ v.ownCommands) :
    Sound tb (fun _ => True)
      (encodeOwnCommand L v shs senv x hm cc N R site σ apply data now fresh n q payload xs) := by
  have hL := h.sorted
  unfold encodeOwnCommand
  have hctx := avail_ownCommandContext h.prelude (avail_of_got h.data) hx.payload (senv.ownCommandContexts x hm)
  refine sound_bind (encodeOwnAdmit_sound hacc hx.payload _) fun _ _ => ?_
  refine sound_bind (encodeDecide_sound h senv hx (senv.ownCommandResults x hm) (senv.ownAfters x hm)
    (avail_ownAfter h.prelude hctx (avail_of_got h.data) (senv.ownAfters x hm)) hdec hens happ
    (ofSorted_ok (P := P) (ds := ds) (H := H) hctx) _ _ _ _ _) fun _ _ => ?_
  refine sound_bind (encodeOnResponse_sound h.events senv.events site hs hσ (ofSorted_ok (P := P) (ds := ds) (H := H)
    (avail_result h.prelude (avail_nil h.prelude N) hx.rejection R))) fun _ _ => ?_
  exact sound_bind (encodeEvents_sound h senv happ _ _ _ _ _ _) fun _ _ => trivial

theorem encodeOwnQuery_sound {shs : List (PendingShape T v.event)} (h : ServiceGot tb L P ds H v shs)
    (senv : ServiceEnv L P v shs) {x : OwnQueryV T v.data} (hx : QueryOk tb L P ds H v x)
    {qc : QueryCode L x} (hacc : RulesOk tb L P ds H qc.validates) (hres : CodeOk tb L P ds H _ qc.resolve) {Γ : List Ty}
    (site : StructureFreeSite T Γ (Ty.fn [x.result] (.list v.event))) (hs : SiteCodeOk tb L P ds H site.any)
    {σ : Codes L Γ} (hσ : CodesOk tb L P ds H Γ σ) {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)}
    (happ : CodeOk tb L P ds H _ apply) (data : Term (L.sort v.data)) (now : Term .int) (n q : Term .int) (payload : Term (L.sort x.payload))
    (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) (hm : x ∈ v.ownQueries) :
    Sound tb (fun _ => True)
      (encodeOwnQuery L v shs senv x hm qc site σ apply data now n q payload xs) := by
  unfold encodeOwnQuery
  refine sound_bind (encodeOwnAdmit_sound hacc hx.payload _) fun _ _ => ?_
  refine sound_bind (apply_sound hres ⟨ofSorted_ok (P := P) (ds := ds) (H := H)
    (avail_ownQueryContext h.prelude (avail_of_got h.data) hx.payload (senv.ownQueryContexts x hm)), trivial⟩ hx.result)
    fun _ hout => ?_
  refine sound_bind (encodeOnResponse_sound h.events senv.events site hs hσ hout) fun _ _ => ?_
  exact sound_bind (encodeEvents_sound h senv happ _ _ _ _ _ _) fun _ _ => trivial

theorem encodeOwnKind_sound {shs : List (PendingShape T v.event)} (h : ServiceGot tb L P ds H v shs)
    (senv : ServiceEnv L P v shs) (nR : Nat) {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)}
    (happ : CodeOk tb L P ds H _ apply) (data : Term (L.sort v.data)) (now : Term .int) (fresh n q : Term .int) (req : Term (.dt senv.dE)) (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines)
    (j : Nat) {key : OwnKey} (hk : key ∈ L.ownsOf v.event) :
    Sound tb (fun _ => True) (encodeOwnKind L P v shs senv nR apply data now fresh n q req xs j key hk) := by
  have hL := h.sorted
  have ho := h.owns key hk
  unfold OwnOk at ho
  unfold encodeOwnKind
  rw [(senv.owns key hk).2] at ho
  generalize (senv.owns key hk).1 = sh at ho ⊢
  cases sh with
  | command x hm Γ site _ =>
    obtain ⟨hx, hg, hs⟩ := ho
    refine sound_bind (commandCode_sound hx) fun _ ⟨h1, h2, h3⟩ => ?_
    exact sound_bind (encodeOwnCommand_sound h senv hx h1 h2 h3 site hs _ _ (capturedCodes_ok hg _ _ _ _) happ
      _ _ _ _ _ _ _ hm)
      fun _ _ => trivial
  | query x hm Γ site _ =>
    obtain ⟨hx, hg, hs⟩ := ho
    refine sound_bind (queryCode_sound hx) fun _ ⟨h1, h2⟩ => ?_
    exact sound_bind (encodeOwnQuery_sound h senv hx h1 h2 site hs (capturedCodes_ok hg _ _ _ _) happ _ _ _ _ _ _ hm)
      fun _ _ => trivial

theorem ownCodesT_sound {shs : List (PendingShape T v.event)} (h : ServiceGot tb L P ds H v shs) (senv : ServiceEnv L P v shs)
    {key : OwnKey} (hk : key ∈ L.ownsOf v.event) : Sound tb (fun _ => True) (ownCodesT L P v senv key hk) := by
  have ho := h.owns key hk
  unfold OwnOk at ho
  unfold ownCodesT
  rw [(senv.owns key hk).2] at ho
  generalize (senv.owns key hk).1 = sh at ho ⊢
  cases sh with
  | command x _ Γ site _ => exact sound_bind (commandCode_sound ho.1) fun _ _ => trivial
  | query x _ Γ site _ => exact sound_bind (queryCode_sound ho.1) fun _ _ => trivial

theorem sitesT_sound {shs : List (PendingShape T v.event)} (h : ServiceGot tb L P ds H v shs) (senv : ServiceEnv L P v shs) :
    Sound tb (fun _ => True) (sitesT L P v senv) := by
  unfold sitesT
  split
  · trivial
  · exact sound_bind (sound_mapM _ fun k _ => ownCodesT_sound h senv k.2) fun _ _ => trivial

theorem encodeOwnStep_sound {shs : List (PendingShape T v.event)} (h : ServiceGot tb L P ds H v shs)
    (senv : ServiceEnv L P v shs) {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : CodeOk tb L P ds H _ apply)
    (data : Term (L.sort v.data)) (now : Term .int) (fresh n q : Term .int) (req : Term (L.sort (.dsl .request [v.event]))) (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines)
    (K : RequestKeys L v.event) :
    Sound tb (fun _ => True) (encodeOwnStep L P live v shs senv K apply data now fresh n q req xs) := by
  unfold encodeOwnStep
  refine sound_bind (sound_mapM _ fun k _ => ?_) fun _ _ => trivial
  exact sound_bind (encodeOwnKind_sound h senv _ happ _ _ _ _ _ _ _ _ (K.mem_owns k))
    fun _ _ => trivial

end


section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {v : ServiceV T}
  {live : Option (List SiteId)}

theorem encodeSettle_sound {shs : List (PendingShape T v.event)} (h : ServiceGot tb L P ds H v shs)
    (senv : ServiceEnv L P v shs) {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : CodeOk tb L P ds H _ apply)
    (dflt : Term (L.sort (.dsl .request [v.event]))) (now : Term .int) : (fuel k : Nat) → (S : List (OwnSlot L v.event)) → (t : StepTerms L v shs) →
    Sound tb (fun _ => True) (encodeSettle L P live v shs senv apply dflt now fuel k S t)
  | 0, _, _, _ => trivial
  | f + 1, k, S, t => by
    simp only [encodeSettle]
    exact sound_bind (encodeOwnStep_sound h senv happ _ _ _ _ _ _ _ _) fun _ _ =>
      sound_bind (encodeSettle_sound h senv happ dflt now f (k + 1) _ _) fun _ _ => trivial

theorem instFitsT_sound {d e : Ty} {hdT : d.termCoded = true} :
    (ms : List (MachineV T d e)) → (∀ m ∈ ms, MachineGot tb L m ∧ MachineCodes tb L P ds H m) →
    (data : Term (L.sort d)) → Sound tb (fun _ => True) (instFitsT L hdT ms data)
  | [], _, _ => trivial
  | m :: ms, h, data => by
    have hm := h m (List.mem_cons_self ..)
    simp only [instFitsT]
    refine sound_bind hm.2.instances fun ⟨ic, _⟩ hin => ?_
    refine sound_bind (apply_sound hin ⟨ofSorted_ok (P := P) (ds := ds) (H := H) hm.1.data, trivial⟩ (avail_of_got hm.1.bag)) fun _ _ => ?_
    exact sound_bind (instFitsT_sound ms (fun m' hm' => h m' (List.mem_cons_of_mem _ hm')) data) fun _ _ => trivial

theorem encodeFinish_sound {shs : List (PendingShape T v.event)} (h : ServiceGot tb L P ds H v shs)
    (senv : ServiceEnv L P v shs) {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : CodeOk tb L P ds H _ apply)
    {inv : RulesCode L v.data} (hinv : RulesOk tb L P ds H inv) (now : Term .int) (fresh : Term .int) (pending : Term (L.sort (pendingTable shs)))
    (o : EventsOut L v shs) : Sound tb (fun _ => True) (encodeFinish L P live v shs senv apply inv now fresh pending o) := by
  have hL := h.sorted
  unfold encodeFinish
  refine sound_bind (encodeSettle_sound h senv happ _ _ _ _ _ _) fun _ _ => ?_
  refine sound_bind (encodePending_sound hL h.table _ _) fun _ _ => ?_
  refine sound_bind (encodeInvariants_sound hinv (avail_of_got h.data) _) fun _ _ => ?_
  exact sound_bind (encodeInstChecks_sound _ h.machines senv.machines _ _ _) fun _ _ =>
    sound_bind (instFitsT_sound _ h.machines _) fun _ _ => trivial

theorem encodeCommand_sound {shs : List (PendingShape T v.event)} (h : ServiceGot tb L P ds H v shs)
    (senv : ServiceEnv L P v shs) {x : CommandV T v.data v.event v.caller} (hx : CommandOk tb L P ds H v x)
    {ce : CommandEnv L v x} (hacc : RulesOk tb L P ds H ce.code.validates) (hdec : CodeOk tb L P ds H _ ce.code.decide)
    (hens : RulesOk tb L P ds H ce.code.ensures) {fin : ServiceCode L v} (happ : CodeOk tb L P ds H _ fin.apply)
    (hinv : RulesOk tb L P ds H fin.invariants) (S : SymState L v shs) (caller : Term (L.sort v.caller)) (payload : Term (L.sort x.payload)) (hm : x ∈ v.commands) :
    Sound tb (fun _ => True) (encodeCommand L P live v shs senv x hm ce fin S caller payload) := by
  have hL := h.sorted
  unfold encodeCommand encodeCommandWith
  have hctx := avail_commandContext h.prelude (avail_of_got h.data) (avail_of_got h.caller) hx.payload (senv.commandContexts x hm)
  refine sound_bind (encodeAdmit_sound hL hacc (avail_of_got h.caller) hx.payload _ _ _) fun _ _ => ?_
  refine sound_bind (encodeDecide_sound h senv hx (senv.commandResults x hm) (senv.afters x hm)
    (avail_after h.prelude hctx (avail_of_got h.data) (senv.afters x hm)) hdec hens happ
    (ofSorted_ok (P := P) (ds := ds) (H := H) hctx) _ _ _ _ _) fun _ _ => ?_
  exact sound_bind (encodeFinish_sound h senv happ hinv _ _ _ _) fun _ _ => trivial

theorem encodeWrap_sound {i : Fin v.subscriptions.length} {w : Code L (Ty.fn [(v.subscriptions.get i).event] v.event)}
    (hw : CodeOk tb L P ds H _ w) (hu : Avail tb L (v.subscriptions.get i).event) (he : Avail tb L v.event) (value : Term (L.sort (v.subscriptions.get i).event))
    {tys : TermTys v} : Sound tb (fun _ => True) (encodeWrap tys w value) := by
  unfold encodeWrap
  refine sound_bind (apply_sound hw ⟨ofSorted_ok (P := P) (ds := ds) (H := H) hu, trivial⟩ he) fun _ _ => ?_
  exact trivial

theorem encodeEvent_sound {shs : List (PendingShape T v.event)} (h : ServiceGot tb L P ds H v shs)
    (senv : ServiceEnv L P v shs) {fin : ServiceCode L v} (ha : CodeOk tb L P ds H _ fin.apply)
    (hn : RulesOk tb L P ds H fin.invariants) {i : Fin v.subscriptions.length}
    {w : Code L (Ty.fn [(v.subscriptions.get i).event] v.event)} (hw : CodeOk tb L P ds H _ w) (S : SymState L v shs) (value : Term (L.sort (v.subscriptions.get i).event)) :
    Sound tb (fun _ => True) (encodeEvent L P live v shs senv fin w S value) := by
  unfold encodeEvent encodeEventWith
  refine sound_bind (encodeWrap_sound hw (h.subscriptions i).1 (avail_of_got h.event) _) fun _ _ => ?_
  refine sound_bind (encodeEvents_sound h senv ha _ _ _ _ _ _) fun _ _ => ?_
  exact sound_bind (encodeFinish_sound h senv ha hn _ _ _ _) fun _ _ => trivial

end


section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {v : ServiceV T}
  {live : Option (List SiteId)}

structure ResponseOk (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite)
    {e : Ty} (sh : PendingShape T e) : Prop where
  responseΓ : Got tb L (.tuple sh.responseΓ)
  ensuresΓ : Got tb L (.tuple sh.ensuresΓ)
  payload : Avail tb L sh.payload
  response : Avail tb L (responseTy sh.result sh.rejection)
  onResponse : SiteCodeOk tb L P ds H sh.onResponse.any
  ensures : ∀ s ∈ sh.ensures.get?, SiteCodeOk tb L P ds H s.2.any

theorem ensuresTerm_sound {e : Ty}
    {sh : PendingShape T e} (ha : ResponseOk tb L P ds H sh) (E : Found L (.tuple sh.ensuresΓ)) (de k : Nat) (entry : Term (.dt de))
    {vc : Code L (responseTy sh.result sh.rejection)} (hvc : CodeOk tb L P ds H _ vc) {hi : sh.payload.termCoded = true} :
    Sound tb (fun _ => True) (ensuresTerm L sh hi E de k entry vc) := by
  unfold ensuresTerm
  split
  · trivial
  · rename_i Γ es hes
    have hg : Got tb L (.tuple Γ) := by
      have h := ha.ensuresΓ
      rwa [ExternalShape.ensuresΓ, Ensures.capturedΓ_of_get? hes] at h
    refine sound_bind (ha.ensures ⟨Γ, es⟩ (by simp [hes]) _ (capturedCodes_ok hg _ _ _ _)) fun _ hoe => ?_
    exact sound_bind (apply_sound hoe ⟨ofSorted_ok (P := P) (ds := ds) (H := H) ha.payload, hvc, trivial⟩ avail_bool) fun _ _ => trivial

theorem encodeResponse_sound {shs : List (PendingShape T v.event)} (h : ServiceGot tb L P ds H v shs)
    (k : Nat) {sh : PendingShape T v.event} (ha : ResponseOk tb L P ds H sh) (senv : ServiceEnv L P v shs) (j : Fin senv.nT)
    {fin : ServiceCode L v} (happ : CodeOk tb L P ds H _ fin.apply) (hinv : RulesOk tb L P ds H fin.invariants) (S : SymState L v shs)
    (to : Term .int) (value : Term (L.sort (responseTy sh.result sh.rejection))) {hm : sh ∈ shs} {hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true} :
    Sound tb (fun _ => True) (encodeResponse L P live shs k sh hm hsh senv j fin S to value) := by
  unfold encodeResponse encodeResponseWith
  refine sound_bind (encodeOnResponse_sound h.events senv.events sh.onResponse ha.onResponse (capturedCodes_ok ha.responseΓ _ _ _ _)
    (ofSorted_ok (P := P) (ds := ds) (H := H) ha.response)) fun _ _ => ?_
  refine sound_bind (ensuresTerm_sound ha _ _ _ _ (ofSorted_ok (P := P) (ds := ds) (H := H) ha.response)) fun _ _ => ?_
  refine sound_bind (encodeEvents_sound h senv happ _ _ _ _ _ _) fun _ _ => ?_
  exact sound_bind (encodeFinish_sound h senv happ hinv _ _ _ _) fun _ _ => trivial

end


section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {d e : Ty}

theorem encodeTimers_sound {m : MachineV T d e} (h : MachineGot tb L m) (me : MachineEnv L m)
    {tc : Code L (Ty.fn [Ty.timerContext d m.key m.state] (Ty.option (Ty.timer m.state)))} (htc : CodeOk tb L P ds H _ tc)
    (tbl : Term (L.sort m.table)) (data : Term (L.sort d)) : Sound tb (fun _ => True) (encodeTimers L m me tc tbl data) := by
  unfold encodeTimers
  refine sound_bind (sound_mapM _ fun ⟨f, key, st⟩ _ => ?_) fun _ _ => trivial
  simp only [timerSlot]
  refine sound_bind (ctorOf_sound h.tctx _ _) fun _ _ => ?_
  refine sound_bind (apply_sound htc ⟨h.tctx, trivial⟩ (avail_of_got h.timer)) fun _ _ => ?_
  exact trivial

theorem encodeFire_sound (hL : SortedLayout L) {m : MachineV T d e} (h : MachineGot tb L m) (me : MachineEnv L m)
    {fx : Code L (Ty.fn [Ty.machineContext d m.key m.state] (.list (.dsl .request [e])))} (hfx : CodeOk tb L P ds H _ fx)
    (St : List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))) (kc? : Option (Code L m.key)) (data : Term (L.sort d))
    (now : Term .int) :
    Sound tb (fun _ => True) (encodeFire L m me fx St kc? data now) := by
  unfold encodeFire
  refine sound_bind (listOf_sound hL [] (avail_of_got h.request)) fun _ _ => ?_
  refine sound_bind (sound_mapM _ fun ⟨⟨f, key, entry⟩, tm⟩ _ => ?_) fun _ _ => trivial
  simp only [fireAt]
  refine sound_bind (p := fun _ => True) ?_ fun _ _ => ?_
  · unfold firesT
    cases kc? with
    | none => trivial
    | some kc =>
      exact sound_bind (eqCode_sound hL _ _
        (ofSorted_ok (P := P) (ds := ds) (H := H) (avail_of_got h.key)) h.key.within) fun _ _ => trivial
  refine sound_bind (instContextT_sound h _ _ _ _) fun _ _ => ?_
  refine sound_bind (apply_sound hfx ⟨h.context, trivial⟩ (avail_of_got h.request)) fun _ _ => ?_
  exact trivial

theorem timersAll_sound :
    (ms : List (MachineV T d e)) → (∀ m ∈ ms, MachineGot tb L m ∧ MachineCodes tb L P ds H m) →
    (mes : PerMachine (MachineEnv L) ms) → (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (data : Term (L.sort d)) →
    Sound tb (fun _ => True) (timersAll L ms mes xs data)
  | [], _, .nil, .nil, _ => trivial
  | m :: ms, h, .cons me mes, .cons x xs, data => by
    have hm := h m (by simp)
    simp only [timersAll]
    refine sound_bind hm.2.timer fun _ htc => ?_
    exact sound_bind (encodeTimers_sound hm.1 me htc _ _) fun _ _ =>
      sound_bind (timersAll_sound ms (fun m' hm' => h m' (by simp [hm'])) mes xs _) fun _ _ => trivial

theorem encodeFires_sound (hL : SortedLayout L) :
    (ms : List (MachineV T d e)) → (∀ m ∈ ms, MachineGot tb L m ∧ MachineCodes tb L P ds H m) →
    (mes : PerMachine (MachineEnv L) ms) →
    (tmss : PerMachine (fun m => List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))) ms) → (tm : Option ((j : Fin ms.length) × Term (L.sort (ms.get j).key))) →
    (data : Term (L.sort d)) → (now : Term .int) → Sound tb (fun _ => True) (encodeFires L ms mes tmss tm data now)
  | [], _, .nil, .nil, _, _, _ => trivial
  | m :: ms, h, .cons me mes, .cons tms tmss, tm, data, now => by
    have hm := h m (by simp)
    simp only [encodeFires]
    refine sound_bind hm.2.entry fun _ hfx => ?_
    exact sound_bind (encodeFire_sound hL hm.1 me hfx _ _ _ _) fun _ _ =>
      sound_bind (encodeFires_sound hL ms (fun m' hm' => h m' (by simp [hm'])) mes tmss _ _ _) fun _ _ => trivial

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {v : ServiceV T}
  {live : Option (List SiteId)}

theorem encodeClock_sound {shs : List (PendingShape T v.event)} (h : ServiceGot tb L P ds H v shs)
    (senv : ServiceEnv L P v shs) {fin : ServiceCode L v} (happ : CodeOk tb L P ds H _ fin.apply)
    (hinv : RulesOk tb L P ds H fin.invariants) (S : SymState L v shs) (time : Term .int) (tm : Option ((j : Fin v.machines.length) × Term (L.sort (v.machines.get j).key))) :
    Sound tb (fun _ => True) (encodeClock L P live v shs senv fin S time tm) := by
  unfold encodeClock encodeClockWith
  refine sound_bind (timersAll_sound _ h.machines senv.machines _ _) fun _ _ => ?_
  refine sound_bind (encodeFires_sound h.sorted _ h.machines senv.machines _ _ _ _)
    fun _ _ => ?_
  exact sound_bind (encodeFinish_sound h senv happ hinv _ _ _ _) fun _ _ => trivial

end


section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {v : ServiceV T}
  {live : Option (List SiteId)}

theorem serviceCode_sound {shs : List (PendingShape T v.event)} (h : ServiceGot tb L P ds H v shs) :
    Sound tb (fun p => CodeOk tb L P ds H _ p.apply ∧ RulesOk tb L P ds H p.invariants) (ServiceCode.of L v) := by
  unfold ServiceCode.of
  exact sound_bind h.apply fun _ happ => sound_bind h.invariants fun _ hinv => ⟨happ, hinv⟩

theorem commandEnv_sound {x : CommandV T v.data v.event v.caller} (hx : CommandOk tb L P ds H v x)
    (hc : v.caller.within tb = true) :
    Sound tb (fun p => RulesOk tb L P ds H p.1.code.validates ∧ CodeOk tb L P ds H _ p.1.code.decide ∧
      RulesOk tb L P ds H p.1.code.ensures) (CommandEnv.of L v x) := by
  unfold CommandEnv.of
  exact sound_bind (commandCode_sound hx) fun _ h => sound_bind (sound_need_unencodable hc) fun _ _ => h

theorem queryEnv_sound {q : QueryV T v.data v.caller} (hq : QueryOk tb L P ds H v q) (hc : v.caller.within tb = true) :
    Sound tb (fun p => RulesOk tb L P ds H p.1.code.validates ∧ CodeOk tb L P ds H _ p.1.code.resolve) (QueryEnv.of L q) := by
  unfold QueryEnv.of
  exact sound_bind (queryCode_sound hq) fun _ h => sound_bind (sound_need_unencodable hc) fun _ _ => h

theorem encodeStep_sound (h : ServiceGot tb L P ds H v (shapes v))
    (hans : ∀ sh ∈ shapes v, ResponseOk tb L P ds H sh) (senv : ServiceEnv L P v (shapes v))
    (S : SymState L v (shapes v)) (inp : SymInput L v (shapes v) senv.nT) :
    Sound tb (fun _ => True) (encodeStep L P v senv S inp) := by
  unfold encodeStep encodeStepWith
  refine sound_bind (serviceCode_sound h) fun fin ⟨happ, hinv⟩ => ?_
  cases inp with
  | command i caller payload =>
    have hx := h.commands _ (List.get_mem v.commands i)
    refine sound_bind (commandEnv_sound hx h.caller.within) fun _ ⟨h1, h2, h3⟩ => ?_
    exact sound_bind (encodeCommand_sound h senv hx h1 h2 h3 happ hinv _ _ _ (List.get_mem v.commands i)) fun ⟨_, _⟩ _ =>
      sound_bind (sitesT_sound h senv) fun _ _ => trivial
  | query i caller payload =>
    have hq := h.queries _ (List.get_mem v.queries i)
    refine sound_bind (queryEnv_sound hq h.caller.within) fun _ ⟨h1, h2⟩ => ?_
    exact sound_bind (encodeQuery_sound h.sorted h.prelude _ _ _ _ h1 h2 (avail_of_got h.caller) hq.payload hq.result
      (avail_of_got h.data) _ _ _) fun _ _ => trivial
  | response k j to value =>
    exact sound_bind (encodeResponse_sound h k (hans _ (List.getElem_mem k.2)) senv j happ hinv _ _ _) fun ⟨_, _⟩ _ =>
      sound_bind (sitesT_sound h senv) fun _ _ => trivial
  | unmatched t to value => trivial
  | event i value =>
    refine sound_bind (h.subscriptions i).2 fun _ hw => ?_
    exact sound_bind (encodeEvent_sound h senv happ hinv hw _ _) fun ⟨_, _⟩ _ =>
      sound_bind (sitesT_sound h senv) fun _ _ => trivial
  | clock | timer =>
    exact sound_bind (encodeClock_sound h senv happ hinv _ _ _) fun ⟨_, _⟩ _ =>
      sound_bind (sitesT_sound h senv) fun _ _ => trivial

end


section
variable (v : ServiceV T) {bnd : BoundsV T Nat v.data}

theorem avail_use (hw : ∀ t ∈ useTys v (Layout.kindsOf ks v), t.within tb = true) {t : Ty}
    (ht : t ∈ useTys v (Layout.kindsOf ks v)) : Avail tb (Layout.ofService ks v bnd) t := ⟨hw t ht, fun hs =>
  ofService_has v bnd t (List.mem_filter.2 ⟨List.mem_append_right _ ht, sortable_of_sorted t hs⟩)⟩

theorem avail_stepTy (hw : ∀ t ∈ stepTys v, t.within tb = true) {t : Ty} (ht : t ∈ stepTys v) :
    Avail tb (Layout.ofService ks v bnd) t := ⟨hw t ht, fun hs =>
  ofService_has v bnd t (List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_append_left _ ht), sortable_of_sorted t hs⟩)⟩

theorem got_of_avail {L : Layout} {t : Ty} (h : Avail tb L t) (hs : t.sorted = true) : Got tb L t := ⟨h hs, hs, h.within⟩

theorem count_ofService {t : Ty} {x : Nat × Nat} (h : (Layout.ofService ks v bnd).find? t = some x) :
    x.2 = Layout.requestSlots (stepSlots v bnd (heldColls v) (reachLits v) (reachCaps v)) (Layout.kindsOf ks v) t := by
  have := ofService_count (ks := ks) v bnd (t := t) (by simp [h])
  simpa [Layout.count, h] using this

end



theorem kinds_owner {v : ServiceV T} {P : List (AnySite T)} {rs : ExternalShape T v.event}
    (hrs : rs ∈ externalShapesAt v.declared v.event P) : ∃ x, rs.key.owner v.declared = some x := by
  simp only [externalShapesAt, List.mem_flatMap] at hrs
  obtain ⟨⟨x0, d0⟩, hd0, hrs⟩ := hrs
  cases d0 with
  | externalCommand n i o j =>
    simp only [List.mem_filterMap] at hrs
    obtain ⟨⟨aΓ, a⟩, -, hrs⟩ := hrs
    split at hrs
    · obtain rfl := Option.some.inj hrs
      cases hown : (ExternalShape.key _ : ExternalKey).owner v.declared with
      | none =>
        simp only [ExternalKey.owner, Step.requestOwner] at hown
        rw [Option.map_eq_none_iff, List.find?_eq_none] at hown
        exact absurd (hown _ hd0) (by simp [ExternalShape.key, Step.requestDeclaredBy, HandleKey.same_iff, DeclaredV.key, DeclaredV.kind,
          DeclaredV.handle, DeclaredV.types])
      | some x1 => exact ⟨x1, rfl⟩
    · cases hrs
  | externalQuery n i o f =>
    obtain ⟨s1, -, hrs⟩ := List.mem_flatMap.1 hrs
    obtain ⟨⟨aΓ, a⟩, -, hrs⟩ := List.mem_filterMap.1 hrs
    split at hrs
    · obtain rfl := Option.some.inj hrs
      cases hown : (ExternalShape.key _ : ExternalKey).owner v.declared with
      | none =>
        simp only [ExternalKey.owner, Step.requestOwner] at hown
        rw [Option.map_eq_none_iff, List.find?_eq_none] at hown
        exact absurd (hown _ hd0) (by simp [ExternalShape.key, Step.requestDeclaredBy, HandleKey.same_iff, DeclaredV.key, DeclaredV.kind,
          DeclaredV.handle, DeclaredV.types])
      | some x1 => exact ⟨x1, rfl⟩
    · cases hrs
  | command _ | query _ | ownCommand _ | ownQuery _ | topic _ _ => simp at hrs

theorem ownersOk_ofService (v : ServiceV T) {bnd : BoundsV T Nat v.data} :
    ∀ key ∈ (Layout.ofService ks v bnd).externalsOf v.event, (key.owner v.declared).isSome = true := by
  intro key hk
  simp only [Layout.externalsOf, List.mem_filter] at hk
  obtain ⟨hk, hev⟩ := hk
  rw [(allSorted_ofService v).2.1] at hk
  simp only [Layout.kindsOf] at hk
  rw [mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter] at hk
  obtain ⟨e, -, hk⟩ := List.mem_flatMap.1 hk.1
  obtain ⟨rs, hrs, rfl⟩ := List.mem_map.1 hk
  obtain rfl : e = v.event := eq_of_same hev
  exact Option.isSome_iff_exists.2 (kinds_owner hrs)


theorem ownShape_command {v : ServiceV T} {P : List (AnySite T)} {key : OwnKey} {x : OwnCommandV T v.data v.event}
    {hx : x ∈ v.ownCommands} {Γ : List Ty} {site : StructureFreeSite T Γ (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))}
    {htys : key.stepTys = [Ty.nil, Ty.result Ty.nil x.rejection, .tuple Γ]}
    (h : ownShape v P key = some (.command x hx Γ site htys)) :
    site.any ∈ P ∧
      ∃ e n i a, key = .command e n i x.rejection a ∧ Γ = a.Γ ∧ site.site = a.site := by
  cases key with
  | command e n i j a =>
    unfold ownShape at h
    dsimp only at h
    revert h
    generalize Step.ownCommand (v := v) n i j = ox
    intro h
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
      exact ⟨hm, e, n, i, a, by rw [hj], hΓ, hsite⟩
  | query e n i o a =>
    unfold ownShape at h
    dsimp only at h
    revert h
    generalize Step.ownQuery (v := v) n i o = ox
    intro h
    cases ox with
    | none => dsimp only at h; cases h
    | some xx =>
      dsimp only at h
      split at h <;> cases h

theorem ownShape_query {v : ServiceV T} {P : List (AnySite T)} {key : OwnKey} {x : OwnQueryV T v.data}
    {hx : x ∈ v.ownQueries} {Γ : List Ty} {site : StructureFreeSite T Γ (Ty.fn [x.result] (.list v.event))}
    {htys : key.stepTys = [.tuple Γ]}
    (h : ownShape v P key = some (.query x hx Γ site htys)) :
    site.any ∈ P ∧
      ∃ e n i o a, key = .query e n i o a ∧ Γ = a.Γ ∧ site.site = a.site := by
  cases key with
  | query e n i o a =>
    unfold ownShape at h
    dsimp only at h
    revert h
    generalize Step.ownQuery (v := v) n i o = ox
    intro h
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
      exact ⟨hm, e, n, i, o, a, rfl, hΓ, hsite⟩
  | command e n i j a =>
    unfold ownShape at h
    dsimp only at h
    revert h
    generalize Step.ownCommand (v := v) n i j = ox
    intro h
    cases ox with
    | none => dsimp only at h; cases h
    | some xx =>
      dsimp only at h
      split at h <;> cases h


theorem shapes_wire {v : ServiceV T} {sh : PendingShape T v.event} (h : sh ∈ shapes v) :
    sh.payload ∈ v.wireTys ∧ sh.result ∈ v.wireTys ∧ ∀ j ∈ sh.rejection, j ∈ v.wireTys := by
  replace h := allShapes_of_mem h
  simp only [allShapes, List.mem_flatMap] at h
  obtain ⟨⟨ks, snd, sites⟩, -, h⟩ := h
  split at h
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
    simp only [externalShapes, externalShapesAt, List.mem_flatMap] at hr
    obtain ⟨⟨o, d⟩, hd, hr⟩ := hr
    have hw : ∀ t ∈ d.types, t ∈ v.wireTys := fun t ht => by
      simp only [ServiceIn.wireTys]
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨(o, d), hd, ?_⟩))
      cases d <;> simp_all [DeclaredV.types]
    cases d with
    | externalCommand n i o' j =>
      obtain ⟨⟨aΓ, a⟩, -, hr⟩ := List.mem_filterMap.1 hr
      split at hr
      · cases hr; exact ⟨hw _ (by simp [DeclaredV.types]), hw _ (by simp [DeclaredV.types]),
          fun _ hj => hw _ (by cases hj; simp [DeclaredV.types])⟩
      · cases hr
    | externalQuery n i o' f =>
      obtain ⟨_, -, hr⟩ := List.mem_flatMap.1 hr
      obtain ⟨⟨aΓ, a⟩, -, hr⟩ := List.mem_filterMap.1 hr
      split at hr
      · cases hr; exact ⟨hw _ (by simp [DeclaredV.types]), hw _ (by simp [DeclaredV.types]), nofun⟩
      · cases hr
    | command | query | ownCommand | ownQuery | topic => simp at hr
  · simp at h

mutual
theorem sorted_of_encodes : (t : Ty) → t.encodes = true → t.sorted = true
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .list t, he | .bag t, he => by
    simp only [Ty.encodes] at he
    simpa only [Ty.sorted] using sorted_of_encodes t he
  | .tuple ts, he => by
    simp only [Ty.encodes] at he
    simpa only [Ty.sorted] using sorteds_of_encodess ts he
  | .adt i _ vs, he => by
    by_cases hi : i = PreludeTy.nil.index
    · subst hi
      simp only [Ty.encodes, ↓reduceIte] at he
      split at he
      · rfl
      · cases he
    simp only [Ty.encodes, hi, ↓reduceIte, Bool.and_eq_true] at he
    simpa only [Ty.sorted] using sortedss_of_encodesAlts vs he.2
  | .table k v, he => by
    simp only [Ty.encodes, Bool.and_eq_true] at he
    simp only [Ty.sorted, Bool.and_eq_true]
    exact ⟨sorted_of_encodes k he.1, sorted_of_encodes v he.2⟩
  | .fn .., he | .param _, he | .dsl .., he => by simp [Ty.encodes] at he
theorem sorteds_of_encodess : (ts : List Ty) → Ty.encodess ts = true → Ty.sorteds ts = true
  | [], _ => rfl
  | t :: ts, he => by
    simp only [Ty.encodess, Bool.and_eq_true] at he
    simp only [Ty.sorteds, Bool.and_eq_true]
    exact ⟨sorted_of_encodes t he.1, sorteds_of_encodess ts he.2⟩
theorem sortedss_of_encodesAlts : (vs : List (Alt Ty)) → Ty.encodesAlts vs = true → Ty.sortedss vs = true
  | [], _ => rfl
  | ⟨_, fs⟩ :: vs, he => by
    simp only [Ty.encodesAlts, Bool.and_eq_true] at he
    simp only [Ty.sortedss, Bool.and_eq_true]
    exact ⟨sortedFields_of_encodeFields fs he.1.2, sortedss_of_encodesAlts vs he.2⟩
theorem sortedFields_of_encodeFields : (ts : List (Field Ty)) → Ty.encodeFields ts = true → Ty.sortedFields ts = true
  | [], _ => rfl
  | ⟨_, t⟩ :: ts, he => by
    simp only [Ty.encodeFields, Bool.and_eq_true] at he
    simp only [Ty.sortedFields, Bool.and_eq_true]
    exact ⟨sorted_of_encodes t he.1, sortedFields_of_encodeFields ts he.2⟩
end

theorem _root_.Tazuna.Ir.Checked.termTys {P : List (AnySite T)} {v : ServiceV T} (hk : Checked P v) : TermTys v := by
  have hs := stateTysOk_iff.1 hk.stateTysOk
  have hw : ∀ t ∈ v.wireTys, t.termCoded = true := fun t ht => by
    have h := hk.wire
    simp only [ServiceIn.wireOk, List.all_eq_true, Bool.and_eq_true] at h
    exact Ty.termCoded_of_comparable (h t ht).2
  have hl : ∀ what t, (what, t) ∈ v.lineTypes → t.termCoded = true := fun _ _ h => hw _ (ServiceIn.wire_of_line h)
  refine ⟨Ty.termCoded_of_comparable (comparable_of_embeddable _ hs.1.1),
    Ty.termCoded_of_comparable (comparable_of_embeddable _ hs.2.2.2.2.1.1),
    Ty.termCoded_of_comparable (comparable_of_embeddable _ hs.2.2.2.2.2.1),
    fun m hm => Ty.termCoded_of_comparable (hk.machinesComparable m hm).1,
    fun x hx => hl (x.name ++ " payload") _ ?_, fun q hq => ⟨hl (q.name ++ " payload") _ ?_, hl (q.name ++ " result") _ ?_⟩,
    fun x hx => hl (x.name ++ " payload") _ ?_, fun q hq => ⟨hl (q.name ++ " payload") _ ?_, hl (q.name ++ " result") _ ?_⟩,
    fun sub hsub => hw _ ?_, fun sh hsh => ⟨hw _ (shapes_wire hsh).1, hw _ (shapes_wire hsh).2.1⟩⟩
  · simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inl (.inr ⟨x, hx, by simp⟩)))
  · simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inr ⟨q, hq, by simp⟩))
  · simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inr ⟨q, hq, by simp⟩))
  · simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨x, hx, by simp⟩)
  · simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]; exact .inr ⟨q, hq, by simp⟩
  · simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]; exact .inr ⟨q, hq, by simp⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hsub)))

section
variable {c : CheckedSpec T} {v : ServiceV T} {bnd : BoundsV T Nat v.data} (hv : v ∈ c.spec.services)
include hv

theorem Closure.uses_sub {t : Ty} {f : Closure T t} (hf : f.asSite ∈ c.P) : ∀ s ∈ f.uses sitesC, s ∈ c.P := by
  have h := sites_spec c hv _ hf
  exact usesSites_of_defsOk h.2.2 h.1

theorem rootFuns_site : ∀ r ∈ rootFuns v, r.2.asSite ∈ c.P := rootFuns_reach (c.checked v hv).reach

theorem rootFuns_sub : ∀ r ∈ rootFuns v, ∀ s ∈ r.2.uses sitesC, s ∈ c.P :=
  fun r hr => Closure.uses_sub hv (rootFuns_site hv r hr)

theorem rootFuns_named : ∀ r ∈ rootFuns v, ∀ h ∈ r.2.uses handlesC, h.Named c.spec := by
  intro r hr h hh
  have hs := sites_spec c hv _ (rootFuns_site hv r hr)
  simp only [Closure.uses, ExprAt.uses, ExprAt.usesWith, handlesC, List.mem_append, List.mem_flatMap] at hh
  rcases hh with hh | ⟨i, -, hh⟩
  · exact c.handles h (hs.2.1 h hh).1
  · exact c.handles h (hs.2.2.2 h (Defs.uses_sub handlesC _ i.2 h hh)).1

theorem _root_.Tazuna.Ir.CheckedSpec.runnable : Runnable v :=
  runnable_of_checked (c.checked v hv) hv (rootFuns_named hv)

theorem own_root {key : OwnKey} (hk : key ∈ (Layout.kindsOf ks v).owns) {Γ : List Ty} {t : Ty}
    {site : StructureFreeSite T Γ t} (hm : site.any ∈ c.P) (hsite : site.site = key.response.site) :
    ∃ r ∈ rootFuns v, site.any ∈ r.2.uses sitesC := by
  have chk := c.checked v hv
  simp only [Layout.kindsOf] at hk
  rw [mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter] at hk
  obtain ⟨r, hr, hk⟩ := List.mem_flatMap.1 hk.1
  obtain ⟨w, -, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨h, -, hk⟩ := List.mem_flatMap.1 hk
  refine ⟨r, hr, ?_⟩
  have hfin : ∀ {u : Ty} {s' : (Γ : List Ty) × StructureFreeSite T Γ u}, s' ∈ sitesOf (w.sitesIn (r.2.uses sitesC)) u →
      s'.2.site = key.response.site → site.any ∈ r.2.uses sitesC := by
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

theorem ownShape_some {key : OwnKey} (hk : key ∈ (Layout.kindsOf ks v).owns) (hev : (Ty.same key.event v.event).isSome = true) :
    ownShape v c.P key ≠ none := by
  have chk := c.checked v hv
  simp only [Layout.kindsOf] at hk
  rw [mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter] at hk
  obtain ⟨r, hr, hk⟩ := List.mem_flatMap.1 hk.1
  obtain ⟨w, hw, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨h, hh, hk⟩ := List.mem_flatMap.1 hk
  have hl := chk.sends h (List.mem_flatMap.2 ⟨r, hr, List.mem_flatMap.2 ⟨w, hw, hh⟩⟩)
  have hsub : ∀ s ∈ w.sitesIn (r.2.uses sitesC), s ∈ c.P := fun s hs => rootFuns_sub hv r hr _ (sitesIn_sub hs)
  unfold ownKeys at hk
  split at hk
  · rename_i n _ e i j
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hk
    simp only [OwnKey.event] at hev
    have he := eq_of_same hev
    subst he
    simp only [ServiceIn.lists] at hl
    obtain ⟨x0, hx0, hp⟩ := List.any_eq_true.1 hl
    obtain ⟨⟨x, hx⟩, ex⟩ := Option.isSome_iff_exists.1 (ownCommand_isSome
      ⟨x0, hx0, (HandleSite.names_ownCommand.1 hp).1, (HandleSite.names_ownCommand.1 hp).2.1,
        (HandleSite.names_ownCommand.1 hp).2.2⟩)
    unfold ownShape
    simp only [ex]
    obtain ⟨-, -, hj⟩ := hx
    subst hj
    split
    · simp
    · rename_i hn; exact absurd hn (siteFor_of_mem (sitesOf_mono hsub hs'))
  · rename_i n _ i o
    obtain ⟨e, -, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hk
    simp only [OwnKey.event] at hev
    have he := eq_of_same hev
    subst he
    simp only [ServiceIn.lists] at hl
    obtain ⟨x0, hx0, hp⟩ := List.any_eq_true.1 hl
    obtain ⟨⟨x, hx⟩, ex⟩ := Option.isSome_iff_exists.1 (ownQuery_isSome
      ⟨x0, hx0, (HandleSite.names_ownQuery.1 hp).1, (HandleSite.names_ownQuery.1 hp).2.1,
        (HandleSite.names_ownQuery.1 hp).2.2⟩)
    unfold ownShape
    simp only [ex]
    obtain ⟨-, -, ho⟩ := hx
    subst ho
    split
    · simp
    · rename_i hn; exact absurd hn (siteFor_of_mem (sitesOf_mono hsub hs'))
  · cases hk

theorem ownKey_rejection {e : Ty} {n : HandleName} {i j : Ty} {a : SiteKey}
    (hk : OwnKey.command e n i j a ∈ (Layout.kindsOf ks v).owns) : ∃ x ∈ v.ownCommands, j = x.rejection := by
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
    simp only [ServiceIn.lists] at hl
    obtain ⟨x, hx, hp⟩ := List.any_eq_true.1 hl
    exact ⟨x, hx, (HandleSite.names_ownCommand.1 hp).2.2.symm⟩
  · obtain ⟨_, -, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨_, -, he⟩ := List.mem_map.1 hk
    cases he
  · cases hk

theorem ownKey_response {key : OwnKey} (hk : key ∈ (Layout.kindsOf ks v).owns) :
    (Ty.tuple key.response.Γ).within T.length = true := by
  simp only [Layout.kindsOf] at hk
  rw [mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter] at hk
  obtain ⟨r, hr, hk⟩ := List.mem_flatMap.1 hk.1
  obtain ⟨w, -, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨h, -, hk⟩ := List.mem_flatMap.1 hk
  have hfin : ∀ {u : Ty} {s' : (Γ : List Ty) × StructureFreeSite T Γ u}, s' ∈ sitesOf (w.sitesIn (r.2.uses sitesC)) u →
      (Ty.tuple s'.1).within T.length = true := fun hs' =>
    c.tys.sites _ (rootFuns_sub hv r hr _ (mem_sitesOf.1 (sitesOf_mono (fun _ h => sitesIn_sub h) hs')))
  unfold ownKeys at hk
  split at hk
  · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hk
    exact hfin hs'
  · obtain ⟨_, -, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hk
    exact hfin hs'
  · cases hk

theorem shape_within {sh : PendingShape T v.event} (hsh : sh ∈ shapes v) :
    (∀ t ∈ sh.fields, t.within T.length = true) ∧ (responseTy sh.result sh.rejection).within T.length = true := by
  have hw := c.within v hv
  have hin := shapes_inSites (c.checked v hv).reach hsh
  obtain ⟨⟨ks, snd, S⟩, hS, hks, -, xd, hxd, hinp⟩ := shapes_from (allShapes_of_mem hsh)
  refine ⟨fun t ht => ?_, ?_⟩
  · simp only [PendingShape.fields, ExternalShape.fields, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · rw [hks]
      simp only [requesterShapes, List.mem_append, List.mem_map] at hS
      rcases hS with ⟨m, hm, he⟩ | ⟨x, hx, he⟩ <;> cases he
      · simp [(hw.decl.machines m hm).1]
      · simp
    · exact (hw.declared xd hxd).wire _ hinp
    · rcases sh.ensures.capturedΓ_cases with he | ⟨s, hs, he⟩
      · simp [ExternalShape.ensuresΓ, he]
      · simp only [ExternalShape.ensuresΓ]; rw [he]; exact c.tys.sites _ (hin.2 s hs)
    · exact c.tys.sites _ hin.1
  · have := site_within c hin.1 _ (List.mem_append_right _ (List.mem_append_left _ (ExprAt.tys_head _)))
    exact (Ty.within_fn.1 this).1 _ (by simp)

theorem pendingTable_within : (pendingTable (shapes v)).within (T.length + 1) = true := by
  simp only [pendingTable, pendingEntry, Ty.within_table, Ty.within_dsl, Ty.within_adt, List.not_mem_nil,
    false_imp_iff, implies_true, true_and]
  refine ⟨Nat.lt_succ_self _, fun a ha t ht => ?_⟩
  obtain ⟨sh, hsh, rfl⟩ := List.mem_map.1 ha
  exact Ty.within_mono (Nat.le_succ _) t
    ((shape_within hv hsh).1 t (by simpa [PendingShape.alt, Alt.tys, Fields.positional] using ht))

/-- The step's own types are within the table the layout reads: the spec's types and the service's pending type. -/
theorem stepTys_within : ∀ t ∈ stepTys v, t.within (T.length + 1) = true := by
  have hw := c.within v hv
  have up {t : Ty} (h : t.within T.length = true) : t.within (T.length + 1) = true := Ty.within_mono (Nat.le_succ _) t h
  intro t ht
  simp only [stepTys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ht
  rcases ht with (((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
  · exact up hw.decl.data
  · exact up hw.decl.event
  · exact up hw.decl.caller
  · exact up (by simp [hw.decl.event])
  · exact pendingTable_within hv
  · simp
  · exact up (by simp [MachineV.table, hw.decl.machines m hm])
  · exact up (by simp [hw.decl.machines m hm])
  · exact up (by simp [hw.decl.event])

/-- The types a step uses are the spec's: within its table. -/
theorem useTys_within_spec : ∀ t ∈ useTys v (Layout.kindsOf ks v), t.within T.length = true := by
  have hw := c.within v hv
  have hn := c.tys.prelude
  intro t ht
  simp only [useTys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_flatMap] at ht
  rcases ht with (((((((((rfl | rfl | rfl) | ⟨x, hx, rfl | rfl⟩) | ⟨m, hm, rfl | rfl | rfl | rfl | rfl⟩) |
    ⟨x, hx, rfl | rfl | rfl | rfl⟩) | ⟨q, hq, rfl | rfl | rfl⟩) | ⟨x, hx, rfl | rfl | rfl | rfl⟩) |
    ⟨q, hq, rfl | rfl | rfl⟩) | ⟨s, hs, rfl⟩) | ⟨sh, hsh, rfl⟩) | ⟨k, hk, ht⟩
  · simp [hw.decl.event]
  · rw [Ty.within_applyContext hn]; exact hw.decl.data
  · rw [Ty.within_option hn]; rfl
  · rw [Ty.within_reactionContext hn]; exact hw.decl.data
  · simp [hw.decl.event]
  · exact (Ty.within_machineContext hn).2 ⟨hw.decl.data, hw.decl.machines m hm⟩
  · rw [Ty.within_next hn]; exact (hw.decl.machines m hm).2
  · rw [Ty.within_option hn, Ty.within_timer hn]; exact (hw.decl.machines m hm).2
  · simp [(hw.decl.machines m hm).1]
  · exact (Ty.within_timerContext hn).2 ⟨hw.decl.data, hw.decl.machines m hm⟩
  · exact (Ty.within_commandContext hn).2 ⟨hw.decl.data, hw.decl.caller, (hw.command hx).1⟩
  · exact (Ty.within_result hn).2 ⟨by simp [hw.decl.event], (hw.command hx).2⟩
  · exact (hw.command hx).1
  · exact (Ty.within_after hn).2 ⟨hw.decl.data, hw.decl.caller, (hw.command hx).1⟩
  · exact (Ty.within_queryContext hn).2 ⟨hw.decl.data, hw.decl.caller, (hw.query hq).1⟩
  · exact (hw.query hq).2
  · exact (hw.query hq).1
  · exact (Ty.within_ownCommandContext hn).2 ⟨hw.decl.data, (hw.ownCommand hx).1⟩
  · exact (Ty.within_result hn).2 ⟨by simp [hw.decl.event], (hw.ownCommand hx).2⟩
  · exact (hw.ownCommand hx).1
  · exact (Ty.within_ownAfter hn).2 ⟨hw.decl.data, (hw.ownCommand hx).1⟩
  · exact (Ty.within_ownQueryContext hn).2 ⟨hw.decl.data, (hw.ownQuery hq).1⟩
  · exact (hw.ownQuery hq).2
  · exact (hw.ownQuery hq).1
  · exact hw.decl.subscriptions s hs
  · exact (shape_within hv hsh).2
  · cases k with
    | command e n i j a =>
      obtain ⟨x, hx, rfl⟩ := ownKey_rejection hv hk
      have := ownKey_response hv hk
      simp only [OwnKey.stepTys, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact Ty.within_nil hn
      · exact (Ty.within_result hn).2 ⟨Ty.within_nil hn, (hw.ownCommand hx).2⟩
      · exact this
    | query e n i o a =>
      simp only [OwnKey.stepTys, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht
      exact ownKey_response hv hk

theorem useTys_within : ∀ t ∈ useTys v (Layout.kindsOf ks v), t.within (T.length + 1) = true :=
  fun t ht => Ty.within_mono (Nat.le_succ _) t (useTys_within_spec hv t ht)

theorem machineGot_ofService {m : MachineV T v.data v.event} (hm : m ∈ v.machines) :
    MachineGot (T.length + 1) (Layout.ofService ks v bnd) m := by
  have chk := c.checked v hv
  obtain ⟨⟨her, -⟩, hms, -, -, ⟨hee, -⟩, -⟩ := stateTysOk_iff.1 chk.stateTysOk
  have ht := sorted_of_embeddable _ (hms m hm).1
  have hkey : m.key.sorted = true := by simp only [MachineV.table, Ty.sorted, Bool.and_eq_true] at ht; exact ht.1
  have hst : m.state.sorted = true := by
    simp only [MachineV.table, Ty.sorted, Bool.and_eq_true] at ht; exact ht.2
  have hu : ∀ t ∈ [Ty.machineContext v.data m.key m.state, Ty.next m.state, Ty.option (Ty.timer m.state), .bag m.key,
      Ty.timerContext v.data m.key m.state],
      t ∈ useTys v (Layout.kindsOf ks v) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨m, hm, ht⟩)))))))
  refine ⟨got_of_avail (avail_stepTy v (stepTys_within hv) (table_mem_stepTys hm)) ht, avail_use v (useTys_within hv) (hu _ (by simp)),
    avail_use v (useTys_within hv) (hu _ (by simp)),
    got_of_avail (avail_use v (useTys_within hv) (hu _ (by simp))) (by simp [Ty.next, Ty.sorted, Ty.sortedss, Ty.sortedFields, hst]),
    got_of_avail (avail_use v (useTys_within hv) (hu _ (by simp)))
      (by simp [Ty.option, Ty.timer, Ty.sorted, Ty.sortedss, Ty.sortedFields, hst]),
    got_of_avail (avail_use v (useTys_within hv) (hu _ (by simp))) (by simp [Ty.sorted, hkey]), (chk.keys m hm).1, ?_,
    avail_stepTy v (stepTys_within hv) (by simp [stepTys]), avail_stepTy v (stepTys_within hv) (by simp [stepTys]),
    got_of_avail (avail_stepTy v (stepTys_within hv) (requests_mem_stepTys hm)) (by simp [Ty.sorted, sorted_of_embeddable _ hee]),
    got_of_avail (avail_stepTy v (stepTys_within hv) (keyTuple_mem_stepTys hm)) (by simp [Ty.sorted, Ty.sorteds, hkey])⟩
  intro x y hx hy
  rw [count_ofService v hx, count_ofService v hy]
  have hany : v.machines.any (fun m' => (Ty.same m'.table m.table).isSome) = true :=
    List.any_eq_true.2 ⟨m, hm, Ty_same_self _⟩
  simp only [Layout.requestSlots, MachineV.table]
  exact stepSlots_instances v bnd (heldColls v) (reachLits v) (reachCaps v) hany


theorem sorted_of_line {what : String} {t : Ty} (h : (what, t) ∈ v.lineTypes) : t.sorted = true := by
  have he := (c.checked v hv).wire
  simp only [ServiceIn.wireOk, List.all_eq_true, Bool.and_eq_true] at he
  exact sorted_of_encodes _ (he _ (ServiceIn.wire_of_line h)).1.1

theorem commandTys_ofService {x : CommandV T v.data v.event v.caller} (hx : x ∈ v.commands) :
    Got (T.length + 1) (Layout.ofService ks v bnd) (Ty.commandContext v.data v.caller x.payload) ∧
      Got (T.length + 1) (Layout.ofService ks v bnd) (Ty.result (.list v.event) x.rejection) ∧
      Got (T.length + 1) (Layout.ofService ks v bnd) (Ty.after v.data v.caller x.payload) := by
  obtain ⟨⟨her, -⟩, -, -, -, ⟨hee, -⟩, ⟨hec, -⟩⟩ := stateTysOk_iff.1 (c.checked v hv).stateTysOk
  have hl : ∀ what t, (what, t) ∈ [(x.name ++ " payload", x.payload), (x.name ++ " rejection", x.rejection)] →
      t.sorted = true := fun what t ht => sorted_of_line hv (what := what) (by
    simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inl (.inr ⟨x, hx, ht⟩))))
  have hu : ∀ t ∈ [Ty.commandContext v.data v.caller x.payload, Ty.result (.list v.event) x.rejection, x.payload,
      Ty.after v.data v.caller x.payload], t ∈ useTys v (Layout.kindsOf ks v) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨x, hx, ht⟩))))))
  exact ⟨got_of_avail (avail_use v (useTys_within hv) (hu _ (by simp))) (by
      simp [Ty.commandContext, Ty.sorted, Ty.sortedss, Ty.sortedFields, sorted_of_embeddable _ her,
        sorted_of_embeddable _ hec, hl (x.name ++ " payload") x.payload (by simp)]),
    got_of_avail (avail_use v (useTys_within hv) (hu _ (by simp))) (by
      simp [Ty.result, Ty.sorted, Ty.sortedss, Ty.sortedFields, sorted_of_embeddable _ hee, hl (x.name ++ " rejection") x.rejection (by simp)]),
    got_of_avail (avail_use v (useTys_within hv) (hu _ (by simp))) (by
      simp [Ty.after, Ty.commandContext, Ty.sorted, Ty.sortedss, Ty.sortedFields, sorted_of_embeddable _ her,
        sorted_of_embeddable _ hec, hl (x.name ++ " payload") x.payload (by simp)])⟩

theorem ownCommandTys_ofService {x : OwnCommandV T v.data v.event} (hx : x ∈ v.ownCommands) :
    Got (T.length + 1) (Layout.ofService ks v bnd) (Ty.ownCommandContext v.data x.payload) ∧
      Got (T.length + 1) (Layout.ofService ks v bnd) (Ty.result (.list v.event) x.rejection) ∧
      Got (T.length + 1) (Layout.ofService ks v bnd) (Ty.ownAfter v.data x.payload) := by
  obtain ⟨⟨her, -⟩, -, -, -, ⟨hee, -⟩, -⟩ := stateTysOk_iff.1 (c.checked v hv).stateTysOk
  have hl : ∀ what t, (what, t) ∈ [(x.name ++ " payload", x.payload), (x.name ++ " rejection", x.rejection)] →
      t.sorted = true := fun what t ht => sorted_of_line hv (what := what) (by
    simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨x, hx, ht⟩))
  have hu : ∀ t ∈ [Ty.ownCommandContext v.data x.payload, Ty.result (.list v.event) x.rejection, x.payload,
      Ty.ownAfter v.data x.payload], t ∈ useTys v (Layout.kindsOf ks v) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inr ⟨x, hx, ht⟩))))
  exact ⟨got_of_avail (avail_use v (useTys_within hv) (hu _ (by simp))) (by
      simp [Ty.ownCommandContext, Ty.sorted, Ty.sortedss, Ty.sortedFields, sorted_of_embeddable _ her,
        hl (x.name ++ " payload") x.payload (by simp)]),
    got_of_avail (avail_use v (useTys_within hv) (hu _ (by simp))) (by
      simp [Ty.result, Ty.sorted, Ty.sortedss, Ty.sortedFields, sorted_of_embeddable _ hee, hl (x.name ++ " rejection") x.rejection (by simp)]),
    got_of_avail (avail_use v (useTys_within hv) (hu _ (by simp))) (by
      simp [Ty.ownAfter, Ty.ownCommandContext, Ty.sorted, Ty.sortedss, Ty.sortedFields, sorted_of_embeddable _ her,
        hl (x.name ++ " payload") x.payload (by simp)])⟩

theorem commandOk_ofService {x : CommandV T v.data v.event v.caller} (hx : x ∈ v.commands) :
    CommandOk (T.length + 1) (Layout.ofService ks v bnd) c.P v.declared c.program.defs.handles v x := by
  have chk := c.checked v hv
  have hr := chk.reach.commands x hx
  have hx' := root_command hx
  exact ⟨ruleCodes_sound fun r h => Fun.code_ofService c hv _ (hr.validates r h) (hx'.1 r h),
    Fun.code_ofService c hv _ hr.decide hx'.2.1,
    ruleCodes_sound fun r h => Fun.code_ofService c hv _ (hr.ensures r h) (hx'.2.2 r h),
    avail_use v (useTys_within hv) (by simp only [useTys, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨x, hx, by simp⟩))))))),
    ⟨Ty.within_mono (Nat.le_succ _) _ ((c.within v hv).command hx).2, fun _ => (got_adt (commandTys_ofService hv hx).2.1 ⟨1, by simp⟩ x.rejection (by simp)).1⟩⟩

theorem ownCommandOk_ofService {x : OwnCommandV T v.data v.event} (hx : x ∈ v.ownCommands) :
    CommandOk (T.length + 1) (Layout.ofService ks v bnd) c.P v.declared c.program.defs.handles v x := by
  have chk := c.checked v hv
  have hr := chk.reach.ownCommands x hx
  have hx' := root_ownCommand hx
  exact ⟨ruleCodes_sound fun r h => Fun.code_ofService c hv _ (hr.validates r h) (hx'.1 r h),
    Fun.code_ofService c hv _ hr.decide hx'.2.1,
    ruleCodes_sound fun r h => Fun.code_ofService c hv _ (hr.ensures r h) (hx'.2.2 r h),
    avail_use v (useTys_within hv) (by simp only [useTys, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inl (.inl (.inr ⟨x, hx, by simp⟩))))),
    ⟨Ty.within_mono (Nat.le_succ _) _ ((c.within v hv).ownCommand hx).2, fun _ => (got_adt (ownCommandTys_ofService hv hx).2.1 ⟨1, by simp⟩ x.rejection (by simp)).1⟩⟩

theorem queryOk_ofService {q : QueryV T v.data v.caller} (hq : q ∈ v.queries) :
    QueryOk (T.length + 1) (Layout.ofService ks v bnd) c.P v.declared c.program.defs.handles v q := by
  have chk := c.checked v hv
  have hu : ∀ t ∈ [Ty.queryContext v.data v.caller q.payload, q.result, q.payload],
      t ∈ useTys v (Layout.kindsOf ks v) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inl (.inr ⟨q, hq, ht⟩)))))
  have hr := chk.reach.queries q hq
  have hq' := root_query hq
  exact ⟨ruleCodes_sound fun r h => Fun.code_ofService c hv _ (hr.validates r h) (hq'.1 r h),
    Fun.code_ofService c hv _ hr.resolve hq'.2,
    avail_use v (useTys_within hv) (hu _ (by simp)), avail_use v (useTys_within hv) (hu _ (by simp))⟩

theorem ownQueryOk_ofService {q : OwnQueryV T v.data} (hq : q ∈ v.ownQueries) :
    QueryOk (T.length + 1) (Layout.ofService ks v bnd) c.P v.declared c.program.defs.handles v q := by
  have chk := c.checked v hv
  have hu : ∀ t ∈ [Ty.ownQueryContext v.data q.payload, q.result, q.payload],
      t ∈ useTys v (Layout.kindsOf ks v) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inr ⟨q, hq, ht⟩)))
  have hr := chk.reach.ownQueries q hq
  have hq' := root_ownQuery hq
  exact ⟨ruleCodes_sound fun r h => Fun.code_ofService c hv _ (hr.validates r h) (hq'.1 r h),
    Fun.code_ofService c hv _ hr.resolve hq'.2,
    avail_use v (useTys_within hv) (hu _ (by simp)), avail_use v (useTys_within hv) (hu _ (by simp))⟩

theorem queryContext_ofService {q : QueryV T v.data v.caller} (hq : q ∈ v.queries) :
    Got (T.length + 1) (Layout.ofService ks v bnd) (Ty.queryContext v.data v.caller q.payload) := by
  obtain ⟨⟨her, -⟩, -, -, -, -, ⟨hec, -⟩⟩ := stateTysOk_iff.1 (c.checked v hv).stateTysOk
  refine got_of_avail (avail_use v (useTys_within hv) ?_) ?_
  · simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inl (.inr ⟨q, hq, by simp⟩)))))
  · simp [Ty.queryContext, Ty.sorted, Ty.sortedss, Ty.sortedFields, sorted_of_embeddable _ her,
      sorted_of_embeddable _ hec, sorted_of_line hv (what := q.name ++ " payload") (t := q.payload) (by
        simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inr ⟨q, hq, by simp⟩)))]

theorem ownQueryContext_ofService {q : OwnQueryV T v.data} (hq : q ∈ v.ownQueries) :
    Got (T.length + 1) (Layout.ofService ks v bnd) (Ty.ownQueryContext v.data q.payload) := by
  obtain ⟨⟨her, -⟩, -, -, -, -, -⟩ := stateTysOk_iff.1 (c.checked v hv).stateTysOk
  refine got_of_avail (avail_use v (useTys_within hv) ?_) ?_
  · simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inr ⟨q, hq, by simp⟩)))
  · simp [Ty.ownQueryContext, Ty.sorted, Ty.sortedss, Ty.sortedFields, sorted_of_embeddable _ her,
      sorted_of_line hv (what := q.name ++ " payload") (t := q.payload) (by
        simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]; exact .inr ⟨q, hq, by simp⟩)]

theorem ownTys_ofService {key : OwnKey} (hk : key ∈ (Layout.ofService ks v bnd).ownsOf v.event) :
    ∀ t ∈ key.stepTys, ((Layout.ofService ks v bnd).find? t).isSome = true := by
  have hkK : key ∈ (Layout.kindsOf ks v).owns := by
    rw [← (allSorted_ofService v).2.2]; exact (List.mem_filter.1 hk).1
  have hf := ((kindsOf_fields v).2 key hkK).1
  have hu : ∀ t ∈ key.stepTys, t ∈ useTys v (Layout.kindsOf ks v) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inr ⟨key, hkK, ht⟩
  cases key with
  | command e n i j a =>
    obtain ⟨x, hx, rfl⟩ := ownKey_rejection hv hkK
    have hrj : x.rejection.sorted = true := by
      have := (ownCommandTys_ofService (ks := ks) (bnd := bnd) hv hx).2.1.2
      simp only [Ty.result, Ty.sorted, Ty.sortedss, Ty.sortedFields, Bool.and_eq_true] at this
      exact this.2.1.1
    simp only [OwnKey.fields, Ty.sorteds, Bool.and_eq_true] at hf
    intro t ht
    have hut := hu t ht
    simp only [OwnKey.stepTys, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact has_find (avail_use v (useTys_within hv) hut (by decide))
    · exact has_find (avail_use v (useTys_within hv) hut (by simp [Ty.result, Ty.nil, Ty.sorted, Ty.sortedss, Ty.sortedFields, hrj]))
    · exact has_find_tuple (avail_use v (useTys_within hv) hut (by simpa [Ty.sorted] using hf.2.1))
  | query e n i o a =>
    simp only [OwnKey.fields, Ty.sorteds, Bool.and_eq_true] at hf
    intro t ht
    have hut := hu t ht
    simp only [OwnKey.stepTys, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    exact has_find_tuple (avail_use v (useTys_within hv) hut (by simpa [Ty.sorted] using hf.2.1))

theorem ownOk_ofService {key : OwnKey} (hk : key ∈ (Layout.ofService ks v bnd).ownsOf v.event) :
    OwnOk (T.length + 1) (Layout.ofService ks v bnd) c.P v.declared c.program.defs.handles v key := by
  have hkK : key ∈ (Layout.kindsOf ks v).owns := by
    rw [← (allSorted_ofService v).2.2]; exact (List.mem_filter.1 hk).1
  have hf := ((kindsOf_fields v).2 key hkK).1
  have hu : ∀ t ∈ key.stepTys, t ∈ useTys v (Layout.kindsOf ks v) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inr ⟨key, hkK, ht⟩
  unfold OwnOk
  split
  · rename_i x hx Γ site _ hsh
    obtain ⟨hm, e, n, i, a, rfl, rfl, hsite⟩ := ownShape_command hsh
    simp only [OwnKey.fields, Ty.sorteds, Bool.and_eq_true] at hf
    exact ⟨ownCommandOk_ofService hv hx, got_of_avail (avail_use v (useTys_within hv) (hu _ (by simp [OwnKey.stepTys]))) (by simpa [Ty.sorted] using hf.2.1),
      StructureFreeSite.code_ofService c hv _ hm (own_root hv hkK hm hsite)⟩
  · rename_i x hx Γ site _ hsh
    obtain ⟨hm, e, n, i, o, a, rfl, rfl, hsite⟩ := ownShape_query hsh
    simp only [OwnKey.fields, Ty.sorteds, Bool.and_eq_true] at hf
    exact ⟨ownQueryOk_ofService hv hx, got_of_avail (avail_use v (useTys_within hv) (hu _ (by simp [OwnKey.stepTys]))) (by simpa [Ty.sorted] using hf.2.1),
      StructureFreeSite.code_ofService c hv _ hm (own_root hv hkK hm hsite)⟩
  · rename_i hsh
    exact ownShape_some hv hkK (List.mem_filter.1 hk).2 hsh

omit hv in
theorem shapes_root {sh : PendingShape T v.event} (hsh : sh ∈ shapes v) :
    ∃ r ∈ rootFuns v, sh.InSites (r.2.uses sitesC) := by
  obtain ⟨⟨ks, snd, S⟩, hS, -, hin, -⟩ := shapes_from (allShapes_of_mem hsh)
  simp only [requesterShapes, List.mem_append, List.mem_map] at hS
  rcases hS with ⟨m, hm, he⟩ | ⟨x, hx, he⟩ <;> cases he
  · exact ⟨_, (root_machine hm).2.2.2.2, hin⟩
  · exact ⟨_, root_reaction hx, hin⟩

theorem entry_ofService : Got (T.length + 1) (Layout.ofService ks v bnd) (pendingEntry (shapes v)) := by
  have chk := c.checked v hv
  obtain ⟨-, -, hep, -, -, -⟩ := stateTysOk_iff.1 chk.stateTysOk
  exact (got_table (got_of_avail (avail_stepTy v (stepTys_within hv) (t := pendingTable (shapes v)) (by simp [stepTys]))
    (sorted_of_embeddable _ (embeddable_pending hep)))).2.1

theorem responseOk_ofService {sh : PendingShape T v.event} (hsh : sh ∈ shapes v) :
    ResponseOk (T.length + 1) (Layout.ofService ks v bnd) c.P v.declared c.program.defs.handles sh := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsh
  have hf := got_adt (entry_ofService (ks := ks) (bnd := bnd) hv) ⟨k, by simpa using hk⟩
  simp only [List.get_eq_getElem, List.getElem_map, PendingShape.alt, Fields.positional, List.map_cons,
    List.map_nil, PendingShape.fields, ExternalShape.fields] at hf
  have hin := shapes_inSites (c.checked v hv).reach hsh
  obtain ⟨r, hr, hr1⟩ := shapes_root hsh
  exact ⟨hf _ (by simp), hf _ (by simp), avail_of_got (hf _ (by simp)),
    avail_use v (useTys_within hv) (by simp only [useTys, List.mem_append, List.mem_map]; exact .inl (.inr ⟨_, hsh, rfl⟩)),
    StructureFreeSite.code_ofService c hv _ hin.1 ⟨r, hr, hr1.1⟩,
    fun s hs => StructureFreeSite.code_ofService c hv _ (hin.2 s hs) ⟨r, hr, hr1.2 s hs⟩⟩

theorem timerCode_ofService {m : MachineV T v.data v.event} (hm : m ∈ v.machines) :
    Sound (T.length + 1) (fun p => CodeOk (T.length + 1) (Layout.ofService ks v bnd) c.P v.declared c.program.defs.handles _ p.1)
      (m.timerCode (Layout.ofService ks v bnd)) := by
  have hr := (c.checked v hv).reach.machines m hm
  unfold MachineV.timerCode
  split
  · rename_i t ht
    exact Fun.code_ofService c hv _ (hr.timer t ht) ((root_machine hm).2.2.1 t ht)
  · exact sound_bind (foundOf_sound (sorted_ofService v) (avail_of_got (machineGot_ofService hv hm).timer) has_find)
      fun _ _ _ _ hr' => hr'

theorem serviceGot_ofService :
    ServiceGot (T.length + 1) (Layout.ofService ks v bnd) c.P v.declared c.program.defs.handles v (shapes v) := by
  have chk := c.checked v hv
  obtain ⟨⟨her, -⟩, hms, hep, -, ⟨hee, -⟩, ⟨hec, -⟩⟩ := stateTysOk_iff.1 chk.stateTysOk
  have hev := sorted_of_embeddable _ hee
  refine ⟨Nat.le_succ_of_le c.tys.prelude, sorted_ofService v, got_of_avail (avail_stepTy v (stepTys_within hv) (by simp [stepTys])) (sorted_of_embeddable _ her),
    got_of_avail (avail_stepTy v (stepTys_within hv) (by simp [stepTys])) hev,
    got_of_avail (avail_stepTy v (stepTys_within hv) (by simp [stepTys])) (sorted_of_embeddable _ hec),
    got_of_avail (avail_use v (useTys_within hv) (by simp [useTys])) (by simpa [Ty.sorted] using hev),
    got_of_avail (avail_stepTy v (stepTys_within hv) (by simp [stepTys])) rfl,
    got_of_avail (avail_stepTy v (stepTys_within hv) (t := pendingTable (shapes v)) (by simp [stepTys]))
      (sorted_of_embeddable _ (embeddable_pending hep)),
    Fun.code_ofService c hv _ chk.reach.apply root_apply, avail_use v (useTys_within hv) (by simp [useTys]),
    ruleCodes_sound fun r h => Fun.code_ofService c hv _ (chk.reach.invariants r h) (root_invariants r h),
    fun m hm => ?_, fun x hx => ?_, fun x hx => commandOk_ofService hv hx, fun q hq => queryOk_ofService hv hq,
    fun x hx => ownCommandOk_ofService hv hx, fun q hq => ownQueryOk_ofService hv hq,
    fun i => ?_, fun key hk => ownOk_ofService hv hk⟩
  · have hr := chk.reach.machines m hm
    have hkey : m.key.sorted = true := by
      have ht := sorted_of_embeddable _ (hms m hm).1
      simp only [MachineV.table, Ty.sorted, Bool.and_eq_true] at ht; exact ht.1
    have hm' := root_machine hm
    exact ⟨machineGot_ofService hv hm, Fun.code_ofService c hv _ hr.instances hm'.1,
      Fun.code_ofService c hv _ hr.on hm'.2.1, timerCode_ofService hv hm,
      Closure.code_ofService c hv _ hr.entry.site hm'.2.2.2.2 rfl, ruleCodes_sound fun r h => Fun.code_ofService c hv _ (hr.invariants r h) (hm'.2.2.2.1 r h)⟩
  · have hu : ∀ t ∈ [Ty.reactionContext v.data, .list (.dsl .request [v.event])],
        t ∈ useTys v (Layout.kindsOf ks v) := fun t ht => by
      simp only [useTys, List.mem_append, List.mem_flatMap]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨x, hx, ht⟩))))))))
    exact ⟨Closure.code_ofService c hv _ (chk.reach.reactions x hx).site (root_reaction hx)
      (by simp [Ty.siteAndHandleFree, Ty.siteAndHandleFrees, siteAndHandleFree_of_isStructureFree _ v.event_isStructureFree, Ty.reactionContext]),
      avail_use v (useTys_within hv) (hu _ (by simp)), got_of_avail (avail_use v (useTys_within hv) (hu _ (by simp))) (by simpa [Ty.sorted] using hev)⟩
  · exact ⟨avail_use v (useTys_within hv) (by simp only [useTys, List.mem_append, List.mem_map]; exact .inl (.inl (.inr ⟨_, List.get_mem _ i, rfl⟩))),
      Fun.code_ofService c hv _ (chk.reach.subscriptions _ (List.get_mem _ i)) (root_subscribe (List.get_mem _ i))⟩

theorem serviceEnv_ofService :
    ∃ senv, ServiceEnv.of (Layout.ofService ks v bnd) c.P v (c.checked v hv).termTys (shapes v) = .ok senv := by
  obtain ⟨s, hs⟩ := stepEnv_ofService (bnd := bnd) c.program.defs (c.checked v hv)
  have hL : SortedLayout (Layout.ofService ks v bnd) := sorted_ofService v
  have tys := (c.checked v hv).termTys
  have hms : ∀ ms : List (MachineV T v.data v.event), (h : ∀ m ∈ ms, m ∈ v.machines) →
      ∃ mes, machineEnvs (Layout.ofService ks v bnd) ms (fun m hm => tys.keys m (h m hm)) = .ok mes := by
    intro ms
    induction ms with
    | nil => exact fun _ => ⟨.nil, rfl⟩
    | cons m ms ih =>
      intro h
      obtain ⟨me, hme⟩ := (machineGot_ofService hv (h m (by simp))).env hL (tys.keys m (h m (by simp)))
      obtain ⟨mes, hmes⟩ := ih fun m' hm' => h m' (by simp [hm'])
      exact ⟨.cons me mes, by simp [machineEnvs, hme, hmes, bind, Except.bind, pure, Except.pure]⟩
  obtain ⟨mes, hmes⟩ := hms v.machines fun _ h => h
  have hg := serviceGot_ofService (ks := ks) (bnd := bnd) hv
  obtain ⟨⟨de, ne, dte⟩, he⟩ := collD_of_has_list hg.events.1
  obtain ⟨cs, hcs⟩ := Found.all_of (L := Layout.ofService ks v bnd)
    (t := fun x : CommandV T v.data v.event v.caller => Ty.commandContext v.data v.caller x.payload)
    (xs := v.commands) fun x hx => has_find (commandTys_ofService hv hx).1.1
  obtain ⟨rs, hrs⟩ := Found.all_of (L := Layout.ofService ks v bnd)
    (t := fun x : CommandV T v.data v.event v.caller => Ty.result (.list v.event) x.rejection)
    (xs := v.commands) fun x hx => has_find (commandTys_ofService hv hx).2.1.1
  obtain ⟨afs, hafs⟩ := Found.all_of (L := Layout.ofService ks v bnd)
    (t := fun x : CommandV T v.data v.event v.caller => Ty.after v.data v.caller x.payload)
    (xs := v.commands) fun x hx => has_find (commandTys_ofService hv hx).2.2.1
  obtain ⟨qs, hqs⟩ := Found.all_of (L := Layout.ofService ks v bnd)
    (t := fun q : QueryV T v.data v.caller => Ty.queryContext v.data v.caller q.payload) (xs := v.queries)
    fun q hq => has_find (queryContext_ofService hv hq).1
  obtain ⟨ocs, hocs⟩ := Found.all_of (L := Layout.ofService ks v bnd)
    (t := fun x : OwnCommandV T v.data v.event => Ty.ownCommandContext v.data x.payload)
    (xs := v.ownCommands) fun x hx => has_find (ownCommandTys_ofService hv hx).1.1
  obtain ⟨oafs, hoafs⟩ := Found.all_of (L := Layout.ofService ks v bnd)
    (t := fun x : OwnCommandV T v.data v.event => Ty.ownAfter v.data x.payload)
    (xs := v.ownCommands) fun x hx => has_find (ownCommandTys_ofService hv hx).2.2.1
  obtain ⟨ors, hors⟩ := Found.all_of (L := Layout.ofService ks v bnd)
    (t := fun x : OwnCommandV T v.data v.event => Ty.result (.list v.event) x.rejection)
    (xs := v.ownCommands) fun x hx => has_find (ownCommandTys_ofService hv hx).2.1.1
  obtain ⟨oqs, hoqs⟩ := Found.all_of (L := Layout.ofService ks v bnd)
    (t := fun q : OwnQueryV T v.data => Ty.ownQueryContext v.data q.payload) (xs := v.ownQueries)
    fun q hq => has_find (ownQueryContext_ofService hv hq).1
  obtain ⟨os, hos⟩ := Found.all_of (L := Layout.ofService ks v bnd) (t := id)
    (xs := ((Layout.ofService ks v bnd).ownsOf v.event).flatMap OwnKey.stepTys) fun t ht => by
      obtain ⟨key, hk, ht⟩ := List.mem_flatMap.1 ht
      exact ownTys_ofService hv hk t ht
  obtain ⟨as, has⟩ := Found.all_of (L := Layout.ofService ks v bnd) (t := fun sh => .tuple sh.responseΓ) (xs := shapes v)
    fun _ hsh => has_find_tuple (responseOk_ofService hv hsh).responseΓ.1
  obtain ⟨ns, hns⟩ := Found.all_of (L := Layout.ofService ks v bnd) (t := fun sh => .tuple sh.ensuresΓ) (xs := shapes v)
    fun _ hsh => has_find_tuple (responseOk_ofService hv hsh).ensuresΓ.1
  obtain ⟨dts, hdts⟩ := datatypes_ofService v (bnd := bnd)
  obtain ⟨ow, how⟩ := needAll_of (g := fun key : ExternalKey => .layout (.externalKind key.name.name))
    (f := fun key : ExternalKey => key.owner v.declared) (ownersOk_ofService v (bnd := bnd))
  obtain ⟨sh, hsh⟩ := needAll_of (g := fun key : OwnKey => .layout (.externalKind key.name.name)) (f := ownShape v c.P)
    (xs := (Layout.ofService ks v bnd).ownsOf v.event) fun key hk => by
      have hkK : key ∈ (Layout.kindsOf ks v).owns := by
        rw [← (allSorted_ofService v).2.2]; exact (List.mem_filter.1 hk).1
      exact Option.isSome_iff_ne_none.2 (ownShape_some hv hkK (List.mem_filter.1 hk).2)
  exact ⟨⟨s, tys, mes, ⟨de, ne, dte, he⟩, cs, afs, rs, qs, ocs, oafs, ors, oqs, os, as, ns, dts, hdts, ow, sh⟩, by
    rw [ServiceEnv.of, hs, hmes, FoundColl.of_eq he, hcs, hafs, hrs, hqs, hocs, hoafs, hors, hoqs, hos, has, hns]
    simp only [bind, Except.bind, pure, Except.pure]
    split
    · rename_i hd'; cases hdts.symm.trans hd'; simp only [Owners.of, how, hsh]
    · rename_i hd'; simp [hdts] at hd'⟩

theorem externalKey_within {k : ExternalKey} (hk : k ∈ (Layout.kindsOf ks v).externals) :
    ∀ t ∈ k.fields, t.within T.length = true := by
  have hw := c.within v hv
  have hS : ∀ s ∈ reachSites v, s ∈ c.P := fun s hs => by
    unfold reachSites at hs
    obtain ⟨r, hr, hs⟩ := List.mem_flatMap.1 hs
    exact rootFuns_sub hv r hr s hs
  simp only [Layout.kindsOf] at hk
  rw [mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter] at hk
  obtain ⟨e, -, hk⟩ := List.mem_flatMap.1 hk.1
  obtain ⟨sh, hsh, rfl⟩ := List.mem_map.1 hk
  simp only [externalShapesAt, List.mem_flatMap] at hsh
  obtain ⟨⟨x, d⟩, hd, hsh⟩ := hsh
  have hdw := hw.declared _ hd
  cases d with
  | externalCommand n i o j =>
    obtain ⟨⟨aΓ, a⟩, ha, hs⟩ := List.mem_filterMap.1 hsh
    split at hs
    · cases hs
      intro t ht
      simp only [ExternalKey.fields, ExternalShape.key, Ensures.key, Ensures.keyΓ, List.mem_cons, List.not_mem_nil,
        or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hdw.1
      · rfl
      · exact c.tys.sites _ (hS _ (mem_sitesOf.1 ha))
    · cases hs
  | externalQuery n i o f =>
    obtain ⟨s, hs, hsh⟩ := List.mem_flatMap.1 hsh
    obtain ⟨⟨aΓ, a⟩, ha, hq⟩ := List.mem_filterMap.1 hsh
    split at hq
    · cases hq
      intro t ht
      simp only [ExternalKey.fields, ExternalShape.key, Ensures.key, Ensures.keyΓ, List.mem_cons, List.not_mem_nil,
        or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hdw.1
      · exact c.tys.sites _ (hS _ (mem_sitesOf.1 hs))
      · exact c.tys.sites _ (hS _ (mem_sitesOf.1 ha))
    · cases hq
  | command | query | ownCommand | ownQuery | topic => simp at hsh

theorem ownKey_payload {key : OwnKey} (hk : key ∈ (Layout.kindsOf ks v).owns) : key.payload.within T.length = true := by
  have chk := c.checked v hv
  have hw := c.within v hv
  simp only [Layout.kindsOf] at hk
  rw [mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter] at hk
  obtain ⟨r, hr, hk⟩ := List.mem_flatMap.1 hk.1
  obtain ⟨w, hw', hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨h, hh, hk⟩ := List.mem_flatMap.1 hk
  have hl := chk.sends h (List.mem_flatMap.2 ⟨r, hr, List.mem_flatMap.2 ⟨w, hw', hh⟩⟩)
  unfold ownKeys at hk
  split at hk
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hk
    simp only [ServiceIn.lists] at hl
    obtain ⟨x, hx, hp⟩ := List.any_eq_true.1 hl
    rw [OwnKey.payload, ← (HandleSite.names_ownCommand.1 hp).2.1]; exact (hw.ownCommand hx).1
  · obtain ⟨_, -, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hk
    simp only [ServiceIn.lists] at hl
    obtain ⟨x, hx, hp⟩ := List.any_eq_true.1 hl
    rw [OwnKey.payload, ← (HandleSite.names_ownQuery.1 hp).2.1]; exact (hw.ownQuery hx).1
  · cases hk

theorem scopeFuns_within (hb : ∀ x ∈ bnd.except, x.of.Reach c.P) :
    ∀ r ∈ scopeFuns v bnd, ∀ u ∈ r.2.Γ ++ r.2.uses tysC, u.within T.length = true := by
  intro r hr u hu
  rcases List.mem_append.1 hr with hr | hr
  · exact site_within c (rootFuns_site hv r hr) u hu
  · obtain ⟨x, hx, hf⟩ := List.mem_filterMap.1 hr
    have hR := hb x hx
    revert hR hf
    cases x.of with
    | table _ _ f | bag _ f | list _ f =>
      intro hf hR; cases hf; exact site_within c hR u hu
    | instances => intro hf; cases hf

theorem layout_within (hb : ∀ x ∈ bnd.except, x.of.Reach c.P) :
    ∀ p ∈ (Layout.ofService ks v bnd).types, p.1.within (T.length + 1) = true := by
  refine (Layout.allWithin_addTys (tb := (T.length + 1)) (stepSlots v bnd (heldColls v) (reachLits v) (reachCaps v))
    { Layout.kindsOf ks v with written := bnd.written } ⟨by simp [Layout.kindsOf], rfl, rfl⟩ ?_ _ ?_).1
  · intro e fs hfs t ht
    simp only [Layout.requestFields, List.mem_append, List.mem_map, Layout.externalsOf, Layout.ownsOf, List.mem_filter]
      at hfs
    rcases hfs with ⟨k, ⟨hk, -⟩, rfl⟩ | ⟨k, ⟨hk, -⟩, rfl⟩
    · exact Ty.within_mono (Nat.le_succ _) t (externalKey_within hv hk t ht)
    · cases k <;> simp only [OwnKey.fields, List.mem_cons, List.not_mem_nil, or_false] at ht <;> rcases ht with rfl | rfl
      all_goals exact Ty.within_mono (Nat.le_succ _) _ (by first | exact ownKey_payload hv hk | exact ownKey_response hv hk)
  · intro t ht
    simp only [List.mem_filter, List.mem_append] at ht
    rcases ht.1 with (ht | ht) | ht
    · exact stepTys_within hv t ht
    · unfold reachTys at ht
      obtain ⟨r, hr, ht⟩ := List.mem_flatMap.1 ht
      exact Ty.within_mono (Nat.le_succ _) t (scopeFuns_within hv hb r hr t ht)
    · exact useTys_within hv t ht

theorem encodeStep_ofService (senv : ServiceEnv (Layout.ofService ks v bnd) c.P v (shapes v))
    (S : SymState (Layout.ofService ks v bnd) v (shapes v)) (inp : SymInput (Layout.ofService ks v bnd) v (shapes v) senv.nT) :
    Sound (T.length + 1) (fun _ => True) (encodeStep (Layout.ofService ks v bnd) c.P v senv S inp) :=
  encodeStep_sound (serviceGot_ofService hv) (fun _ hsh => responseOk_ofService hv hsh) senv S inp

end

end Tazuna.Smt
