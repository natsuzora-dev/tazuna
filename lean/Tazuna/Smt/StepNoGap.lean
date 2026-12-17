import Tazuna.Semantics.NamedTys
import Tazuna.Smt.Step
import Tazuna.Smt.LayoutDatatypes

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

variable {tb : Nat}

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

theorem ofSorted_ok {t : Ty} {x : Term (L.sort t)} {h : t.termCoded = true} (ha : Avail tb L T t) :
    CodeOk tb L P ds H t (Code.ofSorted t x h) :=
  codeOk_ofSorted? Code.ofSorted?_some ha


theorem apply_sound {ps : List Ty} {r : Ty} {f : Code L (.fn ps r)} (hf : CodeOk tb L P ds H (.fn ps r) f) {xs : Codes L ps}
    (hxs : CodesOk tb L P ds H ps xs) (hr : Avail tb L T r) : Sound tb (fun p => CodeOk tb L P ds H r p.1) (f xs) :=
  hf xs hxs hr

theorem paramCodes_ok : (ps : List Ty) → (h : ps.all Ty.termCoded = true) → (i : Nat) → (∀ u ∈ ps, Avail tb L T u) →
    CodesOk tb L P ds H ps (paramCodes ps h i)
  | [], _, _, _ => trivial
  | t :: ts, h, i, ha =>
    ⟨codeOk_ofSorted? Code.ofSorted?_some (ha t (by simp)),
      paramCodes_ok ts (all_termCoded_cons h).2 (i + 1) fun u hu => ha u (by simp [hu])⟩

/-- A handler's definition fails only where its closure's code has a reportable gap. -/
theorem _root_.Tazuna.Ir.Closure.define_sound {ps : List Ty} {r : Ty} {f : Closure T (.fn ps r)}
    {hps : ps.all Ty.termCoded = true} {hr : r.termCoded = true}
    (hf : Sound tb (fun p => CodeOk tb L P ds H (.fn ps r) p.1) (f.code L)) (hp : ∀ u ∈ ps, Avail tb L T u)
    (hra : Avail tb L T r) : Sound tb (fun _ => True) (f.define L hps hr) := by
  unfold Closure.code at hf
  unfold Closure.define
  rcases hσ : envCodes (T := T) L f.Γ f.source.hΓ f.source.hF (Ty.up _ f.source.hΓ f.env) with e | σ
  · rw [hσ] at hf; exact hf
  rw [hσ] at hf
  rcases hs : f.source.code L σ with e | ⟨s, c1⟩
  · simp only [hs, bind, Except.bind] at hf ⊢; exact hf
  simp only [hs, bind, Except.bind, pure, Except.pure] at hf ⊢
  have hb := hf _ (paramCodes_ok ps hps 0 hp) hra
  simp only [Code.define, hr, hps, and_self, ↓reduceDIte] at hb
  rcases h2 : s (paramCodes ps hps 0) with e | ⟨o, c2⟩
  · rw [h2] at hb; exact hb
  · trivial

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

theorem ordFieldsBy_some (d : Nat) : (ts : List Ty) →
    (o : (t : Ty) → t ∈ ts → Option (Term (L.sort t) → Term (L.sort t) → Term .bool × Term .bool)) →
    (∀ t (ht : t ∈ ts), (o t ht).isSome = true) → (j : Nat) → (ordFieldsBy L d ts o j).isSome = true
  | [], _, _, _ => rfl
  | t :: ts, o, h, j => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h t List.mem_cons_self)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
      (ordFieldsBy_some d ts (fun u hu => o u (List.mem_cons_of_mem _ hu)) (fun u hu => h u _) (j + 1))
    simp [ordFieldsBy, ha, hb]

theorem ordAltsBy_some (d : Nat) (vs : List (Alt Ty))
    (o : (v : Alt Ty) → v ∈ vs → (t : Ty) → t ∈ v.tys →
      Option (Term (L.sort t) → Term (L.sort t) → Term .bool × Term .bool))
    (hone : vs.length = 1 → ∀ v (hv : v ∈ vs) t (ht : t ∈ v.tys), (o v hv t ht).isSome = true)
    (hmany : vs.length ≠ 1 → vs.all (·.fields.isEmpty) = true) : (ordAltsBy L d vs o).isSome = true := by
  match vs, o, hone, hmany with
  | [v], o, hone, _ => exact ordFieldsBy_some d v.tys _ (hone rfl v List.mem_cons_self) 0
  | [], _, _, hmany => simp only [ordAltsBy, hmany (by simp), ite_true, Option.isSome_some]
  | v1 :: v2 :: vs, _, _, hmany => simp only [ordAltsBy, hmany (by simp), ite_true, Option.isSome_some]

theorem ordOf_some : (t : Ty) → t.orderable T = true → L.Has T t → (ordOf? L T t).isSome = true
  | .int, _, _ | .point _, _, _ | .str, _, _ | .span, _, _ | .bool, _, _ => by simp [ordOf?]
  | .id, _, h => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (Layout.HasWith_id.1 h)
    simp [ordOf?, hx]
  | .tuple ts, ho, h => by
    obtain ⟨hs, hf⟩ := Layout.HasWith_tuple.1 h
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf
    simp only [Ty.orderable_tuple, List.all_eq_true] at ho
    rw [ordOf?]
    simp only [hd, Option.bind_some]
    exact ordFieldsBy_some _ ts _ (fun u hu => ordOf_some u (ho u hu) (hs u hu)) 0
  | .adt i a, ho, h => by
    obtain ⟨hs, hf⟩ := Layout.HasWith_adt.1 h
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf
    rw [Ty.orderable_adt] at ho
    rw [ordOf?]
    simp only [hd, Option.bind_some]
    refine ordAltsBy_some _ _ _ (fun hl v hv u hu => ordOf_some u ?_ (hs v hv u hu)) (fun hl => by simpa [hl] using ho)
    simp only [hl, ite_true, List.all_eq_true] at ho
    exact ho v hv u hu
  | .list _, ho, _ | .bag _, ho, _ | .table .., ho, _ | .fn .., ho, _
  | .param _, ho, _ | .dsl .., ho, _ => by simp at ho
termination_by t => t.size T

/-- Closes `avail_adt`'s field goal for a prelude type: each field is a hypothesis's type or a scalar. -/
local macro "avail_fields" : tactic => `(tactic| (simp [Alt.tys] <;> and_intros <;>
  first | exact Avail.has ‹_› | simp [Layout.HasWith, Layout.HasDsl]))

/-- A declared type is available when it is within `tb`, has a datatype, and each field type is available. -/
theorem avail_adt {i : Nat} {a : List Ty} (hw : (Ty.adt i a).within tb = true)
    (hf : ∀ v ∈ TypeDecl.altsAt T i a, ∀ t ∈ v.tys, t.sorted T = true → L.Has T t) (C : Found L (.adt i a)) :
    Avail tb L T (.adt i a) :=
  ⟨hw, fun hs => by
    simp only [Ty.sorted_adt, List.all_eq_true] at hs
    exact Layout.HasWith_adt.2 ⟨fun v hv t ht => hf v hv t ht (hs v hv t ht), Option.isSome_iff_exists.2 ⟨_, C.h⟩⟩⟩

theorem encodeAdmit_sound (hL : SortedLayout L T) {i c : Ty} {hit : i.termCoded = true} {hct : c.termCoded = true}
    {validates : RulesCode L i} (hacc : RulesOk tb L P ds H validates) (hc : Avail tb L T c) (hi : Avail tb L T i) (callers : List (Term (L.sort c))) (caller : Term (L.sort c)) (payload : Term (L.sort i)) :
    Sound tb (fun _ => True) (encodeAdmit (c := c) L T hit hct validates callers caller payload) := by
  unfold encodeAdmit
  refine sound_bind (sound_mapM callers fun k _ =>
    eqCode_sound hL _ _ (ofSorted_ok (P := P) (ds := ds) (H := H) hc) hc.within) fun _ _ => ?_
  exact sound_bind (rulesApply_sound (ofSorted_ok (P := P) (ds := ds) (H := H) hi) hacc) fun _ _ => trivial

theorem encodeOwnAdmit_sound {i : Ty} {hit : i.termCoded = true}
    {validates : RulesCode L i} (hacc : RulesOk tb L P ds H validates) (hi : Avail tb L T i) (payload : Term (L.sort i)) :
    Sound tb (fun _ => True) (encodeOwnAdmit L hit validates payload) := by
  unfold encodeOwnAdmit
  exact sound_bind (rulesApply_sound (ofSorted_ok (P := P) (ds := ds) (H := H) hi) hacc) fun _ _ => trivial

theorem avail_ownCommandContext (hn : PreludeIn tb) {d i : Ty} (hd : Avail tb L T d) (hi : Avail tb L T i)
    (C : Found L (Ty.ownCommandContext d i)) : Avail tb L T (Ty.ownCommandContext d i) :=
  avail_adt ((Ty.within_ownCommandContext hn).2 ⟨hd.within, hi.within⟩) (by avail_fields) C

theorem avail_ownAfter (hn : PreludeIn tb) {d i : Ty} (hctx : Avail tb L T (Ty.ownCommandContext d i)) (hd : Avail tb L T d)
    (A : Found L (Ty.ownAfter d i)) : Avail tb L T (Ty.ownAfter d i) :=
  avail_adt ((Ty.within_ownAfter hn).2 ((Ty.within_ownCommandContext hn).1 hctx.within)) (by avail_fields) A

theorem avail_ownQueryContext (hn : PreludeIn tb) {d i : Ty} (hd : Avail tb L T d) (hi : Avail tb L T i)
    (C : Found L (Ty.ownQueryContext d i)) : Avail tb L T (Ty.ownQueryContext d i) :=
  avail_adt ((Ty.within_ownQueryContext hn).2 ⟨hd.within, hi.within⟩) (by avail_fields) C

theorem avail_commandContext (hn : PreludeIn tb) {d i c : Ty} (hd : Avail tb L T d) (hc : Avail tb L T c) (hi : Avail tb L T i)
    (C : Found L (Ty.commandContext d c i)) : Avail tb L T (Ty.commandContext d c i) :=
  avail_adt ((Ty.within_commandContext hn).2 ⟨hd.within, hc.within, hi.within⟩) (by avail_fields) C

theorem avail_after (hn : PreludeIn tb) {d i c : Ty} (hctx : Avail tb L T (Ty.commandContext d c i)) (hd : Avail tb L T d)
    (A : Found L (Ty.after d c i)) : Avail tb L T (Ty.after d c i) :=
  avail_adt ((Ty.within_after hn).2 ((Ty.within_commandContext hn).1 hctx.within)) (by avail_fields) A

theorem avail_result (hn : PreludeIn tb) {a e : Ty} (ha : Avail tb L T a) (he : Avail tb L T e) (R : Found L (Ty.result a e)) :
    Avail tb L T (Ty.result a e) :=
  avail_adt ((Ty.within_result hn).2 ⟨ha.within, he.within⟩) (by avail_fields) R

theorem avail_nil (hn : PreludeIn tb) (N : Found L Ty.nil) : Avail tb L T Ty.nil :=
  avail_adt (Ty.within_nil hn) (by avail_fields) N

theorem avail_queryContext (hn : PreludeIn tb) {d i c : Ty} (hd : Avail tb L T d) (hc : Avail tb L T c) (hi : Avail tb L T i)
    (C : Found L (Ty.queryContext d c i)) : Avail tb L T (Ty.queryContext d c i) :=
  avail_adt ((Ty.within_queryContext hn).2 ⟨hd.within, hc.within, hi.within⟩) (by avail_fields) C

theorem encodeInvariants_sound {d : Ty} {hdT : d.termCoded = true} {inv : RulesCode L d}
    (hinv : RulesOk tb L P ds H inv) (hd : Avail tb L T d) (data : Term (L.sort d)) :
    Sound tb (fun _ => True) (encodeInvariants L hdT inv data) :=
  rulesApply_sound (ofSorted_ok (P := P) (ds := ds) (H := H) hd) hinv

theorem encodeQuery_sound (hL : SortedLayout L T) (hn : PreludeIn tb) {c : Ty} {v : ServiceV T} (hct : c.termCoded = true) (q : QueryV T v.data c)
    (C : Found L (Ty.queryContext v.data c q.payload)) (qe : QueryEnv L q)
    (hacc : RulesOk tb L P ds H qe.code.validates) (hres : CodeOk tb L P ds H _ qe.code.resolve) (hc : Avail tb L T c)
    (hi : Avail tb L T q.payload) (ho : Avail tb L T q.result) (hdata : Avail tb L T v.data)
    (S : SymState L v) (caller : Term (L.sort c)) (payload : Term (L.sort q.payload)) {hq : q.payload.termCoded = true ∧ q.result.termCoded = true} :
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
  table : Got tb L T m.table
  context : Avail tb L T (Ty.machineContext d m.key m.state)
  tctx : Avail tb L T (Ty.timerContext d m.key m.state)
  next : Got tb L T (Ty.next m.state)
  timer : Got tb L T (Ty.option (Ty.timer m.state))
  bag : Got tb L T (.bag m.key)
  orderable : m.key.orderable T = true
  slots : ∀ x y, L.find? (.bag m.key) = some x → L.find? m.table = some y → x.2 ≤ y.2
  data : Avail tb L T d
  event : Avail tb L T e
  request : Got tb L T (.list (.dsl .request [e]))
  keyTuple : Got tb L T (.tuple [m.key])

structure MachineCodes (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite)
    (m : MachineV T d e) : Prop where
  instances : Sound tb (fun p => CodeOk tb L P ds H _ p.1) (m.instances.code L)
  on : Sound tb (fun p => CodeOk tb L P ds H _ p.1) (m.on.code L)
  timer : Sound tb (fun p => CodeOk tb L P ds H _ p.1) (m.timerCode L)
  entry : Sound tb (fun p => CodeOk tb L P ds H _ p.1) (m.entry.code L)
  invariants : Sound tb (fun p => RulesOk tb L P ds H p.1) (RuleV.codes L m.invariants)

theorem has_find {i : Nat} {a : List Ty} (h : L.Has T (.adt i a)) : (L.find? (.adt i a)).isSome = true :=
  (Layout.HasWith_adt.1 h).2

theorem has_find_tuple {ts : List Ty} (h : L.Has T (.tuple ts)) : (L.find? (.tuple ts)).isSome = true :=
  (Layout.HasWith_tuple.1 h).2

namespace MachineGot
variable {m : MachineV T d e} (h : MachineGot tb L m)
include h

theorem key : Got tb L T m.key := (got_table h.table).1
theorem entry : Got tb L T m.state := (got_table h.table).2.1
theorem timerOne : Got tb L T (Ty.timer m.state) := got_adt h.timer ⟨"Some", [⟨none, Ty.timer m.state⟩]⟩ (by simp) _ (by simp [Alt.tys])
theorem table_find : (L.find? m.table).isSome = true ∧ (L.find? (.tuple [Ty.bool, m.key, m.state])).isSome = true :=
  ⟨(got_table h.table).2.2.1, (got_table h.table).2.2.2⟩

theorem env (hL : SortedLayout L T) (hk : m.key.termCoded = true) : ∃ me, MachineEnv.of L m hk = .ok me := by
  obtain ⟨⟨dd, n, dt⟩, hT⟩ : ∃ x, collD L T m.table [m.key, m.state] = .ok x := collD_of_has_table h.table.1
  obtain ⟨⟨dn, nn⟩, hn⟩ : ∃ x, L.find? (Ty.next m.state) = some x := Option.isSome_iff_exists.1 (has_find h.next.1)
  obtain ⟨⟨db, nb⟩, hbf⟩ := Option.isSome_iff_exists.1 (Layout.HasWith_bag.1 h.bag.1).2.2
  obtain ⟨⟨dtb, mb⟩, hbt⟩ := Option.isSome_iff_exists.1 (Layout.HasWith_bag.1 h.bag.1).2.1
  have hb : collD L T (.bag m.key) [m.key] = .ok (db, nb, dtb) := by simp [collD, Layout.coll?_of hbf hbt, need]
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

theorem collD_table_sound (hL : SortedLayout L T) {m : MachineV T d e} (h : MachineGot tb L m) :
    Sound tb (fun x => L.find? m.table = some (x.1, x.2.1)) (collD L T m.table [m.key, m.state]) :=
  sound_mono (collD_sound hL (avail_of_got h.table) fun _ => h.table_find) fun _ hx => hx.1

theorem instContextT_sound {m : MachineV T d e} (h : MachineGot tb L m) (key : Term (L.sort m.key)) (state : Term (L.sort m.state)) (data : Term (L.sort d)) (now : Term .int) :
    Sound tb (fun _ => True) (instContextT L m key state data now) :=
  ctorOf_sound h.context _ _

theorem ordKey_sound {m : MachineV T d e} (h : MachineGot tb L m) :
    Sound tb (fun _ => True) (need (lacks T m.key) (ordOf? L T m.key)) := by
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

theorem firstSlots_sound (hL : SortedLayout L T) {t : Ty} (ht : Avail tb L T t) (htc : t.termCoded = true) :
    (prev S : List (Slot [L.sort t])) → Sound tb (fun _ => True) (firstSlots L T t htc prev S)
  | _, [] => trivial
  | prev, (f, x, ()) :: rest => by
    simp only [firstSlots]
    refine sound_bind (sound_mapM prev fun ⟨f', x', _⟩ _ => ?_) fun _ _ =>
      sound_bind (firstSlots_sound hL ht htc _ rest) fun _ _ => trivial
    exact sound_bind (eqCode_sound hL _ _ (ofSorted_ok (P := []) (ds := []) (H := []) ht) ht.within)
      fun _ _ => trivial

theorem reactAt_sound (hL : SortedLayout L T) {m : MachineV T d e} (h : MachineGot tb L m) {rc : ReactCode L m}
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

theorem encodeReact_sound (hL : SortedLayout L T) {m : MachineV T d e} (h : MachineGot tb L m) (me : MachineEnv L m)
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

theorem encodeMachine_sound (hL : SortedLayout L T) {m : MachineV T d e} (h : MachineGot tb L m) (me : MachineEnv L m)
    (hc : MachineCodes tb L P ds H m) (tbl : Term (L.sort m.table)) (data : Term (L.sort d)) (now : Term .int) (ev : Term (L.sort e)) {hdT : d.termCoded = true} {heT : e.termCoded = true} :
    Sound tb (fun _ => True) (encodeMachine L hdT heT m me tbl data now ev) := by
  unfold encodeMachine
  rw [me.code.react.2]
  exact sound_bind (reactCode_sound hc) fun _ ⟨h1, h2, h4⟩ =>
    sound_bind (encodeReact_sound hL h me h1 h2 h4 _ _ _ _) fun _ _ => trivial

theorem encodeMachines_sound (hL : SortedLayout L T) {hdT : d.termCoded = true} {heT : e.termCoded = true} :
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
    rw [me.code.invariants.2]
    have hm := h m (by simp)
    exact sound_bind hm.2.invariants fun _ hinv =>
      sound_bind (encodeInstInvariants_sound hm.1 me hinv _ _ _) fun _ _ =>
      sound_bind (encodeInstChecks_sound ms (fun m' hm' => h m' (by simp [hm'])) mes xs _ _) fun _ _ => trivial

end


section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {d e : Ty}

theorem encodeStarts_sound {v : ServiceV T} (hL : SortedLayout L T) {lf : LayoutFacts v} (os : Owners L v.event ds)
    (senv : StepEnv L lf) :
    (ms : List (MachineV T d v.event)) →
    (∀ m ∈ ms, MachineGot tb L m) → (mes : PerMachine (MachineEnv L) ms) →
    (sts : PerMachine (fun m => List (StartSlot L m)) ms) → (n q : Term .int) →
    Sound tb (fun _ => True) (encodeStarts L lf os senv ms mes sts n q)
  | [], _, .nil, .nil, _, _ => trivial
  | m :: ms, h, .cons me mes, .cons st sts, n, q => by
    have hm := h m (by simp)
    simp only [encodeStarts]
    refine sound_bind (ordKey_sound hm) fun _ _ => ?_
    exact sound_bind (encodeStarts_sound hL os senv ms (fun m' hm' => h m' (by simp [hm'])) mes sts _ _) fun _ _ =>
      trivial

theorem encodePending_sound {v : ServiceV T} {lf : LayoutFacts v} (hL : SortedLayout L lf.table)
    (ht : Got tb L lf.table (pendingTable T)) (pending : Term (L.sort (pendingTable T))) (news : List (PendingSlot L T)) :
    Sound tb (fun _ => True) (encodePending L lf pending news) := by
  unfold encodePending
  exact sound_bind (collD_sound hL (avail_of_got ht) fun g =>
    ⟨(Layout.HasWith_table.1 g).2.2.2, (Layout.HasWith_table.1 g).2.2.1⟩) fun _ _ => trivial

structure ReactionOk (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite)
    (x : ReactionV T d e) : Prop where
  code : Sound tb (fun p => CodeOk tb L P ds H _ p.1) (x.react.code L)
  context : Avail tb L T (Ty.reactionContext d)
  requests : Got tb L T (.list (.dsl .request [e]))

theorem reactionSlots_sound {v : ServiceV T} {lf : LayoutFacts v} {ds' : List (String × (ExternalDeclaredV T))} (os : Owners L v.event ds')
    (senv : StepEnv L lf) (nl dt dU : Nat) {cx : Code L (Ty.reactionContext d)} {evc : Code L v.event}
    (hcx : CodeOk tb L P ds H _ cx) (hevc : CodeOk tb L P ds H v.event evc) (hev : Avail tb L T v.event)
    {heT : v.event.termCoded = true} :
    (xs : List (ReactionV T d v.event)) → (rcs : PerItem (ReactionDef L heT) xs) →
    (∀ x ∈ xs, ReactionOk tb L P ds H x) → (n q : Term .int) →
    Sound tb (fun _ => True) (reactionSlots L lf os senv nl dt dU cx evc xs rcs n q)
  | [], .nil, _, _, _ => trivial
  | x :: xs, .cons rc rcs, h, n, q => by
    have hx := h x (by simp)
    simp only [reactionSlots]
    rw [rc.2]
    refine sound_bind (Closure.define_sound hx.code (by simpa using ⟨hx.context, hev⟩) (avail_of_got hx.requests))
      fun _ _ => ?_
    exact sound_bind (reactionSlots_sound os senv nl dt dU hcx hevc hev xs rcs (fun y hy => h y (by simp [hy])) _ _)
      fun _ _ => trivial

theorem encodeReactions_sound {v : ServiceV T} (hL : SortedLayout L T) {lf : LayoutFacts v} {ds' : List (String × (ExternalDeclaredV T))}
    (os : Owners L v.event ds')
    (senv : StepEnv L lf) (hev : Avail tb L T v.event) (hu : Got tb L T (.tuple [])) {heT : v.event.termCoded = true} :
    (xs : List (ReactionV T d v.event)) → (rcs : PerItem (ReactionDef L heT) xs) →
    (∀ x ∈ xs, ReactionOk tb L P ds H x) → (data : Term (L.sort d)) → (now : Term .int) → (ev : Term (L.sort v.event)) → (n : Term .int) →
    (q : Term .int) →
    Sound tb (fun _ => True) (encodeReactions L lf os senv heT xs rcs data now ev n q)
  | [], _, _, _, _, _, _, _ => trivial
  | x :: xs, rcs, h, data, now, ev, n, q => by
    have hx := h x (by simp)
    simp only [encodeReactions]
    refine sound_bind (ctorOf_sound hx.context _ _) fun _ _ => ?_
    refine sound_bind (collD_sound hL (avail_of_got hx.requests) fun g =>
      ⟨(Layout.HasWith_list.1 g).2.2, (Layout.HasWith_list.1 g).2.1⟩) fun _ _ => ?_
    refine sound_bind (findE_sound hL (avail_of_got hu) has_find_tuple) fun _ _ => ?_
    exact reactionSlots_sound os senv _ _ _ (ofSorted_ok (P := P) (ds := ds) (H := H) hx.context) (ofSorted_ok (P := P) (ds := ds) (H := H) hev) hev (x :: xs) rcs h _ _

end


section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {v : ServiceV T}
  {live : Option (List SiteId)}

structure CommandOk (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite)
    (v : ServiceV T) {s : Side} (x : CommandEntry T v.data v.event s) : Prop where
  validates : Sound tb (fun p => RulesOk tb L P ds H p.1) (RuleV.codes L x.validates)
  decide : Sound tb (fun p => CodeOk tb L P ds H _ p.1) (x.decide.code L)
  ensures : Sound tb (fun p => RulesOk tb L P ds H p.1) (RuleV.codes L x.ensures)
  payload : Avail tb L T x.payload
  rejection : Avail tb L T x.rejection

structure QueryOk (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite)
    (v : ServiceV T) {s : Side} (q : QueryEntry T v.data s) : Prop where
  validates : Sound tb (fun p => RulesOk tb L P ds H p.1) (RuleV.codes L q.validates)
  resolve : Sound tb (fun p => CodeOk tb L P ds H _ p.1) (q.resolve.code L)
  payload : Avail tb L T q.payload
  result : Avail tb L T q.result

def OwnOk (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite) (v : ServiceV T)
    (key : OwnKey) : Prop :=
  match ownShape v P key with
  | some (.command x _ Γ site _) => CommandOk tb L P ds H v x ∧ Got tb L T (.tuple Γ) ∧ SiteCodeOk tb L P ds H site.any
  | some (.query x _ Γ site _) => QueryOk tb L P ds H v x ∧ Got tb L T (.tuple Γ) ∧ SiteCodeOk tb L P ds H site.any
  | none => False

structure ServiceGot (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite)
    {v : ServiceV T} (lf : LayoutFacts v) : Prop where
  prelude : PreludeIn tb
  sorted : SortedLayout L lf.table
  data : Got tb L T v.data
  event : Got tb L T v.event
  caller : Got tb L T v.caller
  events : Got tb L T (.list v.event)
  unit : Got tb L T (.tuple [])
  table : Got tb L lf.table (pendingTable T)
  apply : Sound tb (fun p => CodeOk tb L P ds H _ p.1) (v.apply.code L)
  applyContext : Avail tb L T (Ty.applyContext v.data)
  invariants : Sound tb (fun p => RulesOk tb L P ds H p.1) (RuleV.codes L v.invariants)
  machines : ∀ m ∈ v.machines, MachineGot tb L m ∧ MachineCodes tb L P ds H m
  reactions : ∀ x ∈ v.reactions, ReactionOk tb L P ds H x
  commands : ∀ x ∈ v.commands, CommandOk tb L P ds H v x
  queries : ∀ q ∈ v.queries, QueryOk tb L P ds H v q
  ownCommands : ∀ x ∈ v.ownCommands, CommandOk tb L P ds H v x
  ownQueries : ∀ q ∈ v.ownQueries, QueryOk tb L P ds H v q
  subscriptions : ∀ i : Fin v.subscriptions.length, Avail tb L T (v.subscriptions.get i).event ∧
    Sound tb (fun p => CodeOk tb L P ds H _ p.1) ((v.subscriptions.get i).wrap.code L)
  owns : ∀ key ∈ L.ownsOf v.event, OwnOk tb L P ds H v key

theorem encodeEvents_sound {v : ServiceV T} {lf : LayoutFacts v} (h : ServiceGot tb L P ds H lf)
    (senv : ServiceEnv L P v lf) {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : CodeOk tb L P ds H _ apply)
    (now : Term .int) : (S : List (Slot [L.sort v.event])) → (data : Term (L.sort v.data)) → (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) →
    (n q : Term .int) → Sound tb (fun _ => True) (encodeEvents L v lf senv apply now S data xs n q)
  | [], _, _, _, _ => trivial
  | (f, ys) :: S, data, xs, n, q => by
    have hL := (lf.sortedLayout_pull h.sorted)
    simp only [encodeEvents]
    refine sound_bind (ctorOf_sound h.applyContext _ _) fun _ _ => ?_
    refine sound_bind (apply_sound happ ⟨ofSorted_ok (P := P) (ds := ds) (H := H) h.applyContext, (ofSorted_ok (P := P) (ds := ds) (H := H) (avail_of_got h.event)), trivial⟩ (avail_of_got h.data)) fun _ _ => ?_
    refine sound_bind (encodeMachines_sound hL _ h.machines senv.machines _ _ _ _)
      fun _ _ => ?_
    refine sound_bind (encodeStarts_sound hL senv.owners senv.toStepEnv _ (fun m hm => (h.machines m hm).1)
      senv.machines _ _ _) fun _ _ => ?_
    refine sound_bind (encodeReactions_sound hL senv.owners senv.toStepEnv (avail_of_got h.event) h.unit _ senv.code.reactions h.reactions _ _ _ _ _) fun _ _ => ?_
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

theorem encodeDecide_sound {v : ServiceV T} {lf : LayoutFacts v} (h : ServiceGot tb L P ds H lf)
    (senv : ServiceEnv L P v lf) {side : Side} {x : CommandEntry T v.data v.event side}
    (hx : CommandOk tb L P ds H v x) (D : Found L (Ty.result (.list v.event) x.rejection))
    (A : Found L (side.after v.data x.payload)) (hA : Avail tb L T (side.after v.data x.payload))
    {cc : CommandCode L x} (hdec : CodeOk tb L P ds H _ cc.decide) (hens : RulesOk tb L P ds H cc.ensures)
    {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : CodeOk tb L P ds H _ apply)
    {ctx : Code L (side.commandContext v.data x.payload)} (hctx : CodeOk tb L P ds H _ ctx) (data : Term (L.sort v.data)) (now : Term .int)
    (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) (n q : Term .int) :
    Sound tb (fun _ => True) (encodeDecide L v lf senv x cc D A apply ctx now data xs n q) := by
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

/-- A site's definition fails only where its body has a reportable gap. -/
theorem define_sound {Γ ps : List Ty} {r : Ty} {s : StructureFreeSite T Γ (.fn ps r)} {hps : ps.all Ty.termCoded = true}
    {hr : r.termCoded = true} (hs : SiteCodeOk tb L P ds H s.any) (hΓ : Got tb L T (.tuple Γ))
    (hp : ∀ u ∈ ps, Avail tb L T u) (hra : Avail tb L T r) : Sound tb (fun _ => True) (s.define L hps hr) := by
  unfold StructureFreeSite.define
  refine sound_bind (hs _ (paramCodes_ok Γ _ 0 fun u hu => avail_of_got (got_tuple hΓ u hu))) fun ⟨_, _⟩ hf => ?_
  exact sound_bind (apply_sound hf (paramCodes_ok ps hps _ hp) hra) fun _ _ => trivial

theorem encodeOwnCommand_sound {v : ServiceV T} {lf : LayoutFacts v} (h : ServiceGot tb L P ds H lf)
    (senv : ServiceEnv L P v lf) {x : OwnCommandV T v.data v.event} (hx : CommandOk tb L P ds H v x)
    {cc : CommandCode L x} (hacc : RulesOk tb L P ds H cc.validates) (hdec : CodeOk tb L P ds H _ cc.decide)
    (hens : RulesOk tb L P ds H cc.ensures) {Γ : List Ty}
    (d : SiteDef T L Γ [Ty.result Ty.nil x.rejection] (.list v.event))
    (N : Found L Ty.nil) (R : Found L (Ty.result Ty.nil x.rejection)) (σ : Codes L Γ) {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)}
    (happ : CodeOk tb L P ds H _ apply) (data : Term (L.sort v.data)) (now : Term .int) (fresh n q : Term .int) (payload : Term (L.sort x.payload))
    (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) (hm : x ∈ v.ownCommands) :
    Sound tb (fun _ => True)
      (encodeOwnCommand L v lf senv x hm cc N R d σ apply data now fresh n q payload xs) := by
  have hL := (lf.sortedLayout_pull h.sorted)
  unfold encodeOwnCommand
  have hctx := avail_ownCommandContext h.prelude (avail_of_got h.data) hx.payload (senv.ownCommandContexts x hm)
  refine sound_bind (encodeOwnAdmit_sound hacc hx.payload _) fun _ _ => ?_
  refine sound_bind (encodeDecide_sound h senv hx (senv.ownCommandResults x hm) (senv.ownAfters x hm)
    (avail_ownAfter h.prelude hctx (avail_of_got h.data) (senv.ownAfters x hm)) hdec hens happ
    (ofSorted_ok (P := P) (ds := ds) (H := H) hctx) _ _ _ _ _) fun _ _ => ?_
  exact sound_bind (encodeEvents_sound h senv happ _ _ _ _ _ _) fun _ _ => trivial

theorem encodeOwnQuery_sound {v : ServiceV T} {lf : LayoutFacts v} (h : ServiceGot tb L P ds H lf)
    (senv : ServiceEnv L P v lf) {x : OwnQueryV T v.data} (hx : QueryOk tb L P ds H v x)
    {qc : QueryCode L x} (hacc : RulesOk tb L P ds H qc.validates) (hres : CodeOk tb L P ds H _ qc.resolve) {Γ : List Ty}
    (d : SiteDef T L Γ [x.result] (.list v.event)) (σ : Codes L Γ) {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)}
    (happ : CodeOk tb L P ds H _ apply) (data : Term (L.sort v.data)) (now : Term .int) (n q : Term .int) (payload : Term (L.sort x.payload))
    (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines) (hm : x ∈ v.ownQueries) :
    Sound tb (fun _ => True)
      (encodeOwnQuery L v lf senv x hm qc d σ apply data now n q payload xs) := by
  unfold encodeOwnQuery
  refine sound_bind (encodeOwnAdmit_sound hacc hx.payload _) fun _ _ => ?_
  refine sound_bind (apply_sound hres ⟨ofSorted_ok (P := P) (ds := ds) (H := H)
    (avail_ownQueryContext h.prelude (avail_of_got h.data) hx.payload (senv.ownQueryContexts x hm)), trivial⟩ hx.result)
    fun _ _ => ?_
  exact sound_bind (encodeEvents_sound h senv happ _ _ _ _ _ _) fun _ _ => trivial

theorem encodeOwnKind_sound {v : ServiceV T} {lf : LayoutFacts v} (h : ServiceGot tb L P ds H lf)
    (senv : ServiceEnv L P v lf) (nR : Nat) {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)}
    (happ : CodeOk tb L P ds H _ apply) (data : Term (L.sort v.data)) (now : Term .int) (fresh n q : Term .int) (req : Term (.dt senv.dE)) (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines)
    (j : Nat) {key : OwnKey} (hk : key ∈ L.ownsOf v.event) :
    Sound tb (fun _ => True) (encodeOwnKind L P v lf senv nR apply data now fresh n q req xs j key hk) := by
  have hL := (lf.sortedLayout_pull h.sorted)
  have ho := h.owns key hk
  unfold OwnOk at ho
  unfold encodeOwnKind
  generalize senv.owns key hk = ent
  obtain ⟨sh, hsh, ⟨code, hcode⟩, ⟨resp, hresp⟩⟩ := ent
  subst hcode hresp
  rw [hsh] at ho
  cases sh with
  | command x hm Γ site htys =>
    obtain ⟨hx, hg, hs⟩ := ho
    refine sound_bind (commandCode_sound hx) fun _ ⟨h1, h2, h3⟩ => ?_
    have hra := avail_result h.prelude (avail_nil h.prelude (senv.own hk (by simp [htys]))) hx.rejection
      (senv.own hk (by simp [htys]))
    refine sound_bind (define_sound hs hg (by simpa using hra) (avail_of_got h.events)) fun _ _ => ?_
    exact sound_bind (encodeOwnCommand_sound h senv hx h1 h2 h3 _ _ _ _ happ _ _ _ _ _ _ _ hm) fun _ _ => trivial
  | query x hm Γ site _ =>
    obtain ⟨hx, hg, hs⟩ := ho
    refine sound_bind (queryCode_sound hx) fun _ ⟨h1, h2⟩ => ?_
    refine sound_bind (define_sound hs hg (by simpa using hx.result) (avail_of_got h.events)) fun _ _ => ?_
    exact sound_bind (encodeOwnQuery_sound h senv hx h1 h2 _ _ happ _ _ _ _ _ _ hm) fun _ _ => trivial

theorem ownCodesT_sound {v : ServiceV T} {lf : LayoutFacts v} (h : ServiceGot tb L P ds H lf) (senv : ServiceEnv L P v lf)
    {key : OwnKey} (hk : key ∈ L.ownsOf v.event) : Sound tb (fun _ => True) (ownCodesT L P v senv key hk) := by
  have ho := h.owns key hk
  unfold OwnOk at ho
  unfold ownCodesT
  generalize senv.owns key hk = ent
  obtain ⟨sh, hsh, ⟨code, hcode⟩, ⟨resp, hresp⟩⟩ := ent
  subst hcode hresp
  rw [hsh] at ho
  cases sh with
  | command x _ Γ site _ => exact sound_bind (commandCode_sound ho.1) fun _ _ => trivial
  | query x _ Γ site _ => exact sound_bind (queryCode_sound ho.1) fun _ _ => trivial

theorem sitesT_sound {v : ServiceV T} {lf : LayoutFacts v} (h : ServiceGot tb L P ds H lf) (senv : ServiceEnv L P v lf) :
    Sound tb (fun _ => True) (sitesT L P v senv) := by
  unfold sitesT
  split
  · trivial
  · exact sound_bind (sound_mapM _ fun k _ => ownCodesT_sound h senv k.2) fun _ _ => trivial

theorem encodeOwnStep_sound {v : ServiceV T} {lf : LayoutFacts v} (h : ServiceGot tb L P ds H lf)
    (senv : ServiceEnv L P v lf) {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : CodeOk tb L P ds H _ apply)
    (data : Term (L.sort v.data)) (now : Term .int) (fresh n q : Term .int) (req : Term (L.sort (.dsl .request [v.event]))) (xs : PerMachine (fun m => Term (L.sort m.table)) v.machines)
    (K : RequestKeys L v.event) :
    Sound tb (fun _ => True) (encodeOwnStep L P live v lf senv K apply data now fresh n q req xs) := by
  unfold encodeOwnStep
  refine sound_bind (sound_mapM _ fun k _ => ?_) fun _ _ => trivial
  exact sound_bind (encodeOwnKind_sound h senv _ happ _ _ _ _ _ _ _ _ (K.mem_owns k))
    fun _ _ => trivial

end


section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {v : ServiceV T}
  {live : Option (List SiteId)}

theorem encodeSettle_sound {v : ServiceV T} {lf : LayoutFacts v} (h : ServiceGot tb L P ds H lf)
    (senv : ServiceEnv L P v lf) {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : CodeOk tb L P ds H _ apply)
    (dflt : Term (L.sort (.dsl .request [v.event]))) (now : Term .int) : (fuel k : Nat) → (S : List (OwnSlot L v.event)) → (t : StepTerms L v lf) →
    Sound tb (fun _ => True) (encodeSettle L P live v lf senv apply dflt now fuel k S t)
  | 0, _, _, _ => trivial
  | f + 1, k, S, t => by
    simp only [encodeSettle]
    exact sound_bind (encodeOwnStep_sound h senv happ _ _ _ _ _ _ _ _) fun _ _ =>
      sound_bind (encodeSettle_sound h senv happ dflt now f (k + 1) _ _) fun _ _ => trivial

theorem instFitsT_sound {d e : Ty} {hdT : d.termCoded = true} :
    (ms : List (MachineV T d e)) → (∀ m ∈ ms, MachineGot tb L m ∧ MachineCodes tb L P ds H m) →
    (mes : PerMachine (MachineEnv L) ms) → (data : Term (L.sort d)) → Sound tb (fun _ => True) (instFitsT L hdT ms mes data)
  | [], _, .nil, _ => trivial
  | m :: ms, h, .cons me mes, data => by
    have hm := h m (List.mem_cons_self ..)
    simp only [instFitsT]
    rw [me.code.instances.2]
    refine sound_bind hm.2.instances fun ⟨ic, _⟩ hin => ?_
    refine sound_bind (apply_sound hin ⟨ofSorted_ok (P := P) (ds := ds) (H := H) hm.1.data, trivial⟩ (avail_of_got hm.1.bag)) fun _ _ => ?_
    exact sound_bind (instFitsT_sound ms (fun m' hm' => h m' (List.mem_cons_of_mem _ hm')) mes data) fun _ _ => trivial

theorem encodeFinish_sound {v : ServiceV T} {lf : LayoutFacts v} (h : ServiceGot tb L P ds H lf)
    (senv : ServiceEnv L P v lf) {apply : Code L (Ty.fn [Ty.applyContext v.data, v.event] v.data)} (happ : CodeOk tb L P ds H _ apply)
    {inv : RulesCode L v.data} (hinv : RulesOk tb L P ds H inv) (now : Term .int) (fresh : Term .int) (pending : Term (L.sort (pendingTable T)))
    (o : EventsOut L v lf) : Sound tb (fun _ => True) (encodeFinish L P live v lf senv apply inv now fresh pending o) := by
  have hL := (lf.sortedLayout_pull h.sorted)
  unfold encodeFinish
  refine sound_bind (encodeSettle_sound h senv happ _ _ _ _ _ _) fun _ _ => ?_
  refine sound_bind (encodePending_sound h.sorted h.table _ _) fun _ _ => ?_
  refine sound_bind (encodeInvariants_sound hinv (avail_of_got h.data) _) fun _ _ => ?_
  exact sound_bind (encodeInstChecks_sound _ h.machines senv.machines _ _ _) fun _ _ =>
    sound_bind (instFitsT_sound _ h.machines senv.machines _) fun _ _ => trivial

theorem encodeCommand_sound {v : ServiceV T} {lf : LayoutFacts v} (h : ServiceGot tb L P ds H lf)
    (senv : ServiceEnv L P v lf) {x : CommandV T v.data v.event v.caller} (hx : CommandOk tb L P ds H v x)
    {ce : CommandEnv L v x} (hacc : RulesOk tb L P ds H ce.code.validates) (hdec : CodeOk tb L P ds H _ ce.code.decide)
    (hens : RulesOk tb L P ds H ce.code.ensures) {fin : ServiceCode L v} (happ : CodeOk tb L P ds H _ fin.apply)
    (hinv : RulesOk tb L P ds H fin.invariants) (S : SymState L v) (caller : Term (L.sort v.caller)) (payload : Term (L.sort x.payload)) (hm : x ∈ v.commands) :
    Sound tb (fun _ => True) (encodeCommand L P live v lf senv x hm ce fin S caller payload) := by
  have hL := (lf.sortedLayout_pull h.sorted)
  unfold encodeCommand encodeCommandWith
  have hctx := avail_commandContext h.prelude (avail_of_got h.data) (avail_of_got h.caller) hx.payload (senv.commandContexts x hm)
  refine sound_bind (encodeAdmit_sound hL hacc (avail_of_got h.caller) hx.payload _ _ _) fun _ _ => ?_
  refine sound_bind (encodeDecide_sound h senv hx (senv.commandResults x hm) (senv.afters x hm)
    (avail_after h.prelude hctx (avail_of_got h.data) (senv.afters x hm)) hdec hens happ
    (ofSorted_ok (P := P) (ds := ds) (H := H) hctx) _ _ _ _ _) fun _ _ => ?_
  exact sound_bind (encodeFinish_sound h senv happ hinv _ _ _ _) fun _ _ => trivial

theorem encodeWrap_sound {i : Fin v.subscriptions.length} (w : HandlerDef L [(v.subscriptions.get i).event] v.event)
    (value : Term (L.sort (v.subscriptions.get i).event)) {tys : TermTys v} :
    Sound tb (fun _ => True) (encodeWrap tys w value) :=
  trivial

theorem encodeEvent_sound {v : ServiceV T} {lf : LayoutFacts v} (h : ServiceGot tb L P ds H lf)
    (senv : ServiceEnv L P v lf) {fin : ServiceCode L v} (ha : CodeOk tb L P ds H _ fin.apply)
    (hn : RulesOk tb L P ds H fin.invariants) {i : Fin v.subscriptions.length}
    (w : HandlerDef L [(v.subscriptions.get i).event] v.event) (S : SymState L v) (value : Term (L.sort (v.subscriptions.get i).event)) :
    Sound tb (fun _ => True) (encodeEvent L P live v lf senv fin w S value) := by
  unfold encodeEvent encodeEventWith
  refine sound_bind (encodeWrap_sound w _) fun _ _ => ?_
  refine sound_bind (encodeEvents_sound h senv ha _ _ _ _ _ _) fun _ _ => ?_
  exact sound_bind (encodeFinish_sound h senv ha hn _ _ _ _) fun _ _ => trivial

end


section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {v : ServiceV T}
  {live : Option (List SiteId)}

structure ResponseOk (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite)
    {e : Ty} (sh : PendingShape T e) : Prop where
  responseΓ : Got tb L T (.tuple sh.responseΓ)
  ensuresΓ : Got tb L T (.tuple sh.ensuresΓ)
  payload : Avail tb L T sh.payload
  response : Avail tb L T (responseTy sh.result sh.rejection)
  onResponse : SiteCodeOk tb L P ds H sh.onResponse.any
  ensures : ∀ s ∈ sh.ensures.get?, SiteCodeOk tb L P ds H s.2.any

theorem ensuresDefine_sound {e : Ty} {sh : PendingShape T e} (ha : ResponseOk tb L P ds H sh)
    (hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true) :
    Sound tb (fun _ => True) (sh.ensuresDefine L hsh) := by
  unfold ExternalShape.ensuresDefine
  split
  · trivial
  · rename_i Γ es hes
    have hg : Got tb L T (.tuple Γ) := by
      have h := ha.ensuresΓ
      rwa [ExternalShape.ensuresΓ, Ensures.capturedΓ_of_get? hes] at h
    have hd := define_sound (hps := by simp [hsh.1, responseTy_termCoded hsh.2]) (hr := rfl)
      (ha.ensures ⟨Γ, es⟩ (by simp [hes])) hg (by simpa using ⟨ha.payload, ha.response⟩) avail_bool
    revert hd
    cases es.define L _ rfl <;> exact id

theorem encodeResponse_sound {v : ServiceV T} {lf : LayoutFacts v} (h : ServiceGot tb L P ds H lf)
    (k : Nat) {sh : PendingShape T v.event} (ha : ResponseOk tb L P ds H sh) (senv : ServiceEnv L P v lf) (j : Fin senv.nT)
    {fin : ServiceCode L v} (happ : CodeOk tb L P ds H _ fin.apply) (hinv : RulesOk tb L P ds H fin.invariants) (S : SymState L v)
    (to : Term .int) (value : Term (L.sort (responseTy sh.result sh.rejection))) {hm : sh ∈ lf.shapes} {hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true}
    (rd : ResponseDefs L sh) :
    Sound tb (fun _ => True) (encodeResponse L P live lf k sh hm hsh rd senv j fin S to value) := by
  unfold encodeResponse encodeResponseWith
  refine sound_bind (Memo.subst rd.onResponse (p := Sound tb (fun _ => True))
    (define_sound ha.onResponse ha.responseΓ (by simpa using ha.response) (avail_of_got h.events))) fun _ _ => ?_
  refine sound_bind (Memo.subst rd.ensures (p := Sound tb (fun _ => True)) (ensuresDefine_sound ha rd.hsh)) fun _ _ => ?_
  dsimp only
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

theorem encodeFire_sound (hL : SortedLayout L T) {m : MachineV T d e} (h : MachineGot tb L m) (me : MachineEnv L m)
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
    rw [me.code.timer.2]
    refine sound_bind hm.2.timer fun _ htc => ?_
    exact sound_bind (encodeTimers_sound hm.1 me htc _ _) fun _ _ =>
      sound_bind (timersAll_sound ms (fun m' hm' => h m' (by simp [hm'])) mes xs _) fun _ _ => trivial

theorem encodeFires_sound (hL : SortedLayout L T) :
    (ms : List (MachineV T d e)) → (∀ m ∈ ms, MachineGot tb L m ∧ MachineCodes tb L P ds H m) →
    (mes : PerMachine (MachineEnv L) ms) →
    (tmss : PerMachine (fun m => List (InstanceSlot L m × Term (L.sort (Ty.option (Ty.timer m.state))))) ms) → (tm : Option ((j : Fin ms.length) × Term (L.sort (ms.get j).key))) →
    (data : Term (L.sort d)) → (now : Term .int) → Sound tb (fun _ => True) (encodeFires L ms mes tmss tm data now)
  | [], _, .nil, .nil, _, _, _ => trivial
  | m :: ms, h, .cons me mes, .cons tms tmss, tm, data, now => by
    have hm := h m (by simp)
    simp only [encodeFires]
    rw [me.code.entry.2]
    refine sound_bind hm.2.entry fun _ hfx => ?_
    exact sound_bind (encodeFire_sound hL hm.1 me hfx _ _ _ _) fun _ _ =>
      sound_bind (encodeFires_sound hL ms (fun m' hm' => h m' (by simp [hm'])) mes tmss _ _ _) fun _ _ => trivial

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {v : ServiceV T}
  {live : Option (List SiteId)}

theorem encodeClock_sound {v : ServiceV T} {lf : LayoutFacts v} (h : ServiceGot tb L P ds H lf)
    (senv : ServiceEnv L P v lf) {fin : ServiceCode L v} (happ : CodeOk tb L P ds H _ fin.apply)
    (hinv : RulesOk tb L P ds H fin.invariants) (S : SymState L v) (time : Term .int) (tm : Option ((j : Fin v.machines.length) × Term (L.sort (v.machines.get j).key))) :
    Sound tb (fun _ => True) (encodeClock L P live v lf senv fin S time tm) := by
  unfold encodeClock encodeClockWith
  refine sound_bind (timersAll_sound _ h.machines senv.machines _ _) fun _ _ => ?_
  refine sound_bind (encodeFires_sound (lf.sortedLayout_pull h.sorted) _ h.machines senv.machines _ _ _ _)
    fun _ _ => ?_
  exact sound_bind (encodeFinish_sound h senv happ hinv _ _ _ _) fun _ _ => trivial

end


section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite} {v : ServiceV T}
  {live : Option (List SiteId)}

theorem serviceCode_sound {v : ServiceV T} {lf : LayoutFacts v} (h : ServiceGot tb L P ds H lf) :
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

theorem encodeStep_sound {lf : LayoutFacts v} (h : ServiceGot tb L P ds H lf)
    (hans : ∀ sh ∈ lf.shapes, ResponseOk tb L P ds H sh) (senv : ServiceEnv L P v lf)
    (S : SymState L v) (inp : SymInput L v lf senv.nT) :
    Sound tb (fun _ => True) (encodeStep L P v senv S inp) := by
  unfold encodeStep encodeStepWith
  rw [senv.code.service.2]
  refine sound_bind (serviceCode_sound h) fun fin ⟨happ, hinv⟩ => ?_
  cases inp with
  | command i caller payload =>
    have hx := h.commands _ (List.get_mem v.commands i)
    refine sound_bind (Memo.subst _ (commandEnv_sound hx h.caller.within)) fun _ ⟨h1, h2, h3⟩ => ?_
    exact sound_bind (encodeCommand_sound h senv hx h1 h2 h3 happ hinv _ _ _ (List.get_mem v.commands i)) fun ⟨_, _⟩ _ =>
      sound_bind (sitesT_sound h senv) fun _ _ => trivial
  | query i caller payload =>
    have hq := h.queries _ (List.get_mem v.queries i)
    refine sound_bind (Memo.subst _ (queryEnv_sound hq h.caller.within)) fun _ ⟨h1, h2⟩ => ?_
    exact sound_bind (encodeQuery_sound (lf.sortedLayout_pull h.sorted) h.prelude _ _ _ _ h1 h2 (avail_of_got h.caller) hq.payload hq.result
      (avail_of_got h.data) _ _ _) fun _ _ => trivial
  | response k j to value =>
    exact sound_bind (encodeResponse_sound h k (hans _ (List.getElem_mem k.2)) senv j happ hinv _ _ _ (senv.responses.get k))
      fun ⟨_, _⟩ _ =>
      sound_bind (sitesT_sound h senv) fun _ _ => trivial
  | unmatched t to value => trivial
  | event i value =>
    refine sound_bind (Memo.subst (senv.code.wraps.get i).wrap (Closure.define_sound (h.subscriptions i).2
      (by simpa using (h.subscriptions i).1) (avail_of_got h.event))) fun w _ => ?_
    exact sound_bind (encodeEvent_sound h senv happ hinv w _ _) fun ⟨_, _⟩ _ =>
      sound_bind (sitesT_sound h senv) fun _ _ => trivial
  | clock | timer =>
    exact sound_bind (encodeClock_sound h senv happ hinv _ _ _) fun ⟨_, _⟩ _ =>
      sound_bind (sitesT_sound h senv) fun _ _ => trivial

end


section
variable (v : ServiceV T) {bnd : BoundsV T Nat v.data}

theorem avail_use {lf : LayoutFacts v} (hw : ∀ t ∈ useTys lf (Layout.kindsOf lf), t.within T.size = true) {t : Ty}
    (ht : t ∈ useTys lf (Layout.kindsOf lf)) : Avail T.layoutSize (Layout.ofService lf bnd) T t :=
  avail_ofService lf bnd (List.mem_append_right _ ht) (hw t ht)

theorem avail_stepTy {lf : LayoutFacts v} {t : Ty} (ht : t ∈ stepTys v) (hw : t.within T.size = true) :
    Avail T.layoutSize (Layout.ofService lf bnd) T t :=
  avail_ofService lf bnd (List.mem_append_left _ (List.mem_append_left _ ht)) hw

theorem got_of_avail {L : Layout} {t : Ty} (h : Avail tb L T t) (hs : t.sorted T = true) : Got tb L T t := ⟨h hs, hs, h.within⟩

/-- A layout fact under the table with a pushed declaration holds under the table before it. -/
theorem Got.pull {L : Layout} {d : CheckedDecl T.size} {t : Ty} (h : Got tb L (T.push d) t) : Got tb L T t :=
  ⟨Layout.Has_pull d h.has, Ty.sorted_pull d t h.sorted, h.within⟩

theorem LayoutFacts.got_pull {v : ServiceV T} (lf : LayoutFacts v) {L : Layout} {t : Ty}
    (h : Got tb L lf.table t) : Got tb L T t :=
  Got.pull (lf.toPush h)

theorem count_ofService {lf : LayoutFacts v} {t : Ty} {x : Nat × Nat} (h : (Layout.ofService lf bnd).find? t = some x) :
    x.2 = Layout.requestSlots (stepSlots v bnd (heldColls lf) (reachLits v) (reachCaps v)) (Layout.kindsOf lf) t := by
  have := ofService_count lf bnd (t := t) (by simp [h])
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

theorem ownersOk_ofService (v : ServiceV T) {lf : LayoutFacts v} {bnd : BoundsV T Nat v.data} :
    ∀ key ∈ (Layout.ofService lf bnd).externalsOf v.event, (key.owner v.declared).isSome = true := by
  intro key hk
  simp only [Layout.externalsOf, List.mem_filter] at hk
  obtain ⟨hk, hev⟩ := hk
  rw [(allSorted_ofService lf).2.1] at hk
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

theorem sorted_of_encodes : (t : Ty) → t.encodes T = true → t.sorted T = true
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => by simp
  | .list t, he => by rw [Ty.encodes_list] at he; rw [Ty.sorted_list]; exact sorted_of_encodes t he
  | .bag t, he => by rw [Ty.encodes_bag] at he; rw [Ty.sorted_bag]; exact sorted_of_encodes t he
  | .tuple ts, he => by
    simp only [Ty.encodes_tuple, List.all_eq_true] at he
    simp only [Ty.sorted_tuple, Ty.sorteds_iff]
    exact fun t ht => sorted_of_encodes t (he t ht)
  | .adt i a, he => by
    simp only [Ty.sorted_adt, List.all_eq_true]
    simp only [Ty.encodes_adt, List.all_eq_true] at he
    exact fun x hx t ht => sorted_of_encodes t (he x hx t ht)
  | .table k v, he => by
    rw [Ty.encodes_table, Bool.and_eq_true] at he
    rw [Ty.sorted_table, Bool.and_eq_true]
    exact ⟨sorted_of_encodes k he.1, sorted_of_encodes v he.2⟩
  | .fn .., he | .param _, he | .dsl .., he => by simp at he
termination_by t => t.size T

theorem _root_.Tazuna.Ir.Checked.termTys {P : List (AnySite T)} {v : ServiceV T} (hk : Checked P v) : TermTys v := by
  have hs := stateTysOk_iff.1 hk.stateTysOk
  have hw : ∀ t ∈ v.wireTys, t.termCoded = true := fun t ht => by
    have h := hk.wire
    simp only [ServiceIn.wireOk, List.all_eq_true, Bool.and_eq_true] at h
    exact Ty.termCoded_of_comparable (h t ht).2
  have hl : ∀ what t, (what, t) ∈ v.lineTypes → t.termCoded = true := fun _ _ h => hw _ (ServiceIn.wire_of_line h)
  refine ⟨Ty.termCoded_of_comparable (comparable_of_embeddable _ hs.1.1),
    Ty.termCoded_of_comparable (comparable_of_embeddable _ hs.2.2.2.1.1),
    Ty.termCoded_of_comparable (comparable_of_embeddable _ hs.2.2.2.2.1),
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

theorem pendingTable_within : (pendingTable T).within T.layoutSize = true := by
  simp [pendingTable, pendingEntry]

section
variable {c : CheckedSpec T} {v : ServiceV T} {lf : LayoutFacts v} {bnd : BoundsV T Nat v.data} (hv : v ∈ c.spec.services)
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

theorem own_root {key : OwnKey} (hk : key ∈ (Layout.kindsOf lf).owns) {Γ : List Ty} {t : Ty}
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

theorem ownShape_some {key : OwnKey} (hk : key ∈ (Layout.kindsOf lf).owns) (hev : (Ty.same key.event v.event).isSome = true) :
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
    (hk : OwnKey.command e n i j a ∈ (Layout.kindsOf lf).owns) : ∃ x ∈ v.ownCommands, j = x.rejection := by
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

theorem ownKey_response {key : OwnKey} (hk : key ∈ (Layout.kindsOf lf).owns) :
    (Ty.tuple key.response.Γ).within T.size = true := by
  simp only [Layout.kindsOf] at hk
  rw [mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter] at hk
  obtain ⟨r, hr, hk⟩ := List.mem_flatMap.1 hk.1
  obtain ⟨w, -, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨h, -, hk⟩ := List.mem_flatMap.1 hk
  have hfin : ∀ {u : Ty} {s' : (Γ : List Ty) × StructureFreeSite T Γ u}, s' ∈ sitesOf (w.sitesIn (r.2.uses sitesC)) u →
      (Ty.tuple s'.1).within T.size = true := fun hs' =>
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
    (∀ t ∈ sh.fields, t.within T.size = true) ∧ (responseTy sh.result sh.rejection).within T.size = true := by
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

theorem shape_ground : ∀ sh ∈ shapes v, ∀ t ∈ sh.fields, t.paramsBelow 0 = true :=
  shapes_ground (c.ok v hv) (fun x hx => (c.program.sitesOk x hx).below rfl) (c.checked v hv).reach

/-- The service's record, built once per service: its pending shapes and its layout table. -/
def LayoutFacts.ofService : LayoutFacts v :=
  LayoutFacts.build (c.within v hv).decl (fun _ hsh => shape_within hv hsh) (shape_ground hv)

/-- The step's own types are within the table the layout reads: the spec's types and the service's pending type. -/
theorem stepTys_within : ∀ t ∈ stepTys v, t.within T.layoutSize = true := by
  have hw := c.within v hv
  have up {t : Ty} (h : t.within T.size = true) : t.within T.layoutSize = true := Ty.within_mono (Nat.le_succ _) t h
  intro t ht
  simp only [stepTys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ht
  rcases ht with (((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
  · exact up hw.decl.data
  · exact up hw.decl.event
  · exact up hw.decl.caller
  · exact up (by simp [hw.decl.event])
  · exact pendingTable_within
  · simp
  · exact up (by simp [MachineV.table, hw.decl.machines m hm])
  · exact up (by simp [hw.decl.machines m hm])
  · exact up (by simp [hw.decl.event])

/-- The types a step uses are the spec's: within its table. -/
theorem useTys_within_spec : ∀ t ∈ useTys lf (Layout.kindsOf lf), t.within T.size = true := by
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
  · exact (lf.shapesWithin _ hsh).2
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

theorem useTys_within : ∀ t ∈ useTys lf (Layout.kindsOf lf), t.within T.layoutSize = true :=
  fun t ht => Ty.within_mono (Nat.le_succ _) t (useTys_within_spec (lf := lf) hv t ht)

theorem machineGot_ofService {m : MachineV T v.data v.event} (hm : m ∈ v.machines) :
    MachineGot T.layoutSize (Layout.ofService lf bnd) m := by
  have chk := c.checked v hv
  have hw := c.within v hv
  obtain ⟨⟨her, -⟩, hms, -, ⟨hee, -⟩, -⟩ := stateTysOk_iff.1 chk.stateTysOk
  have ht := sorted_of_embeddable _ (hms m hm).1
  have hkey : m.key.sorted T = true := by simp only [MachineV.table, Ty.sorted_table, Bool.and_eq_true] at ht; exact ht.1
  have hst : m.state.sorted T = true := by
    simp only [MachineV.table, Ty.sorted_table, Bool.and_eq_true] at ht; exact ht.2
  have hu : ∀ t ∈ [Ty.machineContext v.data m.key m.state, Ty.next m.state, Ty.option (Ty.timer m.state), .bag m.key,
      Ty.timerContext v.data m.key m.state],
      t ∈ useTys lf (Layout.kindsOf lf) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨m, hm, ht⟩)))))))
  refine ⟨got_of_avail (avail_stepTy v (table_mem_stepTys hm) (by simp [MachineV.table, hw.decl.machines m hm])) ht, avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp)),
    avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp)),
    got_of_avail (avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp))) (by simp [Ty.next, Alt.tys, hst]),
    got_of_avail (avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp)))
      (by simp [Ty.option, Ty.timer, Alt.tys, hst]),
    got_of_avail (avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp))) (by simp [hkey]), chk.keys m hm, ?_,
    avail_stepTy v (by simp [stepTys]) hw.decl.data, avail_stepTy v (by simp [stepTys]) hw.decl.event,
    got_of_avail (avail_stepTy v (requests_mem_stepTys hm) (by simp [hw.decl.event])) (by simp [sorted_of_embeddable _ hee]),
    got_of_avail (avail_stepTy v (keyTuple_mem_stepTys hm) (by simp [(hw.decl.machines m hm).1])) (by simp [hkey])⟩
  intro x y hx hy
  rw [count_ofService v hx, count_ofService v hy]
  have hany : v.machines.any (fun m' => (Ty.same m'.table m.table).isSome) = true :=
    List.any_eq_true.2 ⟨m, hm, Ty_same_self _⟩
  simp only [Layout.requestSlots, MachineV.table]
  exact stepSlots_instances v bnd (heldColls lf) (reachLits v) (reachCaps v) hany


theorem sorted_of_line {what : String} {t : Ty} (h : (what, t) ∈ v.lineTypes) : t.sorted T = true := by
  have he := (c.checked v hv).wire
  simp only [ServiceIn.wireOk, List.all_eq_true, Bool.and_eq_true] at he
  exact sorted_of_encodes _ (he _ (ServiceIn.wire_of_line h)).1

theorem commandTys_ofService {x : CommandV T v.data v.event v.caller} (hx : x ∈ v.commands) :
    Got T.layoutSize (Layout.ofService lf bnd) T (Ty.commandContext v.data v.caller x.payload) ∧
      Got T.layoutSize (Layout.ofService lf bnd) T (Ty.result (.list v.event) x.rejection) ∧
      Got T.layoutSize (Layout.ofService lf bnd) T (Ty.after v.data v.caller x.payload) := by
  obtain ⟨⟨her, -⟩, -, -, ⟨hee, -⟩, ⟨hec, -⟩⟩ := stateTysOk_iff.1 (c.checked v hv).stateTysOk
  have hl : ∀ what t, (what, t) ∈ [(x.name ++ " payload", x.payload), (x.name ++ " rejection", x.rejection)] →
      t.sorted T = true := fun what t ht => sorted_of_line hv (what := what) (by
    simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inl (.inr ⟨x, hx, ht⟩))))
  have hu : ∀ t ∈ [Ty.commandContext v.data v.caller x.payload, Ty.result (.list v.event) x.rejection, x.payload,
      Ty.after v.data v.caller x.payload], t ∈ useTys lf (Layout.kindsOf lf) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨x, hx, ht⟩))))))
  exact ⟨got_of_avail (avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp))) (by
      simp [Ty.commandContext, Alt.tys, sorted_of_embeddable _ her, sorted_of_embeddable _ hec, hl (x.name ++ " payload") x.payload (by simp)]),
    got_of_avail (avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp))) (by
      simp [Ty.result, Alt.tys, sorted_of_embeddable _ hee, hl (x.name ++ " rejection") x.rejection (by simp)]),
    got_of_avail (avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp))) (by
      simp [Ty.after, Ty.commandContext, Alt.tys, sorted_of_embeddable _ her, sorted_of_embeddable _ hec, hl (x.name ++ " payload") x.payload (by simp)])⟩

theorem ownCommandTys_ofService {x : OwnCommandV T v.data v.event} (hx : x ∈ v.ownCommands) :
    Got T.layoutSize (Layout.ofService lf bnd) T (Ty.ownCommandContext v.data x.payload) ∧
      Got T.layoutSize (Layout.ofService lf bnd) T (Ty.result (.list v.event) x.rejection) ∧
      Got T.layoutSize (Layout.ofService lf bnd) T (Ty.ownAfter v.data x.payload) := by
  obtain ⟨⟨her, -⟩, -, -, ⟨hee, -⟩, -⟩ := stateTysOk_iff.1 (c.checked v hv).stateTysOk
  have hl : ∀ what t, (what, t) ∈ [(x.name ++ " payload", x.payload), (x.name ++ " rejection", x.rejection)] →
      t.sorted T = true := fun what t ht => sorted_of_line hv (what := what) (by
    simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨x, hx, ht⟩))
  have hu : ∀ t ∈ [Ty.ownCommandContext v.data x.payload, Ty.result (.list v.event) x.rejection, x.payload,
      Ty.ownAfter v.data x.payload], t ∈ useTys lf (Layout.kindsOf lf) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inr ⟨x, hx, ht⟩))))
  exact ⟨got_of_avail (avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp))) (by
      simp [Ty.ownCommandContext, Alt.tys, sorted_of_embeddable _ her, hl (x.name ++ " payload") x.payload (by simp)]),
    got_of_avail (avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp))) (by
      simp [Ty.result, Alt.tys, sorted_of_embeddable _ hee, hl (x.name ++ " rejection") x.rejection (by simp)]),
    got_of_avail (avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp))) (by
      simp [Ty.ownAfter, Ty.ownCommandContext, Alt.tys, sorted_of_embeddable _ her, hl (x.name ++ " payload") x.payload (by simp)])⟩

theorem commandOk_ofService {x : CommandV T v.data v.event v.caller} (hx : x ∈ v.commands) :
    CommandOk T.layoutSize (Layout.ofService lf bnd) c.P v.declared c.program.defs.handles v x := by
  have chk := c.checked v hv
  have hr := chk.reach.commands x hx
  have hx' := root_command hx
  exact ⟨ruleCodes_sound fun r h => Fun.code_ofService c hv _ (hr.validates r h) (hx'.1 r h),
    Fun.code_ofService c hv _ hr.decide hx'.2.1,
    ruleCodes_sound fun r h => Fun.code_ofService c hv _ (hr.ensures r h) (hx'.2.2 r h),
    avail_use v (useTys_within_spec (lf := lf) hv) (by simp only [useTys, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨x, hx, by simp⟩))))))),
    ⟨Ty.within_mono (Nat.le_succ _) _ ((c.within v hv).command hx).2, fun _ => (got_adt (commandTys_ofService hv hx).2.1 ⟨"Error", [⟨none, x.rejection⟩]⟩ (by simp) x.rejection (by simp [Alt.tys])).1⟩⟩

theorem ownCommandOk_ofService {x : OwnCommandV T v.data v.event} (hx : x ∈ v.ownCommands) :
    CommandOk T.layoutSize (Layout.ofService lf bnd) c.P v.declared c.program.defs.handles v x := by
  have chk := c.checked v hv
  have hr := chk.reach.ownCommands x hx
  have hx' := root_ownCommand hx
  exact ⟨ruleCodes_sound fun r h => Fun.code_ofService c hv _ (hr.validates r h) (hx'.1 r h),
    Fun.code_ofService c hv _ hr.decide hx'.2.1,
    ruleCodes_sound fun r h => Fun.code_ofService c hv _ (hr.ensures r h) (hx'.2.2 r h),
    avail_use v (useTys_within_spec (lf := lf) hv) (by simp only [useTys, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inl (.inl (.inr ⟨x, hx, by simp⟩))))),
    ⟨Ty.within_mono (Nat.le_succ _) _ ((c.within v hv).ownCommand hx).2, fun _ => (got_adt (ownCommandTys_ofService hv hx).2.1 ⟨"Error", [⟨none, x.rejection⟩]⟩ (by simp) x.rejection (by simp [Alt.tys])).1⟩⟩

theorem queryOk_ofService {q : QueryV T v.data v.caller} (hq : q ∈ v.queries) :
    QueryOk T.layoutSize (Layout.ofService lf bnd) c.P v.declared c.program.defs.handles v q := by
  have chk := c.checked v hv
  have hu : ∀ t ∈ [Ty.queryContext v.data v.caller q.payload, q.result, q.payload],
      t ∈ useTys lf (Layout.kindsOf lf) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inl (.inr ⟨q, hq, ht⟩)))))
  have hr := chk.reach.queries q hq
  have hq' := root_query hq
  exact ⟨ruleCodes_sound fun r h => Fun.code_ofService c hv _ (hr.validates r h) (hq'.1 r h),
    Fun.code_ofService c hv _ hr.resolve hq'.2,
    avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp)), avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp))⟩

theorem ownQueryOk_ofService {q : OwnQueryV T v.data} (hq : q ∈ v.ownQueries) :
    QueryOk T.layoutSize (Layout.ofService lf bnd) c.P v.declared c.program.defs.handles v q := by
  have chk := c.checked v hv
  have hu : ∀ t ∈ [Ty.ownQueryContext v.data q.payload, q.result, q.payload],
      t ∈ useTys lf (Layout.kindsOf lf) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inr ⟨q, hq, ht⟩)))
  have hr := chk.reach.ownQueries q hq
  have hq' := root_ownQuery hq
  exact ⟨ruleCodes_sound fun r h => Fun.code_ofService c hv _ (hr.validates r h) (hq'.1 r h),
    Fun.code_ofService c hv _ hr.resolve hq'.2,
    avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp)), avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp))⟩

theorem queryContext_ofService {q : QueryV T v.data v.caller} (hq : q ∈ v.queries) :
    Got T.layoutSize (Layout.ofService lf bnd) T (Ty.queryContext v.data v.caller q.payload) := by
  obtain ⟨⟨her, -⟩, -, -, -, ⟨hec, -⟩⟩ := stateTysOk_iff.1 (c.checked v hv).stateTysOk
  refine got_of_avail (avail_use v (useTys_within_spec (lf := lf) hv) ?_) ?_
  · simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inl (.inr ⟨q, hq, by simp⟩)))))
  · simp [Ty.queryContext, Alt.tys, sorted_of_embeddable _ her, sorted_of_embeddable _ hec, sorted_of_line hv (what := q.name ++ " payload") (t := q.payload) (by
        simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inr ⟨q, hq, by simp⟩)))]

theorem ownQueryContext_ofService {q : OwnQueryV T v.data} (hq : q ∈ v.ownQueries) :
    Got T.layoutSize (Layout.ofService lf bnd) T (Ty.ownQueryContext v.data q.payload) := by
  obtain ⟨⟨her, -⟩, -, -, -, -⟩ := stateTysOk_iff.1 (c.checked v hv).stateTysOk
  refine got_of_avail (avail_use v (useTys_within_spec (lf := lf) hv) ?_) ?_
  · simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inr ⟨q, hq, by simp⟩)))
  · simp [Ty.ownQueryContext, Alt.tys, sorted_of_embeddable _ her, sorted_of_line hv (what := q.name ++ " payload") (t := q.payload) (by
        simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]; exact .inr ⟨q, hq, by simp⟩)]

theorem ownTys_ofService {key : OwnKey} (hk : key ∈ (Layout.ofService lf bnd).ownsOf v.event) :
    ∀ t ∈ key.stepTys, ((Layout.ofService lf bnd).find? t).isSome = true := by
  have hkK : key ∈ (Layout.kindsOf lf).owns := by
    rw [← (allSorted_ofService lf).2.2]; exact (List.mem_filter.1 hk).1
  have hf := ((kindsOf_fields lf).2 key hkK).1
  have hu : ∀ t ∈ key.stepTys, t ∈ useTys lf (Layout.kindsOf lf) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inr ⟨key, hkK, ht⟩
  cases key with
  | command e n i j a =>
    obtain ⟨x, hx, rfl⟩ := ownKey_rejection hv hkK
    have hrj : x.rejection.sorted T = true := by
      have := (ownCommandTys_ofService (bnd := bnd) (lf := lf) hv hx).2.1.2
      simp [Ty.result, Alt.tys] at this
      exact this.2
    simp only [OwnKey.fields, Ty.sorteds_cons, Ty.sorteds_nil, Bool.and_true, Bool.and_eq_true] at hf
    intro t ht
    have hut := hu t ht
    simp only [OwnKey.stepTys, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact has_find (avail_use v (useTys_within_spec (lf := lf) hv) hut (by simp [Ty.nil, Alt.tys]))
    · exact has_find (avail_use v (useTys_within_spec (lf := lf) hv) hut (by simp [Ty.result, Ty.nil, Alt.tys, hrj]))
    · exact has_find_tuple (avail_use v (useTys_within_spec (lf := lf) hv) hut (lf.sorted_pull _ hf.2))
  | query e n i o a =>
    simp only [OwnKey.fields, Ty.sorteds_cons, Ty.sorteds_nil, Bool.and_true, Bool.and_eq_true] at hf
    intro t ht
    have hut := hu t ht
    simp only [OwnKey.stepTys, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    exact has_find_tuple (avail_use v (useTys_within_spec (lf := lf) hv) hut (lf.sorted_pull _ hf.2))

theorem ownOk_ofService {key : OwnKey} (hk : key ∈ (Layout.ofService lf bnd).ownsOf v.event) :
    OwnOk T.layoutSize (Layout.ofService lf bnd) c.P v.declared c.program.defs.handles v key := by
  have hkK : key ∈ (Layout.kindsOf lf).owns := by
    rw [← (allSorted_ofService lf).2.2]; exact (List.mem_filter.1 hk).1
  have hf := ((kindsOf_fields lf).2 key hkK).1
  have hu : ∀ t ∈ key.stepTys, t ∈ useTys lf (Layout.kindsOf lf) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inr ⟨key, hkK, ht⟩
  unfold OwnOk
  split
  · rename_i x hx Γ site _ hsh
    obtain ⟨hm, e, n, i, a, rfl, rfl, hsite⟩ := ownShape_command hsh
    simp only [OwnKey.fields, Ty.sorteds_cons, Ty.sorteds_nil, Bool.and_true, Bool.and_eq_true] at hf
    exact ⟨ownCommandOk_ofService hv hx, got_of_avail (avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp [OwnKey.stepTys]))) (lf.sorted_pull _ hf.2),
      StructureFreeSite.code_ofService c hv _ hm (own_root hv hkK hm hsite)⟩
  · rename_i x hx Γ site _ hsh
    obtain ⟨hm, e, n, i, o, a, rfl, rfl, hsite⟩ := ownShape_query hsh
    simp only [OwnKey.fields, Ty.sorteds_cons, Ty.sorteds_nil, Bool.and_true, Bool.and_eq_true] at hf
    exact ⟨ownQueryOk_ofService hv hx, got_of_avail (avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp [OwnKey.stepTys]))) (lf.sorted_pull _ hf.2),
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

/-- The pending table is in the layout under the service's layout table, where its entry type is declared. -/
theorem table_ofService (lf : LayoutFacts v) : Got T.layoutSize (Layout.ofService lf bnd) lf.table (pendingTable T) := by
  have chk := c.checked v hv
  obtain ⟨-, -, hep, -, -⟩ := stateTysOk_iff.1 chk.stateTysOk
  exact ⟨stepTys_has c.program.defs chk lf _ (by simp [stepTys]),
    sorted_of_embeddable _ (embeddable_pending (lf.entry_embeddable fun t ht => (hep t ht).1)), pendingTable_within⟩

theorem entry_ofService (lf : LayoutFacts v) : Got T.layoutSize (Layout.ofService lf bnd) lf.table (pendingEntry T) :=
  (got_table (table_ofService hv lf)).2.1

theorem responseOk_ofService (lf : LayoutFacts v) {sh : PendingShape T v.event} (hsh : sh ∈ lf.shapes) :
    ResponseOk T.layoutSize (Layout.ofService lf bnd) c.P v.declared c.program.defs.handles sh := by
  obtain ⟨a, ha, hat⟩ := exists_pendingAlts (k := 0) hsh
  have hf : ∀ t ∈ sh.fields, Got T.layoutSize (Layout.ofService lf bnd) T t := fun t ht =>
    lf.got_pull (got_adt (entry_ofService (bnd := bnd) hv lf) a (by rw [lf.altsAt]; exact ha) t (by rw [hat]; exact ht))
  simp only [PendingShape.fields, ExternalShape.fields] at hf
  have hs := lf.mem_shapes hsh
  have hin := shapes_inSites (c.checked v hv).reach hs
  obtain ⟨r, hr, hr1⟩ := shapes_root hs
  exact ⟨hf _ (by simp), hf _ (by simp), avail_of_got (hf _ (by simp)),
    avail_use v (useTys_within_spec (lf := lf) hv) (by simp only [useTys, List.mem_append, List.mem_map]; exact .inl (.inr ⟨_, hsh, rfl⟩)),
    StructureFreeSite.code_ofService c hv _ hin.1 ⟨r, hr, hr1.1⟩,
    fun s hs => StructureFreeSite.code_ofService c hv _ (hin.2 s hs) ⟨r, hr, hr1.2 s hs⟩⟩

theorem timerCode_ofService {m : MachineV T v.data v.event} (hm : m ∈ v.machines) :
    Sound T.layoutSize (fun p => CodeOk T.layoutSize (Layout.ofService lf bnd) c.P v.declared c.program.defs.handles _ p.1)
      (m.timerCode (Layout.ofService lf bnd)) := by
  have hr := (c.checked v hv).reach.machines m hm
  unfold MachineV.timerCode
  split
  · rename_i t ht
    exact Fun.code_ofService c hv _ (hr.timer t ht) ((root_machine hm).2.2.1 t ht)
  · exact sound_bind (foundOf_sound (lf.sortedLayout_pull (sorted_ofService lf)) (avail_of_got (machineGot_ofService hv hm).timer) has_find)
      fun _ _ _ _ hr' => hr'

theorem serviceGot_ofService (lf : LayoutFacts v) :
    ServiceGot T.layoutSize (Layout.ofService lf bnd) c.P v.declared c.program.defs.handles lf := by
  have chk := c.checked v hv
  have hw := c.within v hv
  obtain ⟨⟨her, -⟩, hms, hep, ⟨hee, -⟩, ⟨hec, -⟩⟩ := stateTysOk_iff.1 chk.stateTysOk
  have hev := sorted_of_embeddable _ hee
  refine ⟨Nat.le_succ_of_le c.tys.prelude, sorted_ofService lf, got_of_avail (avail_stepTy v (by simp [stepTys]) hw.decl.data) (sorted_of_embeddable _ her),
    got_of_avail (avail_stepTy v (by simp [stepTys]) hw.decl.event) hev,
    got_of_avail (avail_stepTy v (by simp [stepTys]) hw.decl.caller) (sorted_of_embeddable _ hec),
    got_of_avail (avail_use v (useTys_within_spec (lf := lf) hv) (by simp [useTys])) (by simpa using hev),
    got_of_avail (avail_stepTy v (by simp [stepTys]) (by simp)) (by simp),
    table_ofService hv lf,
    Fun.code_ofService c hv _ chk.reach.apply root_apply, avail_use v (useTys_within_spec (lf := lf) hv) (by simp [useTys]),
    ruleCodes_sound fun r h => Fun.code_ofService c hv _ (chk.reach.invariants r h) (root_invariants r h),
    fun m hm => ?_, fun x hx => ?_, fun x hx => commandOk_ofService hv hx, fun q hq => queryOk_ofService hv hq,
    fun x hx => ownCommandOk_ofService hv hx, fun q hq => ownQueryOk_ofService hv hq,
    fun i => ?_, fun key hk => ownOk_ofService hv hk⟩
  · have hr := chk.reach.machines m hm
    have hkey : m.key.sorted T = true := by
      have ht := sorted_of_embeddable _ (hms m hm).1
      simp only [MachineV.table, Ty.sorted_table, Bool.and_eq_true] at ht; exact ht.1
    have hm' := root_machine hm
    exact ⟨machineGot_ofService hv hm, Fun.code_ofService c hv _ hr.instances hm'.1,
      Fun.code_ofService c hv _ hr.on hm'.2.1, timerCode_ofService hv hm,
      Closure.code_ofService c hv _ hr.entry.site hm'.2.2.2.2 rfl, ruleCodes_sound fun r h => Fun.code_ofService c hv _ (hr.invariants r h) (hm'.2.2.2.1 r h)⟩
  · have hu : ∀ t ∈ [Ty.reactionContext v.data, .list (.dsl .request [v.event])],
        t ∈ useTys lf (Layout.kindsOf lf) := fun t ht => by
      simp only [useTys, List.mem_append, List.mem_flatMap]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨x, hx, ht⟩))))))))
    exact ⟨Closure.code_ofService c hv _ (chk.reach.reactions x hx).site (root_reaction hx)
      (by simp [Ty.siteAndHandleFree, Ty.siteAndHandleFrees, siteAndHandleFree_of_isStructureFree _ v.event_isStructureFree, Ty.reactionContext]),
      avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp)), got_of_avail (avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp))) (by simpa using hev)⟩
  · exact ⟨avail_use v (useTys_within_spec (lf := lf) hv) (by simp only [useTys, List.mem_append, List.mem_map]; exact .inl (.inl (.inr ⟨_, List.get_mem _ i, rfl⟩))),
      Fun.code_ofService c hv _ (chk.reach.subscriptions _ (List.get_mem _ i)) (root_subscribe (List.get_mem _ i))⟩

theorem serviceEnv_ofService {lf : LayoutFacts v} :
    ∃ senv, ServiceEnv.of (Layout.ofService lf bnd) c.P v (c.checked v hv).termTys lf = .ok senv := by
  obtain ⟨s, hs⟩ := stepEnv_ofService (bnd := bnd) c.program.defs (c.checked v hv) lf
  have hL : SortedLayout (Layout.ofService lf bnd) lf.table := sorted_ofService lf
  have tys := (c.checked v hv).termTys
  have hms : ∀ ms : List (MachineV T v.data v.event), (h : ∀ m ∈ ms, m ∈ v.machines) →
      ∃ mes, machineEnvs (Layout.ofService lf bnd) ms (fun m hm => tys.keys m (h m hm)) = .ok mes := by
    intro ms
    induction ms with
    | nil => exact fun _ => ⟨.nil, rfl⟩
    | cons m ms ih =>
      intro h
      obtain ⟨me, hme⟩ := (machineGot_ofService hv (h m (by simp))).env (lf.sortedLayout_pull hL) (tys.keys m (h m (by simp)))
      obtain ⟨mes, hmes⟩ := ih fun m' hm' => h m' (by simp [hm'])
      exact ⟨.cons me mes, by simp [machineEnvs, hme, hmes, bind, Except.bind, pure, Except.pure]⟩
  obtain ⟨mes, hmes⟩ := hms v.machines fun _ h => h
  have hg := serviceGot_ofService (bnd := bnd) hv lf
  obtain ⟨⟨de, ne, dte⟩, he⟩ := collD_of_has_list hg.events.1
  obtain ⟨cs, hcs⟩ := Found.all_of (L := Layout.ofService lf bnd)
    (t := fun x : CommandV T v.data v.event v.caller => Ty.commandContext v.data v.caller x.payload)
    (xs := v.commands) fun x hx => has_find (commandTys_ofService hv hx).1.1
  obtain ⟨rs, hrs⟩ := Found.all_of (L := Layout.ofService lf bnd)
    (t := fun x : CommandV T v.data v.event v.caller => Ty.result (.list v.event) x.rejection)
    (xs := v.commands) fun x hx => has_find (commandTys_ofService hv hx).2.1.1
  obtain ⟨afs, hafs⟩ := Found.all_of (L := Layout.ofService lf bnd)
    (t := fun x : CommandV T v.data v.event v.caller => Ty.after v.data v.caller x.payload)
    (xs := v.commands) fun x hx => has_find (commandTys_ofService hv hx).2.2.1
  obtain ⟨qs, hqs⟩ := Found.all_of (L := Layout.ofService lf bnd)
    (t := fun q : QueryV T v.data v.caller => Ty.queryContext v.data v.caller q.payload) (xs := v.queries)
    fun q hq => has_find (queryContext_ofService hv hq).1
  obtain ⟨ocs, hocs⟩ := Found.all_of (L := Layout.ofService lf bnd)
    (t := fun x : OwnCommandV T v.data v.event => Ty.ownCommandContext v.data x.payload)
    (xs := v.ownCommands) fun x hx => has_find (ownCommandTys_ofService hv hx).1.1
  obtain ⟨oafs, hoafs⟩ := Found.all_of (L := Layout.ofService lf bnd)
    (t := fun x : OwnCommandV T v.data v.event => Ty.ownAfter v.data x.payload)
    (xs := v.ownCommands) fun x hx => has_find (ownCommandTys_ofService hv hx).2.2.1
  obtain ⟨ors, hors⟩ := Found.all_of (L := Layout.ofService lf bnd)
    (t := fun x : OwnCommandV T v.data v.event => Ty.result (.list v.event) x.rejection)
    (xs := v.ownCommands) fun x hx => has_find (ownCommandTys_ofService hv hx).2.1.1
  obtain ⟨oqs, hoqs⟩ := Found.all_of (L := Layout.ofService lf bnd)
    (t := fun q : OwnQueryV T v.data => Ty.ownQueryContext v.data q.payload) (xs := v.ownQueries)
    fun q hq => has_find (ownQueryContext_ofService hv hq).1
  obtain ⟨os, hos⟩ := Found.all_of (L := Layout.ofService lf bnd) (t := id)
    (xs := ((Layout.ofService lf bnd).ownsOf v.event).flatMap OwnKey.stepTys) fun t ht => by
      obtain ⟨key, hk, ht⟩ := List.mem_flatMap.1 ht
      exact ownTys_ofService hv hk t ht
  obtain ⟨as, has⟩ := Found.all_of (L := Layout.ofService lf bnd) (t := fun sh => .tuple sh.responseΓ) (xs := lf.shapes)
    fun _ hsh => has_find_tuple (responseOk_ofService hv lf hsh).responseΓ.1
  obtain ⟨ns, hns⟩ := Found.all_of (L := Layout.ofService lf bnd) (t := fun sh => .tuple sh.ensuresΓ) (xs := lf.shapes)
    fun _ hsh => has_find_tuple (responseOk_ofService hv lf hsh).ensuresΓ.1
  obtain ⟨dts, hdts⟩ := datatypes_ofService lf (bnd := bnd)
  obtain ⟨ow, how⟩ := needAll_of (g := fun key : ExternalKey => .layout (.externalKind key.name.name))
    (f := fun key : ExternalKey => key.owner v.declared) (ownersOk_ofService v (bnd := bnd))
  obtain ⟨sh, hsh⟩ := PerItem.ofFnM_ok (f := OwnEntry.of (Layout.ofService lf bnd) c.P v tys)
    (xs := (Layout.ofService lf bnd).ownsOf v.event) fun key hk => by
      have hkK : key ∈ (Layout.kindsOf lf).owns := by
        rw [← (allSorted_ofService lf).2.2]; exact (List.mem_filter.1 hk).1
      have hne := ownShape_some hv hkK (List.mem_filter.1 hk).2
      unfold OwnEntry.of
      split
      · exact ⟨_, rfl⟩
      · contradiction
  exact ⟨⟨s, tys, mes, ⟨de, ne, dte, he⟩, cs, afs, rs, qs, ocs, oafs, ors, oqs, os, as, ns, dts, hdts, ow,
    sh, .ofMem fun x hx => ResponseDefs.of _ x (tys.shapes x (lf.mem_shapes hx)), HandlerCodes.of _ v tys⟩, by
    rw [ServiceEnv.of, hs, hmes, FoundColl.of_eq he, hcs, hafs, hrs, hqs, hocs, hoafs, hors, hoqs, hos,
      has, hns]
    simp only [bind, Except.bind, pure, Except.pure]
    split
    · rename_i hd'; cases hdts.symm.trans hd'; simp only [Owners.of, how, hsh]
    · rename_i hd'; simp [hdts] at hd'⟩

theorem externalKey_within {k : ExternalKey} (hk : k ∈ (Layout.kindsOf lf).externals) :
    ∀ t ∈ k.fields, t.within T.size = true := by
  have hS : ∀ s ∈ reachSites v, s ∈ c.P := fun s hs => by
    unfold reachSites at hs
    obtain ⟨r, hr, hs⟩ := List.mem_flatMap.1 hs
    exact rootFuns_sub hv r hr s hs
  simp only [Layout.kindsOf] at hk
  rw [mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter] at hk
  obtain ⟨e, -, hk⟩ := List.mem_flatMap.1 hk.1
  obtain ⟨sh, hsh, rfl⟩ := List.mem_map.1 hk
  exact externalShapesAt_within c hv hS hsh

theorem ownKey_payload {key : OwnKey} (hk : key ∈ (Layout.kindsOf lf).owns) : key.payload.within T.size = true := by
  simp only [Layout.kindsOf] at hk
  rw [mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter] at hk
  obtain ⟨r, hr, hk⟩ := List.mem_flatMap.1 hk.1
  obtain ⟨w, hw', hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨h, hh, hk⟩ := List.mem_flatMap.1 hk
  have hl := sentPayload_within c hv hr hw' hh
  unfold ownKeys at hk
  split at hk
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hk
    exact hl.1 _ _ _ _ _ rfl
  · obtain ⟨_, -, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hk
    exact hl.2 _ _ _ _ rfl
  · cases hk

theorem scopeFuns_within (hb : ∀ x ∈ bnd.except, x.of.Reach c.P) :
    ∀ r ∈ scopeFuns v bnd, ∀ u ∈ r.2.Γ ++ r.2.uses tysC, u.within T.size = true := by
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
    ∀ p ∈ (Layout.ofService lf bnd).types, p.1.within T.layoutSize = true := by
  refine (Layout.allWithin_addTys (tb := T.layoutSize) (stepSlots v bnd (heldColls lf) (reachLits v) (reachCaps v))
    { Layout.kindsOf lf with written := bnd.written } ⟨by simp [Layout.kindsOf], rfl, rfl⟩ ?_ _ ?_).1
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

theorem encodeStep_ofService {lf : LayoutFacts v} (senv : ServiceEnv (Layout.ofService lf bnd) c.P v lf)
    (S : SymState (Layout.ofService lf bnd) v) (inp : SymInput (Layout.ofService lf bnd) v lf senv.nT) :
    Sound T.layoutSize (fun _ => True) (encodeStep (Layout.ofService lf bnd) c.P v senv S inp) :=
  encodeStep_sound (serviceGot_ofService hv lf) (fun _ hsh => responseOk_ofService hv lf hsh) senv S inp

end

end Tazuna.Smt
