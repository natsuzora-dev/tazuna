import Tazuna.Semantics.NamedTys
import Tazuna.Smt.Step
import Tazuna.Smt.LayoutDatatypes

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

variable {tb : Nat} {nm : Nameable}

section
variable {L : Layout} {P : List (AnySite T)} {W : NodeRef → Prop} {ds : List (String × (ExternalDeclaredV T))}
    {H : List HandleSite}

/-- A handler's definition fails only where its closure's body has a reportable gap. -/
theorem _root_.Tazuna.Ir.Closure.define_sound {ps : List Ty} {r : Ty} {f : Closure T (.fn ps r)}
    {hps : ps.all Ty.termCoded = true} {hr : r.termCoded = true} {t : TermTable}
    (hf : SoundG nm (fun o => CodeOk nm L P ds H (.fn ps r) o.1.val) (f.body (L := L) (t := t)))
    (hp : ∀ u ∈ ps, Avail nm.types L T u)
    (hra : Avail nm.types L T r) : GapsOk nm (f.define L hps hr (t := t)) :=
  gapsOk_sure (p := fun _ => True) (soundG_bind hf fun _ s hs => soundG_after fun h1 xs =>
    soundG_bind (hs _ (s.1.up h1).valid xs.1 (codesOk_terms (termsCoded_of_all hps) hp _) hra) fun _ _ _ =>
      soundG_after fun _ _ => soundG_pure trivial)

theorem ruleCodes_sound {a : Ty} {ha : a.termCoded = true} (hta : Avail nm.types L T a) : {rs : List (RuleV T a)} →
    (∀ r ∈ rs, ∀ {t : TermTable}, SoundG nm (fun o => CodeOk nm L P ds H _ o.1.val) (r.holds.body (L := L) (t := t))) →
    {t : TermTable} →
    GapsOk nm (RuleV.codes L ha rs (t := t))
  | [], _, _ => soundG_ofG trivial
  | r :: rs, h, _ => soundG_bind (Closure.define_sound (h r List.mem_cons_self) (by simpa using hta) avail_bool) fun _ _ _ =>
      soundG_bind (ruleCodes_sound hta fun y hy => h y (List.mem_cons_of_mem _ hy)) fun _ _ _ => soundG_ofG trivial

theorem ordFieldsBy_some (d : Nat) : (ts : List Ty) →
    (o : (t : Ty) → t ∈ ts → Option (OrdT (L.sort t))) →
    (∀ t (ht : t ∈ ts), (o t ht).isSome = true) → (j : Nat) → (ordFieldsBy L d ts o j).isSome = true
  | [], _, _, _ => rfl
  | t :: ts, o, h, j => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h t List.mem_cons_self)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
      (ordFieldsBy_some d ts (fun u hu => o u (List.mem_cons_of_mem _ hu)) (fun u hu => h u _) (j + 1))
    simp [ordFieldsBy, ha, hb]

theorem ordAltsBy_some (d : Nat) (vs : List (Alt Ty))
    (o : (v : Alt Ty) → v ∈ vs → (t : Ty) → t ∈ v.tys → Option (OrdT (L.sort t)))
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

theorem avail_result (hn : PreludeIn tb) {a e : Ty} (ha : Avail tb L T a) (he : Avail tb L T e) (R : Found L (Ty.result a e)) :
    Avail tb L T (Ty.result a e) :=
  avail_adt ((Ty.within_result hn).2 ⟨ha.within, he.within⟩) (by avail_fields) R

theorem avail_nil (hn : PreludeIn tb) (N : Found L Ty.nil) : Avail tb L T Ty.nil :=
  avail_adt (Ty.within_nil hn) (by avail_fields) N

end

section
variable {L : Layout} {P : List (AnySite T)} {W : NodeRef → Prop} {ds : List (String × (ExternalDeclaredV T))}
    {H : List HandleSite} {d e : Ty}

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

structure MachineCodes (nm : Nameable) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite)
    (m : MachineV T d e) : Prop where
  instances : ∀ {t : TermTable}, SoundG nm (fun o => CodeOk nm L P ds H _ o.1.val) (m.instances.body (L := L) (t := t))
  on : ∀ {t : TermTable}, SoundG nm (fun o => CodeOk nm L P ds H _ o.1.val) (m.on.body (L := L) (t := t))
  timer : ∀ {t : TermTable}, GapsOk nm (m.timerDefine L (t := t))
  entry : ∀ {t : TermTable}, SoundG nm (fun o => CodeOk nm L P ds H _ o.1.val) (m.entry.body (L := L) (t := t))
  invariants : ∀ {t : TermTable}, GapsOk nm (RuleV.codes L rfl m.invariants (t := t))

theorem has_find {i : Nat} {a : List Ty} (h : L.Has T (.adt i a)) : (L.find? (.adt i a)).isSome = true :=
  (Layout.HasWith_adt.1 h).2

theorem has_find_tuple {ts : List Ty} (h : L.Has T (.tuple ts)) : (L.find? (.tuple ts)).isSome = true :=
  (Layout.HasWith_tuple.1 h).2

theorem foundDefault_sound (hL : SortedLayout L T) {a : Ty} (h : L.Has T a) (hs : a.sorted T = true) {t : TermTable} :
    GapsOk nm (FoundDefault.of L T a (t := t)) := soundG_bind (gapsOk_foundDefault hL h hs) fun _ _ _ => soundG_pure trivial

namespace MachineGot
variable {m : MachineV T d e} (h : MachineGot tb L m)
include h

theorem key : Got tb L T m.key := (got_table h.table).1
theorem entry : Got tb L T m.state := (got_table h.table).2.1
theorem timerOne : Got tb L T (Ty.timer m.state) := got_adt h.timer ⟨"Some", [⟨none, Ty.timer m.state⟩]⟩ (by simp) _ (by simp [Alt.tys])
theorem env (hL : SortedLayout L T) {hd : d.termCoded = true} {he : e.termCoded = true} (hk : m.key.termCoded = true) {t : TermTable}
    (code : In (fun X (mc : MachineCode L hd he m) => mc.Ok X) t) (checks : In (fun X (mc : MachineChecks L m) => mc.Ok X) t) :
    GapsOk nm (MachineEnv.of hd he m hk code checks) := by
  obtain ⟨⟨dd, n, dt⟩, hT⟩ : ∃ x, collD L T m.table [m.key, m.state] = .ok x := collD_of_has_table h.table.1
  obtain ⟨⟨dn, nn⟩, hn⟩ : ∃ x, L.find? (Ty.next m.state) = some x := Option.isSome_iff_exists.1 (has_find h.next.1)
  obtain ⟨⟨db, nb⟩, hbf⟩ := Option.isSome_iff_exists.1 (Layout.HasWith_bag.1 h.bag.1).2.2
  obtain ⟨⟨dtb, mb⟩, hbt⟩ := Option.isSome_iff_exists.1 (Layout.HasWith_bag.1 h.bag.1).2.1
  have hb : collD L T (.bag m.key) [m.key] = .ok (db, nb, dtb) := by simp [collD, Layout.coll?_of hbf hbt, need]
  obtain ⟨⟨dto, nto⟩, hto⟩ : ∃ x, L.find? (Ty.option (Ty.timer m.state)) = some x :=
    Option.isSome_iff_exists.1 (has_find h.timer.1)
  obtain ⟨⟨dtm, ntm⟩, htm⟩ : ∃ x, L.find? (Ty.timer m.state) = some x :=
    Option.isSome_iff_exists.1 (has_find h.timerOne.1)
  obtain ⟨⟨dk, nk⟩, hk⟩ := Option.isSome_iff_exists.1 (has_find_tuple h.keyTuple.1)
  obtain ⟨⟨dL, nL, dtL⟩, hLc⟩ := collD_of_has_list h.request.1
  have hsl : nb ≤ n := h.slots _ _ hbf (collD_ok hT).1
  have hk' {α : Type} {x : Except EncodeGaps α} {a : α} (hx : x = .ok a) : Sound nm (fun _ => True) x := by rw [hx]; trivial
  refine soundG_look (P := fun x => x.n = n) (by rw [FoundColl.of_eq hT]; rfl) fun table _ ht => soundG_look (hk' (Found.of_eq hn)) fun _ _ _ =>
    soundG_look (P := fun x => x.n = nb) (by rw [FoundColl.of_eq hb]; rfl) fun instances _ hi =>
    soundG_bind (foundDefault_sound hL h.entry.1 h.entry.2) fun _ _ _ => soundG_bind (foundDefault_sound hL h.key.1 h.key.2) fun _ _ _ =>
    soundG_look (hk' (Found.of_eq hto)) fun _ _ _ => soundG_look (hk' (Found.of_eq htm)) fun _ _ _ =>
    soundG_look (hk' (Found.of_eq hk)) fun _ _ _ => soundG_look (hk' (FoundColl.of_eq hLc)) fun _ _ _ => ?_
  rw [dite_eq_left (by rw [hi, ht]; exact hsl)]
  exact soundG_pure trivial

end MachineGot

theorem ordKey_sound {m : MachineV T d e} (h : MachineGot nm.types L m) :
    Sound nm (fun _ => True) (need (lacks T m.key) (ordOf? L T m.key)) := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (ordOf_some m.key h.orderable h.key.1)
  rw [hz]; trivial

namespace MachineCodes
variable {m : MachineV T d e} (h : MachineGot nm.types L m) (hc : MachineCodes nm L P ds H m)
include h hc

theorem instances_def {hps hr} {t : TermTable} : GapsOk nm (m.instances.define L hps hr (t := t)) :=
  Closure.define_sound hc.instances (by simpa using h.data) (avail_of_got h.bag)

theorem on_def {hps hr} {t : TermTable} : GapsOk nm (m.on.define L hps hr (t := t)) :=
  Closure.define_sound hc.on (by simpa using ⟨h.context, h.event⟩) (avail_of_got h.next)

theorem entry_def {hps hr} {t : TermTable} : GapsOk nm (m.entry.define L hps hr (t := t)) :=
  Closure.define_sound hc.entry (by simpa using h.context) (avail_of_got h.request)

end MachineCodes

end

section
variable {L : Layout} {P : List (AnySite T)} {W : NodeRef → Prop} {ds : List (String × (ExternalDeclaredV T))}
    {H : List HandleSite} {d e : Ty}

structure ReactionOk (nm : Nameable) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite)
    (x : ReactionV T d e) : Prop where
  code : ∀ {t : TermTable}, SoundG nm (fun o => CodeOk nm L P ds H _ o.1.val) (x.react.body (L := L) (t := t))
  context : Avail nm.types L T (Ty.reactionContext d)
  requests : Got nm.types L T (.list (.dsl .request [e]))

end

section
variable {L : Layout} {P : List (AnySite T)} {W : NodeRef → Prop} {ds : List (String × (ExternalDeclaredV T))}
    {H : List HandleSite} {v : ServiceV T}
  {live : Option (List SiteId)}

structure CommandOk (nm : Nameable) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite)
    (v : ServiceV T) {s : Side} (x : CommandEntry T v.data v.event s) : Prop where
  validates : ∀ {ht t}, GapsOk nm (RuleV.codes L ht x.validates (t := t))
  decide : ∀ {hps hr t}, GapsOk nm (x.decide.define L hps hr (t := t))
  ensures : ∀ {ht t}, GapsOk nm (RuleV.codes L ht x.ensures (t := t))
  payload : Avail nm.types L T x.payload
  rejection : Avail nm.types L T x.rejection

structure QueryOk (nm : Nameable) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite)
    (v : ServiceV T) {s : Side} (q : QueryEntry T v.data s) : Prop where
  validates : ∀ {ht t}, GapsOk nm (RuleV.codes L ht q.validates (t := t))
  resolve : ∀ {hps hr t}, GapsOk nm (q.resolve.define L hps hr (t := t))
  payload : Avail nm.types L T q.payload
  result : Avail nm.types L T q.result

def OwnOk (nm : Nameable) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite) (v : ServiceV T)
    (key : OwnKey) : Prop :=
  match ownShape v P key with
  | some (.command x _ Γ site _) => CommandOk nm L P ds H v x ∧ Got nm.types L T (.tuple Γ) ∧ SiteCodeOk nm L P ds H site.any
  | some (.query x _ Γ site _) => QueryOk nm L P ds H v x ∧ Got nm.types L T (.tuple Γ) ∧ SiteCodeOk nm L P ds H site.any
  | none => False

structure ServiceGot (nm : Nameable) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite)
    {v : ServiceV T} (lf : LayoutFacts v) : Prop where
  prelude : PreludeIn nm.types
  sorted : SortedLayout L lf.table
  data : Got nm.types L T v.data
  event : Got nm.types L T v.event
  caller : Got nm.types L T v.caller
  events : Got nm.types L T (.list v.event)
  unit : Got nm.types L T (.tuple [])
  table : Got nm.types L lf.table (pendingTable T)
  apply : ∀ {hps hr t}, GapsOk nm (v.apply.define L hps hr (t := t))
  applyContext : Avail nm.types L T (Ty.applyContext v.data)
  invariants : ∀ {ht t}, GapsOk nm (RuleV.codes L ht v.invariants (t := t))
  machines : ∀ m ∈ v.machines, MachineGot nm.types L m ∧ MachineCodes nm L P ds H m
  reactions : ∀ x ∈ v.reactions, ReactionOk nm L P ds H x
  commands : ∀ x ∈ v.commands, CommandOk nm L P ds H v x
  queries : ∀ q ∈ v.queries, QueryOk nm L P ds H v q
  ownCommands : ∀ x ∈ v.ownCommands, CommandOk nm L P ds H v x
  ownQueries : ∀ q ∈ v.ownQueries, QueryOk nm L P ds H v q
  subscriptions : ∀ i : Fin v.subscriptions.length, Avail nm.types L T (v.subscriptions.get i).event ∧
    ∀ {t : TermTable}, SoundG nm (fun o => CodeOk nm L P ds H _ o.1.val)
    ((v.subscriptions.get i).wrap.body (L := L) (t := t))
  owns : ∀ key ∈ L.ownsOf v.event, OwnOk nm L P ds H v key

theorem commandCode_sound {s : Side} {x : CommandEntry T v.data v.event s} (hx : CommandOk nm L P ds H v x) {hp}
    {t : TermTable} :
    GapsOk nm (CommandCode.of L x hp (t := t)) :=
  soundG_bind hx.validates fun _ _ _ => soundG_bind hx.decide fun _ _ _ => soundG_bind hx.ensures fun _ _ _ => soundG_ofG trivial

theorem queryCode_sound {s : Side} {q : QueryEntry T v.data s} (hq : QueryOk nm L P ds H v q) {hqt} {t : TermTable} :
    GapsOk nm (QueryCode.of L q hqt (t := t)) :=
  soundG_bind hq.validates fun _ _ _ => soundG_bind hq.resolve fun _ _ _ => soundG_ofG trivial

end

section
variable {L : Layout} {P : List (AnySite T)} {W : NodeRef → Prop} {ds : List (String × (ExternalDeclaredV T))}
    {H : List HandleSite} {v : ServiceV T}
  {live : Option (List SiteId)}

/-- A site's definition fails only where its body has a reportable gap. -/
theorem define_sound {Γ ps : List Ty} {r : Ty} {s : StructureFreeSite T Γ (.fn ps r)} {hps : ps.all Ty.termCoded = true}
    {hr : r.termCoded = true} (hs : SiteCodeOk nm L P ds H s.any) (hΓ : Got nm.types L T (.tuple Γ))
    (hp : ∀ u ∈ ps, Avail nm.types L T u) (hra : Avail nm.types L T r) {t : TermTable} :
    GapsOk nm (s.define L hps hr (t := t)) :=
  gapsOk_sure (p := fun _ => True) (soundG_after fun _ σ =>
    soundG_bind (hs σ.1 (codesOk_terms (termsCoded_of_all (all_termCoded_of_env s.hΓ s.hF)) (fun u hu => avail_of_got (got_tuple hΓ u hu)) _))
      fun _ f hf => soundG_after fun h1 xs =>
        soundG_bind (hf _ (f.1.up h1).valid xs.1 (codesOk_terms (termsCoded_of_all hps) hp _) hra) fun _ _ _ => soundG_pure trivial)

structure ResponseOk (nm : Nameable) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite)
    {e : Ty} (sh : PendingShape T e) : Prop where
  responseΓ : Got nm.types L T (.tuple sh.responseΓ)
  ensuresΓ : Got nm.types L T (.tuple sh.ensuresΓ)
  payload : Avail nm.types L T sh.payload
  response : Avail nm.types L T (responseTy sh.result sh.rejection)
  onResponse : SiteCodeOk nm L P ds H sh.onResponse.any
  ensures : ∀ s ∈ sh.ensures.get?, SiteCodeOk nm L P ds H s.2.any

theorem ensuresDefine_sound {e : Ty} {sh : PendingShape T e} (ha : ResponseOk nm L P ds H sh)
    (hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true) {t : TermTable} :
    GapsOk nm (sh.ensuresDefine L hsh (t := t)) := by
  unfold ExternalShape.ensuresDefine
  split
  · exact soundG_pure trivial
  · rename_i Γ es hes
    have hg : Got nm.types L T (.tuple Γ) := by
      have h := ha.ensuresΓ
      rwa [ExternalShape.ensuresΓ, Ensures.capturedΓ_of_get? hes] at h
    exact soundG_bind (define_sound (hps := by simp [hsh.1, responseTy_termCoded hsh.2]) (hr := rfl)
      (ha.ensures ⟨Γ, es⟩ (by simp [hes])) hg (by simpa using ⟨ha.payload, ha.response⟩) avail_bool) fun _ _ _ => soundG_pure trivial

theorem serviceCode_sound {v : ServiceV T} {lf : LayoutFacts v} (h : ServiceGot nm L P ds H lf) {hd he}
    {t : TermTable} :
    GapsOk nm (ServiceCode.of L v hd he (t := t)) :=
  soundG_bind h.apply fun _ _ _ => soundG_bind h.invariants fun _ _ _ => soundG_pure trivial

theorem callers_sound {c : Ty} {hc : c.isStructureFree T = true} (h : c.within nm.types = true)
    {callers : List (c.den0 T)} {t : TermTable} :
    GapsOk nm (callersOf (L := L) hc callers (t := t)) := soundG_orGap_of fun _ => ⟨h, nofun⟩

theorem commandEnv_sound {x : CommandV T v.data v.event v.caller} (hx : CommandOk nm L P ds H v x)
    (hc : v.caller.within nm.types = true) {hp} {t : TermTable} : GapsOk nm (CommandEnv.of L v x hp (t := t)) :=
  soundG_bind (commandCode_sound hx) fun _ _ _ => soundG_bind (callers_sound hc) fun _ _ _ => soundG_pure trivial

theorem queryEnv_sound {q : QueryV T v.data v.caller} (hq : QueryOk nm L P ds H v q)
    (hc : v.caller.within nm.types = true) {hqt} {t : TermTable} :
    GapsOk nm (QueryEnv.of L q hqt (t := t)) :=
  soundG_bind (queryCode_sound hq) fun _ _ _ => soundG_bind (callers_sound hc) fun _ _ _ => soundG_pure trivial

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

theorem _root_.Tazuna.Ir.Checked.termTys {P : List (AnySite T)} {W : NodeRef → Prop} {v : ServiceV T}
    (hk : Checked P W v) : TermTys v := by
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
    CommandOk c.nameable (Layout.ofService lf bnd) c.P v.declared c.program.defs.handles v x := by
  have chk := c.checked v hv
  have hr := chk.reach.commands x hx
  have hx' := root_command hx
  have ha : ∀ t ∈ [Ty.commandContext v.data v.caller x.payload, Ty.result (.list v.event) x.rejection, x.payload,
      Ty.after v.data v.caller x.payload], Avail T.layoutSize (Layout.ofService lf bnd) T t :=
    fun t ht => avail_use v (useTys_within_spec (lf := lf) hv) (by
      simp only [useTys, List.mem_append, List.mem_flatMap]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨x, hx, ht⟩)))))))
  exact ⟨ruleCodes_sound (ha _ (by simp)) fun r h => Fun.body_ofService c hv _ (hr.validates r h).holds (hx'.1 r h),
    Closure.define_sound (Fun.body_ofService c hv _ hr.decide hx'.2.1)
      (by simpa [Side.commandContext] using ha _ (by simp)) (ha _ (by simp)),
    ruleCodes_sound (ha _ (by simp [Side.after])) fun r h => Fun.body_ofService c hv _ (hr.ensures r h).holds (hx'.2.2 r h),
    ha _ (by simp),
    ⟨Ty.within_mono (Nat.le_succ _) _ ((c.within v hv).command hx).2, fun _ => (got_adt (commandTys_ofService hv hx).2.1 ⟨"Error", [⟨none, x.rejection⟩]⟩ (by simp) x.rejection (by simp [Alt.tys])).1⟩⟩

theorem ownCommandOk_ofService {x : OwnCommandV T v.data v.event} (hx : x ∈ v.ownCommands) :
    CommandOk c.nameable (Layout.ofService lf bnd) c.P v.declared c.program.defs.handles v x := by
  have chk := c.checked v hv
  have hr := chk.reach.ownCommands x hx
  have hx' := root_ownCommand hx
  have ha : ∀ t ∈ [Ty.ownCommandContext v.data x.payload, Ty.result (.list v.event) x.rejection, x.payload,
      Ty.ownAfter v.data x.payload], Avail T.layoutSize (Layout.ofService lf bnd) T t :=
    fun t ht => avail_use v (useTys_within_spec (lf := lf) hv) (by
      simp only [useTys, List.mem_append, List.mem_flatMap]
      exact .inl (.inl (.inl (.inl (.inr ⟨x, hx, ht⟩)))))
  exact ⟨ruleCodes_sound (ha _ (by simp)) fun r h => Fun.body_ofService c hv _ (hr.validates r h).holds (hx'.1 r h),
    Closure.define_sound (Fun.body_ofService c hv _ hr.decide hx'.2.1)
      (by simpa [Side.commandContext] using ha _ (by simp)) (ha _ (by simp)),
    ruleCodes_sound (ha _ (by simp [Side.after])) fun r h => Fun.body_ofService c hv _ (hr.ensures r h).holds (hx'.2.2 r h),
    ha _ (by simp),
    ⟨Ty.within_mono (Nat.le_succ _) _ ((c.within v hv).ownCommand hx).2, fun _ => (got_adt (ownCommandTys_ofService hv hx).2.1 ⟨"Error", [⟨none, x.rejection⟩]⟩ (by simp) x.rejection (by simp [Alt.tys])).1⟩⟩

theorem queryOk_ofService {q : QueryV T v.data v.caller} (hq : q ∈ v.queries) :
    QueryOk c.nameable (Layout.ofService lf bnd) c.P v.declared c.program.defs.handles v q := by
  have chk := c.checked v hv
  have hu : ∀ t ∈ [Ty.queryContext v.data v.caller q.payload, q.result, q.payload],
      t ∈ useTys lf (Layout.kindsOf lf) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inl (.inr ⟨q, hq, ht⟩)))))
  have hr := chk.reach.queries q hq
  have hq' := root_query hq
  exact ⟨ruleCodes_sound (avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp))) fun r h =>
    Fun.body_ofService c hv _ (hr.validates r h).holds (hq'.1 r h),
    Closure.define_sound (Fun.body_ofService c hv _ hr.resolve hq'.2)
      (by simpa [Side.queryContext] using avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp)))
      (avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp))),
    avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp)), avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp))⟩

theorem ownQueryOk_ofService {q : OwnQueryV T v.data} (hq : q ∈ v.ownQueries) :
    QueryOk c.nameable (Layout.ofService lf bnd) c.P v.declared c.program.defs.handles v q := by
  have chk := c.checked v hv
  have hu : ∀ t ∈ [Ty.ownQueryContext v.data q.payload, q.result, q.payload],
      t ∈ useTys lf (Layout.kindsOf lf) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inr ⟨q, hq, ht⟩)))
  have hr := chk.reach.ownQueries q hq
  have hq' := root_ownQuery hq
  exact ⟨ruleCodes_sound (avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp))) fun r h =>
    Fun.body_ofService c hv _ (hr.validates r h).holds (hq'.1 r h),
    Closure.define_sound (Fun.body_ofService c hv _ hr.resolve hq'.2)
      (by simpa [Side.queryContext] using avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp)))
      (avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp))),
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
    OwnOk c.nameable (Layout.ofService lf bnd) c.P v.declared c.program.defs.handles v key := by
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
    ResponseOk c.nameable (Layout.ofService lf bnd) c.P v.declared c.program.defs.handles sh := by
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

theorem timerDefine_ofService {m : MachineV T v.data v.event} (hm : m ∈ v.machines) :
    ∀ {t : TermTable}, GapsOk c.nameable (m.timerDefine (Layout.ofService lf bnd) (t := t)) := by
  have hr := (c.checked v hv).reach.machines m hm
  have hg := machineGot_ofService (lf := lf) (bnd := bnd) hv hm
  intro _
  unfold MachineV.timerDefine
  split
  · rename_i t ht
    exact soundG_bind (Closure.define_sound (Fun.body_ofService c hv _ (hr.timer t ht).due ((root_machine hm).2.2.1 t ht))
      (by simpa using hg.tctx) (avail_of_got hg.timer)) fun _ _ _ => soundG_pure (p := fun _ => True) trivial
  · exact soundG_look (foundOf_sound (lf.sortedLayout_pull (sorted_ofService lf)) (avail_of_got hg.timer) has_find) fun _ _ _ =>
      soundG_pure (p := fun _ => True) trivial

theorem serviceGot_ofService (lf : LayoutFacts v) :
    ServiceGot c.nameable (Layout.ofService lf bnd) c.P v.declared c.program.defs.handles lf := by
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
    Closure.define_sound (Fun.body_ofService c hv _ chk.reach.apply root_apply)
      (by simpa using ⟨avail_use v (useTys_within_spec (lf := lf) hv) (by simp [useTys]), avail_stepTy v (by simp [stepTys]) hw.decl.event⟩)
      (avail_stepTy v (by simp [stepTys]) hw.decl.data),
    avail_use v (useTys_within_spec (lf := lf) hv) (by simp [useTys]),
    ruleCodes_sound (avail_stepTy v (by simp [stepTys]) hw.decl.data) fun r h =>
      Fun.body_ofService c hv _ (chk.reach.invariants r h).holds (root_invariants r h),
    fun m hm => ?_, fun x hx => ?_, fun x hx => commandOk_ofService hv hx, fun q hq => queryOk_ofService hv hq,
    fun x hx => ownCommandOk_ofService hv hx, fun q hq => ownQueryOk_ofService hv hq,
    fun i => ?_, fun key hk => ownOk_ofService hv hk⟩
  · have hr := chk.reach.machines m hm
    have hkey : m.key.sorted T = true := by
      have ht := sorted_of_embeddable _ (hms m hm).1
      simp only [MachineV.table, Ty.sorted_table, Bool.and_eq_true] at ht; exact ht.1
    have hm' := root_machine hm
    have hg := machineGot_ofService (lf := lf) (bnd := bnd) hv hm
    exact ⟨hg, Fun.body_ofService c hv _ hr.instances hm'.1,
      Fun.body_ofService c hv _ hr.on hm'.2.1, timerDefine_ofService hv hm,
      Closure.body_ofService c hv _ hr.entry.site hm'.2.2.2.2 rfl,
      ruleCodes_sound hg.context fun r h => Fun.body_ofService c hv _ (hr.invariants r h).holds (hm'.2.2.2.1 r h)⟩
  · have hu : ∀ t ∈ [Ty.reactionContext v.data, .list (.dsl .request [v.event])],
        t ∈ useTys lf (Layout.kindsOf lf) := fun t ht => by
      simp only [useTys, List.mem_append, List.mem_flatMap]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨x, hx, ht⟩))))))))
    exact ⟨Closure.body_ofService c hv _ (chk.reach.reactions x hx).react.site (root_reaction hx)
      (by simp [Ty.siteAndHandleFree, Ty.siteAndHandleFrees, siteAndHandleFree_of_isStructureFree _ v.event_isStructureFree, Ty.reactionContext]),
      avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp)), got_of_avail (avail_use v (useTys_within_spec (lf := lf) hv) (hu _ (by simp))) (by simpa using hev)⟩
  · exact ⟨avail_use v (useTys_within_spec (lf := lf) hv) (by simp only [useTys, List.mem_append, List.mem_map]; exact .inl (.inl (.inr ⟨_, List.get_mem _ i, rfl⟩))),
      Fun.body_ofService c hv _ (chk.reach.subscriptions _ (List.get_mem _ i)).wrap (root_subscribe (List.get_mem _ i))⟩

/-- Every error of the service's environment at its own layout is a gap that check reports, given that the errors of
its input types and initial state are (`inputs_ofService`): the layout's parts all have their values there. -/
theorem serviceEnv_ofService {lf : LayoutFacts v}
    (hin : ∀ t, AllReported c.nameable ((Report.check (t := t) (InputsCoded.check (Layout.ofService lf bnd) lf)).both fun _ =>
      .one (BuildE.orGap (initGap (Layout.ofService lf bnd) v) (initState (Layout.ofService lf bnd) lf)))) :
    ∀ r ∈ errorsOf (ServiceEnv.of (Layout.ofService lf bnd) c.P v (c.checked v hv).termTys lf),
      r.Reportable c.nameable := by
  have hL : SortedLayout (Layout.ofService lf bnd) lf.table := sorted_ofService lf
  have chk := c.checked v hv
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
  obtain ⟨ow, how⟩ : ∃ ow, Owners.of (Layout.ofService lf bnd) v.event v.declared = .ok ow :=
    needAll_of (ownersOk_ofService v (bnd := bnd))
  have hL' := lf.sortedLayout_pull hL
  have hms : ∀ (ms : List (MachineV T v.data v.event)) (_ : ∀ m ∈ ms, m ∈ v.machines) hk (t : TermTable),
      AllReported c.nameable (machineEnvs (Layout.ofService lf bnd) chk.termTys.data chk.termTys.event ms hk (t := t)) := by
    intro ms
    induction ms with
    | nil => intro _ _ _; exact allReported_pure fun _ h => nomatch h
    | cons m ms ih =>
      intro hin hk _
      obtain ⟨hgot, hcodes⟩ := hg.machines m (hin m (by simp))
      refine fun _ hr => reportable_of (mem_errorsOf_map hr) (allReported_both (allReported_andThen (allReported_both ?_ fun _ => ?_) fun _ r =>
        allReported_one (hgot.env hL' (hk m (by simp)) _ _)) (ih (fun m' hm' => hin m' (by simp [hm'])) _))
      · exact fun _ hr => reportable_of (mem_errorsOf_map hr) (allReported_both (allReported_both (allReported_both (allReported_both
          (allReported_one (MachineCodes.instances_def hgot hcodes))
          fun _ => allReported_one (MachineCodes.on_def hgot hcodes))
          fun _ => allReported_one (MachineCodes.entry_def hgot hcodes))
          fun _ => allReported_one hcodes.timer) fun _ => allReported_one hcodes.invariants)
      · exact fun _ hr => reportable_of (mem_errorsOf_map hr) (allReported_both (allReported_both (allReported_both (allReported_both (allReported_both
          (allReported_one (gapsOk_sure (p := fun _ => True) (soundG_bind (eqFn_sound hL' m.key (avail_of_got hgot.key)) fun _ _ _ => soundG_pure trivial)))
          fun _ => allReported_check (errorsOf_defined (ordKey_sound hgot)))
          fun _ => allReported_one (gapsOk_sure (p := fun _ => True)
            (soundG_bind (listOf_sound hL' _ (avail_of_got hgot.request)) fun _ _ _ => soundG_pure trivial)))
          fun _ => allReported_one (soundG_bind (soundG_orGap_of fun _ =>
            ⟨by simpa [Unencodable.within] using hgot.entry.within, nofun⟩) fun _ _ _ => soundG_pure (p := fun _ => True) trivial))
          fun _ => allReported_check (errorsOf_defined (foundOf_sound hL' hgot.context fun h => has_find h)))
          fun _ => allReported_check (errorsOf_defined (foundOf_sound hL' hgot.tctx fun h => has_find h)))
  have hHC : ∀ t, AllReported c.nameable (HandlerCodes.of (Layout.ofService lf bnd) v chk.termTys (t := t)) := fun _ => by
    refine fun _ hr => reportable_of (mem_errorsOf_map hr) (allReported_both (allReported_both (allReported_both (allReported_both
      (allReported_both (allReported_both (allReported_both
      (allReported_one (serviceCode_sound hg))
      fun _ => allReported_ofMemAll fun x hx _ => allReported_one (commandEnv_sound (hg.commands x hx) hg.caller.within))
      fun _ => allReported_ofMemAll fun q hq _ => allReported_one (queryEnv_sound (hg.queries q hq) hg.caller.within))
      fun _ => allReported_ofMemAll fun x hx _ => allReported_one (commandCode_sound (hg.ownCommands x hx)))
      fun _ => allReported_ofMemAll fun q hq _ => allReported_one (queryCode_sound (hg.ownQueries q hq)))
      fun _ => allReported_ofMemAll fun x hx _ => allReported_one (p := fun _ => True) ?_)
      fun _ => allReported_ofMemAll fun x hx _ => allReported_one (p := fun _ => True) ?_)
      fun _ => allReported_ofMemAll fun x hd _ => ?_)
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
      have hw := hg.subscriptions i
      exact Closure.define_sound hw.2 (by simpa using hw.1) (avail_of_got hg.event)
    · have hx := hg.reactions x hx
      exact Closure.define_sound hx.code (by simpa using ⟨hx.context, avail_of_got hg.event⟩) (avail_of_got hx.requests)
    · have hreach := chk.reach.deadlines x hd
      have hroot := root_deadline hd
      have hev := avail_of_got hg.event
      have hopt : Avail T.layoutSize (Layout.ofService lf bnd) T (Ty.option (.point .ms)) :=
        avail_use v (useTys_within_spec hv) (by simp [useTys])
      exact fun _ hr => reportable_of (mem_errorsOf_map hr) (allReported_both (allReported_both
        (allReported_one (Closure.define_sound (Fun.body_ofService c hv _ hreach.after hroot.1) (by simpa using hev)
          avail_bool))
        fun _ => (allReported_one (Closure.define_sound (Fun.body_ofService c hv _ hreach.then_ hroot.2.1) (by simpa using hev)
          avail_bool)))
        fun _ => (allReported_one (Closure.define_sound (Fun.body_ofService c hv _ hreach.at_ hroot.2.2)
          (by simpa using ⟨avail_of_got hg.data, hev⟩) hopt)))
  have hOE : ∀ key (hk : key ∈ (Layout.ofService lf bnd).ownsOf v.event),
      ∀ t, AllReported c.nameable (OwnEntry.of (Layout.ofService lf bnd) c.P v chk.termTys key (t := t)) := by
    intro key hk _
    have ho := hg.owns key hk
    unfold OwnOk at ho
    unfold OwnEntry.of
    split
    · rename_i sh hsh
      rw [hsh] at ho
      refine fun _ hr => reportable_of (mem_errorsOf_map hr) (allReported_both (P := fun X c => sh.CodeOk X c) ?_ fun _ => ?_)
      · cases sh with
        | command => exact allReported_one (commandCode_sound ho.1)
        | query x hm => exact allReported_one (queryCode_sound ho.1 (hqt := chk.termTys.ownQueries x hm))
      · cases sh with
        | command x hm Γ site htys =>
          obtain ⟨hx, hgΓ, hsite⟩ := ho
          have hF : ∀ t ∈ key.stepTys, Found (Layout.ofService lf bnd) t := fun t ht => os t (List.mem_flatMap.2 ⟨key, hk, ht⟩)
          have hra := avail_result hg.prelude (avail_nil hg.prelude (hF _ (by simp [htys]))) hx.rejection (hF _ (by simp [htys]))
          exact allReported_one (define_sound hsite hgΓ (by simpa using hra) (avail_of_got hg.events))
        | query =>
          obtain ⟨hq, hgΓ, hsite⟩ := ho
          exact allReported_one (define_sound hsite hgΓ (by simpa using hq.result) (avail_of_got hg.events))
    · rename_i hsh
      have hkK : key ∈ (Layout.kindsOf lf).owns := by
        rw [← (allSorted_ofService lf).2.2]; exact (List.mem_filter.1 hk).1
      have hne := ownShape_some hv hkK (List.mem_filter.1 hk).2
      rw [hsh] at hne
      exact absurd rfl hne
  have hRD : ∀ sh (hm : sh ∈ lf.shapes) (t : TermTable), AllReported c.nameable
      (ResponseDefs.of (Layout.ofService lf bnd) sh (chk.termTys.shapes sh (lf.mem_shapes hm)) (t := t)) := by
    intro sh hm _
    have ha := responseOk_ofService (bnd := bnd) hv lf hm
    exact fun _ hr => reportable_of (mem_errorsOf_map hr) (allReported_both (allReported_one (define_sound ha.onResponse ha.responseΓ
      (by simpa using ha.response) (avail_of_got hg.events))) fun _ => allReported_one (ensuresDefine_sound ha _))
  have hAC : ∀ r ∈ errorsOf (both (single (Found.of (Layout.ofService lf bnd) T (Ty.applyContext v.data)))
      (ReactionsEnv.of (Layout.ofService lf bnd) T v.data v.event v.reactions)), r.Reportable c.nameable := by
    intro r hr
    rw [errorsOf_both, List.mem_append] at hr
    rcases hr with hr | hr
    · exact errorsOf_single (foundOf_sound hL' hg.applyContext fun h => has_find h) r hr
    · cases hxs : v.reactions with
      | nil => rw [hxs] at hr; cases hr
      | cons x xs =>
        rw [hxs] at hr
        have hx := hg.reactions x (by simp [hxs])
        simp only [ReactionsEnv.of, errorsOf_map, errorsOf_both, List.mem_append] at hr
        rcases hr with (hr | hr) | hr
        · exact errorsOf_single (foundOf_sound hL' hx.context fun h => has_find h) r hr
        · obtain ⟨_, he⟩ := collD_of_has_list hx.requests.has
          rw [FoundColl.of_eq he] at hr
          cases hr
        · exact errorsOf_single (foundOf_sound hL' (avail_of_got hg.unit) fun h => has_find_tuple h) r hr
  have hCE : ∀ t, AllReported c.nameable (callerEqOf (Layout.ofService lf bnd) T v (t := t)) := fun _ => by
    unfold callerEqOf
    split
    · exact allReported_pure fun _ h => nomatch h
    · exact fun _ hr => reportable_of (mem_errorsOf_map hr) (allReported_one (gapsOk_sure (p := fun _ => True)
        (soundG_bind (eqFn_sound hL' v.caller (avail_of_got hg.caller)) fun _ _ _ => soundG_pure trivial)))
  have hP : AllReported c.nameable (ServiceParts.of (Layout.ofService lf bnd) c.P v chk.termTys lf (t := .empty)) := by
    unfold ServiceParts.of
    refine allReported_andThen (allReported_one (stepEnv_ofService (bnd := bnd) c.program.defs chk lf)) fun _ _ => ?_
    refine allReported_look (p := fun _ => True) (by rw [FoundColl.of_eq he]; trivial) fun _ _ => ?_
    refine allReported_look (p := fun _ => True) (by rw [hcs]; trivial) fun _ _ => ?_
    refine allReported_look (p := fun _ => True) (by rw [hafs]; trivial) fun _ _ => ?_
    refine allReported_look (p := fun _ => True) (by rw [hrs]; trivial) fun _ _ => ?_
    refine allReported_look (p := fun _ => True) (by rw [hqs]; trivial) fun _ _ => ?_
    refine allReported_look (p := fun _ => True) (by rw [hocs]; trivial) fun _ _ => ?_
    refine allReported_look (p := fun _ => True) (by rw [hoafs]; trivial) fun _ _ => ?_
    refine allReported_look (p := fun _ => True) (by rw [hors]; trivial) fun _ _ => ?_
    refine allReported_look (p := fun _ => True) (by rw [hoqs]; trivial) fun _ _ => ?_
    refine allReported_look (p := fun _ => True) (by rw [hos]; trivial) fun _ _ => ?_
    refine allReported_look (p := fun _ => True) (by rw [has]; trivial) fun _ _ => ?_
    refine allReported_look (p := fun _ => True) (by rw [hns]; trivial) fun _ _ => ?_
    refine allReported_look (p := fun _ => True) (by rw [how]; trivial) fun _ _ => ?_
    split
    · exact allReported_andThen (allReported_both (allReported_both (allReported_both (allReported_both (allReported_both
        (hHC _) fun _ => hms v.machines (fun _ h => h) _ _)
        fun _ => allReported_ofMemAll fun key hk _ => hOE key hk _)
        fun _ => allReported_ofMemAll fun sh hm _ => hRD sh hm _) hin)
        fun _ => allReported_both (allReported_check hAC) hCE) fun _ _ => fun _ h => nomatch h
    · rename_i hd'; simp [hdts] at hd'
  intro r hr
  unfold ServiceEnv.of at hr
  dsimp only at hr
  split at hr
  · cases hr
  · rename_i h
    exact hP r (by rw [h]; exact hr)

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

theorem scopeFuns_within (hb : ∀ x ∈ bnd.except, x.Reach c.P c.W) :
    ∀ r ∈ scopeFuns v bnd, ∀ u ∈ r.2.Γ ++ r.2.uses tysC, u.within T.size = true := by
  intro r hr u hu
  rcases List.mem_append.1 hr with hr | hr
  · exact site_within c (rootFuns_site hv r hr) u hu
  · obtain ⟨x, hx, hf⟩ := List.mem_filterMap.1 hr
    have hR := (hb x hx).of
    revert hR hf
    cases x.of with
    | table _ _ f | bag _ f | list _ f =>
      intro hf hR; cases hf; exact site_within c hR u hu
    | instances => intro hf; cases hf

theorem layout_within (hb : ∀ x ∈ bnd.except, x.Reach c.P c.W) :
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

end

end Tazuna.Smt
