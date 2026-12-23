import Tazuna.Semantics.TysWithin
import Tazuna.Smt.Step
import Tazuna.Smt.LayoutDatatypes

namespace Tazuna.Smt

variable {T : Ir.Program} {W : Ir.NodeRef → Prop}

open Tazuna.Ir

section
variable {L : Layout T} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))}
    {H : List HandleSite}

/-- A handler's definition fails only where its closure's body has a reportable gap. -/
theorem _root_.Tazuna.Ir.Closure.define_sound {ps : List Ty} {r : Ty} {f : Closure T (.fn ps r)}
    {hps : ps.all Ty.termCoded = true} {hr : r.termCoded = true} {t : TermTable} {gs : GlobalTable L t}
    (hf : SoundG W (fun o => CodeOk W L P ds H (.fn ps r) o.1.val) (f.body gs))
    (hp : ∀ u ∈ ps, Avail L T u)
    (hra : Avail L T r) : GapsOk W (f.define gs hps hr) :=
  gapsOk_sure (p := fun _ => True) (soundG_bind hf fun _ s hs => soundG_after fun h1 xs =>
    soundG_bind (hs _ (s.1.up h1).valid xs.1 (codesOk_terms (termsCoded_of_all hps) hp _) hra) fun _ _ _ =>
      soundG_after fun _ _ => soundG_pure trivial)

theorem ruleCodes_sound {a : Ty} {ha : a.termCoded = true} (hta : Avail L T a) : {rs : List (RuleV T a)} →
    (∀ r ∈ rs, ∀ {t : TermTable} {gs : GlobalTable L t}, SoundG W (fun o => CodeOk W L P ds H _ o.1.val) (r.holds.body gs)) →
    {t : TermTable} → {gs : GlobalTable L t} →
    GapsOk W (RuleV.codes gs ha rs)
  | [], _, _, _ => soundG_ofG trivial
  | r :: rs, h, _, _ => soundG_bind (Closure.define_sound (h r List.mem_cons_self) (by simpa using hta) avail_bool) fun _ _ _ =>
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
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (LayoutTypes.HasWith_id.1 h)
    simp [ordOf?, hx]
  | .tuple ts, ho, h => by
    obtain ⟨hs, hf⟩ := LayoutTypes.HasWith_tuple.1 h
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf
    simp only [Ty.orderable_tuple, List.all_eq_true] at ho
    rw [ordOf?]
    simp only [hd, Option.bind_some]
    exact ordFieldsBy_some _ ts _ (fun u hu => ordOf_some u (ho u hu) (hs u hu)) 0
  | .adt i a, ho, h => by
    obtain ⟨hs, hf⟩ := LayoutTypes.HasWith_adt.1 h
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

end

section
variable {L : Layout T} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))}
    {H : List HandleSite} {d e : Ty}

structure MachineGot (L : Layout T) (m : MachineV T d e) : Prop where
  table : Got L T m.table
  context : Avail L T (Ty.machineContext d m.key m.state)
  tctx : Avail L T (Ty.timerContext d m.key m.state)
  next : Got L T (Ty.next m.state)
  timer : Got L T (Ty.option (Ty.timer m.state))
  bag : Got L T (.bag m.key)
  orderable : m.key.orderable T = true
  slots : ∀ x y, L.find? (.bag m.key) = some x → L.find? m.table = some y → x.2 ≤ y.2
  data : Avail L T d
  event : Avail L T e
  request : Got L T (.list (.dsl .request [e]))
  keyTuple : Got L T (.tuple [m.key])

structure MachineCodes (W : NodeRef → Prop) (L : Layout T) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite)
    (m : MachineV T d e) : Prop where
  instances : ∀ {t : TermTable} {gs : GlobalTable L t}, SoundG W (fun o => CodeOk W L P ds H _ o.1.val) (m.instances.body gs)
  on : ∀ {t : TermTable} {gs : GlobalTable L t}, SoundG W (fun o => CodeOk W L P ds H _ o.1.val) (m.on.body gs)
  timer : ∀ {t : TermTable} {gs : GlobalTable L t}, GapsOk W (m.timerDefine gs)
  entry : ∀ {t : TermTable} {gs : GlobalTable L t}, SoundG W (fun o => CodeOk W L P ds H _ o.1.val) (m.entry.body gs)
  invariants : ∀ {t : TermTable} {gs : GlobalTable L t}, GapsOk W (RuleV.codes gs rfl m.invariants)

theorem has_find {n : TypeName} {a : List Ty} (h : L.Has T (.adt n a)) : (L.find? (.adt n a)).isSome = true :=
  (LayoutTypes.HasWith_adt.1 h).2

theorem has_find_tuple {ts : List Ty} (h : L.Has T (.tuple ts)) : (L.find? (.tuple ts)).isSome = true :=
  (LayoutTypes.HasWith_tuple.1 h).2

theorem found_stepTy {e t : Ty} {k : OwnKind T e} (ht : t ∈ k.stepTys) (h : L.Has T t) : (L.find? t).isSome = true := by
  cases k <;> simp only [OwnKind.stepTys, List.mem_cons, List.not_mem_nil, or_false] at ht
  · rcases ht with rfl | rfl | rfl
    · exact has_find h
    · exact has_find h
    · exact has_find_tuple h
  · subst ht; exact has_find_tuple h

theorem foundDefault_sound (hL : SortedLayout L T) {a : Ty} (h : L.Has T a) (hs : a.sorted T = true) {t : TermTable} :
    GapsOk W (FoundDefault.of L a (t := t)) := soundG_bind (gapsOk_foundDefault hL h hs) fun _ _ _ => soundG_pure trivial

namespace MachineGot
variable {m : MachineV T d e} (h : MachineGot L m)
include h

theorem key : Got L T m.key := (got_table h.table).1
theorem entry : Got L T m.state := (got_table h.table).2.1
theorem timerOne : Got L T (Ty.timer m.state) := got_adt h.timer ⟨"Some", [⟨none, Ty.timer m.state⟩]⟩ (by simp) _ (by simp [Alt.tys])
theorem env (hL : SortedLayout L T) {hd : d.termCoded = true} {he : e.termCoded = true} (hk : m.key.termCoded = true) {t : TermTable}
    (code : In (fun X (mc : MachineCode L hd he m) => mc.Ok X) t) (checks : In (fun X (mc : MachineChecks L m) => mc.Ok X) t) :
    GapsOk W (MachineEnv.of hd he m hk code checks) := by
  obtain ⟨⟨dd, n, dt⟩, hT⟩ : ∃ x, collD L T m.table [m.key, m.state] = .ok x := collD_of_has_table h.table.1
  obtain ⟨⟨dn, nn⟩, hn⟩ : ∃ x, L.find? (Ty.next m.state) = some x := Option.isSome_iff_exists.1 (has_find h.next.1)
  obtain ⟨⟨db, nb⟩, hbf⟩ := Option.isSome_iff_exists.1 (LayoutTypes.HasWith_bag.1 h.bag.1).2.2
  obtain ⟨⟨dtb, mb⟩, hbt⟩ := Option.isSome_iff_exists.1 (LayoutTypes.HasWith_bag.1 h.bag.1).2.1
  have hb : collD L T (.bag m.key) [m.key] = .ok (db, nb, dtb) := by simp [collD, LayoutTypes.coll?_of hbf hbt, need]
  obtain ⟨⟨dto, nto⟩, hto⟩ : ∃ x, L.find? (Ty.option (Ty.timer m.state)) = some x :=
    Option.isSome_iff_exists.1 (has_find h.timer.1)
  obtain ⟨⟨dtm, ntm⟩, htm⟩ : ∃ x, L.find? (Ty.timer m.state) = some x :=
    Option.isSome_iff_exists.1 (has_find h.timerOne.1)
  obtain ⟨⟨dk, nk⟩, hk⟩ := Option.isSome_iff_exists.1 (has_find_tuple h.keyTuple.1)
  obtain ⟨⟨dL, nL, dtL⟩, hLc⟩ := collD_of_has_list h.request.1
  have hsl : nb ≤ n := h.slots _ _ hbf (collD_ok hT).1
  have hk' {α : Type} {x : Except EncodeGaps α} {a : α} (hx : x = .ok a) : Sound W (fun _ => True) x := by rw [hx]; trivial
  refine soundG_look (P := fun x => x.n = n) (by rw [FoundColl.of_eq hT]; rfl) fun table _ ht => soundG_look (hk' (Found.of_eq hn)) fun _ _ _ =>
    soundG_look (P := fun x => x.n = nb) (by rw [FoundColl.of_eq hb]; rfl) fun instances _ hi =>
    soundG_bind (foundDefault_sound hL h.entry.1 h.entry.2) fun _ _ _ => soundG_bind (foundDefault_sound hL h.key.1 h.key.2) fun _ _ _ =>
    soundG_look (hk' (Found.of_eq hto)) fun _ _ _ => soundG_look (hk' (Found.of_eq htm)) fun _ _ _ =>
    soundG_look (hk' (Found.of_eq hk)) fun _ _ _ => soundG_look (hk' (FoundColl.of_eq hLc)) fun _ _ _ => ?_
  rw [dite_eq_left (by rw [hi, ht]; exact hsl)]
  exact soundG_pure trivial

end MachineGot

theorem ordKey_sound {m : MachineV T d e} (h : MachineGot L m) :
    Sound W (fun _ => True) (need (lacks T m.key) (ordOf? L T m.key)) := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (ordOf_some m.key h.orderable h.key.1)
  rw [hz]; trivial

namespace MachineCodes
variable {m : MachineV T d e} (h : MachineGot L m) (hc : MachineCodes W L P ds H m)
include h hc

theorem instances_def {hps hr} {t : TermTable} {gs : GlobalTable L t} : GapsOk W (m.instances.define gs hps hr) :=
  Closure.define_sound hc.instances (by simpa using h.data) (avail_of_got h.bag)

theorem on_def {hps hr} {t : TermTable} {gs : GlobalTable L t} : GapsOk W (m.on.define gs hps hr) :=
  Closure.define_sound hc.on (by simpa using ⟨h.context, h.event⟩) (avail_of_got h.next)

theorem entry_def {hps hr} {t : TermTable} {gs : GlobalTable L t} : GapsOk W (m.entry.define gs hps hr) :=
  Closure.define_sound hc.entry (by simpa using h.context) (avail_of_got h.request)

end MachineCodes

end

section
variable {L : Layout T} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))}
    {H : List HandleSite} {d e : Ty}

structure ReactionOk (W : NodeRef → Prop) (L : Layout T) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite)
    (x : ReactionV T d e) : Prop where
  code : ∀ {t : TermTable} {gs : GlobalTable L t}, SoundG W (fun o => CodeOk W L P ds H _ o.1.val) (x.react.body gs)
  context : Avail L T (Ty.reactionContext d)
  requests : Got L T (.list (.dsl .request [e]))

end

section
variable {L : Layout T} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))}
    {H : List HandleSite} {v : ServiceV T}
  {live : Option (List SiteName)}

structure CommandOk (W : NodeRef → Prop) (L : Layout T) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite)
    (v : ServiceV T) {s : Side} (x : CommandEntry T v.data v.event s) : Prop where
  validates : ∀ {ht t} {gs : GlobalTable L t}, GapsOk W (RuleV.codes gs ht x.validates)
  decide : ∀ {hps hr t} {gs : GlobalTable L t}, GapsOk W (x.decide.define gs hps hr)
  ensures : ∀ {ht t} {gs : GlobalTable L t}, GapsOk W (RuleV.codes gs ht x.ensures)
  payload : Avail L T x.payload
  rejection : Avail L T x.rejection

structure QueryOk (W : NodeRef → Prop) (L : Layout T) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite)
    (v : ServiceV T) {s : Side} (q : QueryEntry T v.data s) : Prop where
  validates : ∀ {ht t} {gs : GlobalTable L t}, GapsOk W (RuleV.codes gs ht q.validates)
  resolve : ∀ {hps hr t} {gs : GlobalTable L t}, GapsOk W (q.resolve.define gs hps hr)
  payload : Avail L T q.payload
  result : Avail L T q.result

def OwnOk (W : NodeRef → Prop) (L : Layout T) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite) (v : ServiceV T)
    (k : OwnKind T v.event) : Prop :=
  match ownShape v k with
  | some (.command _ x _ site _) => CommandOk W L P ds H v x ∧ Got L T (.tuple site.1) ∧ SiteCodeOk W L P ds H site.2.any
  | some (.query _ x _ site _) => QueryOk W L P ds H v x ∧ Got L T (.tuple site.1) ∧ SiteCodeOk W L P ds H site.2.any
  | none => False

structure ServiceGot (W : NodeRef → Prop) (L : Layout T) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite)
    {v : ServiceV T} (lf : LayoutFacts v) : Prop where
  sorted : SortedLayout L lf.table
  data : Got L T v.data
  event : Got L T v.event
  caller : Got L T v.caller
  events : Got L T (.list v.event)
  unit : Got L T (.tuple [])
  table : Got L lf.table pendingTable
  apply : ∀ {hps hr t} {gs : GlobalTable L t}, GapsOk W (v.apply.define gs hps hr)
  applyContext : Avail L T (Ty.applyContext v.data)
  invariants : ∀ {ht t} {gs : GlobalTable L t}, GapsOk W (RuleV.codes gs ht v.invariants)
  machines : ∀ m ∈ v.machines, MachineGot L m ∧ MachineCodes W L P ds H m
  reactions : ∀ x ∈ v.reactions, ReactionOk W L P ds H x
  commands : ∀ x ∈ v.commands, CommandOk W L P ds H v x
  queries : ∀ q ∈ v.queries, QueryOk W L P ds H v q
  ownCommands : ∀ x ∈ v.ownCommands, CommandOk W L P ds H v x
  ownQueries : ∀ q ∈ v.ownQueries, QueryOk W L P ds H v q
  subscriptions : ∀ i : Fin v.subscriptions.length, Avail L T (v.subscriptions.get i).event ∧
    ∀ {t : TermTable} {gs : GlobalTable L t}, SoundG W (fun o => CodeOk W L P ds H _ o.1.val)
    ((v.subscriptions.get i).wrap.body gs)
  owns : ∀ k ∈ L.ownsOf v.event, OwnOk W L P ds H v k.2

theorem commandCode_sound {s : Side} {x : CommandEntry T v.data v.event s} (hx : CommandOk W L P ds H v x) {hp}
    {t : TermTable} {gs : GlobalTable L t} :
    GapsOk W (CommandCode.of gs x hp) :=
  soundG_bind hx.validates fun _ _ _ => soundG_bind hx.decide fun _ _ _ => soundG_bind hx.ensures fun _ _ _ => soundG_ofG trivial

theorem queryCode_sound {s : Side} {q : QueryEntry T v.data s} (hq : QueryOk W L P ds H v q) {hqt} {t : TermTable} {gs : GlobalTable L t} :
    GapsOk W (QueryCode.of gs q hqt) :=
  soundG_bind hq.validates fun _ _ _ => soundG_bind hq.resolve fun _ _ _ => soundG_ofG trivial

end

section
variable {L : Layout T} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))}
    {H : List HandleSite} {v : ServiceV T}
  {live : Option (List SiteName)}

/-- A site's definition fails only where its body has a reportable gap. -/
theorem define_sound {Γ ps : List Ty} {r : Ty} {s : StructureFreeSite T Γ (.fn ps r)} {hps : ps.all Ty.termCoded = true}
    {hr : r.termCoded = true} (hs : SiteCodeOk W L P ds H s.any) (hΓ : Got L T (.tuple Γ))
    (hp : ∀ u ∈ ps, Avail L T u) (hra : Avail L T r) {t : TermTable} {gs : GlobalTable L t} :
    GapsOk W (s.define gs hps hr) :=
  gapsOk_sure (p := fun _ => True) (soundG_after fun _ σ =>
    soundG_bind (hs _ σ.1 (codesOk_terms s.site.coded
        (fun u hu => avail_of_got (got_tuple hΓ u hu)) _))
      fun _ f hf => soundG_after fun h1 xs =>
        soundG_bind (hf _ (f.1.up h1).valid xs.1 (codesOk_terms (termsCoded_of_all hps) hp _) hra) fun _ _ _ => soundG_pure trivial)

structure ResponseOk (W : NodeRef → Prop) (L : Layout T) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite)
    {e : Ty} (sh : PendingShape T e) : Prop where
  responseΓ : Got L T (.tuple sh.responseΓ)
  ensuresΓ : Got L T (.tuple sh.ensuresΓ)
  payload : Avail L T sh.payload
  response : Avail L T (responseTy sh.result sh.rejection)
  onResponse : SiteCodeOk W L P ds H sh.onResponse.any
  ensures : ∀ s ∈ sh.ensures.get?, SiteCodeOk W L P ds H s.2.any

theorem ensuresDefine_sound {e : Ty} {sh : PendingShape T e} (ha : ResponseOk W L P ds H sh)
    (hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true) {t : TermTable} {gs : GlobalTable L t} :
    GapsOk W (sh.ensuresDefine gs hsh) := by
  unfold ExternalShape.ensuresDefine
  split
  · exact soundG_pure trivial
  · rename_i Γ es hes
    have hg : Got L T (.tuple Γ) := by
      have h := ha.ensuresΓ
      rwa [ExternalKind.ensuresΓ, Ensures.capturedΓ_of_get? hes] at h
    exact soundG_bind (define_sound (hps := by simp [hsh.1, responseTy_termCoded hsh.2]) (hr := rfl)
      (ha.ensures ⟨Γ, es⟩ (by simp [hes])) hg (by simpa using ⟨ha.payload, ha.response⟩) avail_bool) fun _ _ _ => soundG_pure trivial

theorem serviceCode_sound {v : ServiceV T} {lf : LayoutFacts v} (h : ServiceGot W L P ds H lf) {hd he}
    {t : TermTable} {gs : GlobalTable L t} :
    GapsOk W (ServiceCode.of gs v hd he) :=
  soundG_bind h.apply fun _ _ _ => soundG_bind h.invariants fun _ _ _ => soundG_pure trivial

theorem callers_sound {c : Ty} {hc : c.isStructureFree T = true}
    {callers : List (c.den0 T)} {t : TermTable} :
    GapsOk W (callersOf (L := L) hc callers (t := t)) := soundG_orGap_of fun _ => nofun

theorem commandEnv_sound {x : CommandV T v.data v.event v.caller} (hx : CommandOk W L P ds H v x)
    {hp} {t : TermTable} {gs : GlobalTable L t} : GapsOk W (CommandEnv.of gs v x hp) :=
  soundG_bind (commandCode_sound hx) fun _ _ _ => soundG_bind callers_sound fun _ _ _ => soundG_pure trivial

theorem queryEnv_sound {q : QueryV T v.data v.caller} (hq : QueryOk W L P ds H v q)
    {hqt} {t : TermTable} {gs : GlobalTable L t} :
    GapsOk W (QueryEnv.of gs q hqt) :=
  soundG_bind (queryCode_sound hq) fun _ _ _ => soundG_bind callers_sound fun _ _ _ => soundG_pure trivial

end

section
variable (v : ServiceV T) {bnd : BoundsV T Nat v.data}

theorem avail_use {lf : LayoutFacts v} (hw : ∀ t ∈ useTys lf (Layout.kindsOf lf), t.within T.has = true) {t : Ty}
    (ht : t ∈ useTys lf (Layout.kindsOf lf)) : Avail (Layout.ofService lf bnd) T t :=
  avail_ofService lf bnd (List.mem_append_right _ ht) (hw t ht)

theorem avail_stepTy {lf : LayoutFacts v} {t : Ty} (ht : t ∈ stepTys v) (hw : t.within T.has = true) :
    Avail (Layout.ofService lf bnd) T t :=
  avail_ofService lf bnd (List.mem_append_left _ (List.mem_append_left _ ht)) hw

theorem got_of_avail {L : Layout T} {t : Ty} (h : Avail L T t) (hs : t.sorted T = true) : Got L T t := ⟨h hs, hs⟩

/-- A layout fact under the table with a pushed declaration holds under the table before it. -/
theorem Got.pull {L : Layout T} {d : CheckedDecl T.has} {t : Ty} (h : Got L (T.push d) t) : Got L T t :=
  ⟨Layout.Has_pull d h.has, Ty.sorted_pull d t h.sorted⟩

theorem LayoutFacts.got_pull {v : ServiceV T} (lf : LayoutFacts v) {L : Layout T} {t : Ty}
    (h : Got L lf.table t) : Got L T t :=
  Got.pull (lf.toPush h)

theorem count_ofService {lf : LayoutFacts v} {t : Ty} {x : Nat × Nat} (h : (Layout.ofService lf bnd).find? t = some x) :
    x.2 = LayoutTypes.requestSlots (stepSlots v bnd (heldColls lf) (reachLits lf.uses v) (reachCaps v)) (Layout.kindsOf lf).requestFields t := by
  have := ofService_count lf bnd (t := t) (by simp [h])
  simpa [LayoutTypes.count, h] using this

end

theorem externalKind_owner {v : ServiceV T} {P : List (AnySite T)} {rs : ExternalShape T v.event}
    (hrs : rs ∈ externalShapesAt v.declared v.event P) : ∃ x, rs.toExternalKind.owner v.declared = some x := by
  rw [← Option.isSome_iff_exists]
  simp only [externalShapesAt, List.mem_flatMap] at hrs
  obtain ⟨⟨x0, d0⟩, hd0, hrs⟩ := hrs
  cases d0 with
  | externalCommand n i o j =>
    obtain ⟨⟨aΓ, a⟩, -, hrs⟩ := List.mem_filterMap.1 hrs
    split at hrs <;> cases hrs
    simp only [ExternalKind.owner, Step.requestOwner, Option.isSome_map, List.find?_isSome]
    exact ⟨_, hd0, by simp [Step.requestDeclaredBy, HandleKey.same_iff, DeclaredV.key, DeclaredV.kind, DeclaredV.handle, DeclaredV.types]⟩
  | externalQuery n i o f =>
    obtain ⟨s1, -, hrs⟩ := List.mem_flatMap.1 hrs
    obtain ⟨⟨aΓ, a⟩, -, hrs⟩ := List.mem_filterMap.1 hrs
    split at hrs <;> cases hrs
    simp only [ExternalKind.owner, Step.requestOwner, Option.isSome_map, List.find?_isSome]
    exact ⟨_, hd0, by simp [Step.requestDeclaredBy, HandleKey.same_iff, DeclaredV.key, DeclaredV.kind, DeclaredV.handle, DeclaredV.types]⟩
  | command _ | query _ | ownCommand _ | ownQuery _ | topic _ _ => simp at hrs

theorem ownersOk_ofService (v : ServiceV T) {lf : LayoutFacts v} {bnd : BoundsV T Nat v.data} :
    ∀ k ∈ (Layout.ofService lf bnd).externalsOf v.event, (k.owner v.declared).isSome = true := by
  intro k hk
  obtain ⟨⟨-, rs, hrs, rfl⟩, -⟩ :=
    Layout.external_mem_kindsOf.1 (Layout.mem_requestsOf.1 (Layout.mem_externalsOf.1 hk))
  exact Option.isSome_iff_exists.2 (externalKind_owner hrs)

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

section
variable {c : CheckedSpec T W} {v : ServiceV T} {lf : LayoutFacts v} {bnd : BoundsV T Nat v.data}
    (hv : v ∈ c.spec.services)
include hv

omit hv in
theorem rootFuns_named : ∀ r ∈ rootFuns v, ∀ h ∈ r.2.row (T.code.reached handlesC), h.Named c.spec :=
  fun _ _ h hh => c.handles h (T.code.reached_sub handlesC _ h hh)

theorem _root_.Tazuna.Ir.CheckedSpec.runnable : Runnable v :=
  runnable_of_checked (c.checked v hv) hv (rootFuns_named (c := c))

/-- An own kind of the layout has its command or query, and its site is reached from the service. -/
theorem own_kind {e : Ty} {k : OwnKind T e} (hk : ⟨e, .own k⟩ ∈ (Layout.kindsOf lf).requests) :
    (∃ r ∈ rootFuns v, k.site ∈ r.2.row (T.code.reached sitesC)) ∧ k.Listed v := by
  obtain ⟨⟨r, hr, w, hw, h, hh, hk⟩, -⟩ := Layout.own_mem_kindsOf.1 hk
  have hn := of_mem_handleKinds hk
  have hs := sitesIn_sub hn.2
  rw [lf.uses.eq] at hs
  exact ⟨⟨r, hr, hs⟩, sent_own c hv hr hw hh hn.1⟩

theorem ownShape_some {k : OwnKind T v.event} (hk : ⟨v.event, .own k⟩ ∈ (Layout.kindsOf lf).requests) :
    ∃ sh, ownShape v k = some sh := by
  obtain ⟨-, hx⟩ := own_kind hv hk
  rw [← Option.isSome_iff_exists]
  cases k <;> simp only [ownShape, Option.isSome_map]
  · exact ownCommand_isSome hx
  · exact ownQuery_isSome hx

theorem shape_within {sh : PendingShape T v.event} (hsh : sh ∈ shapes v) :
    (∀ t ∈ sh.fields, t.within T.has = true) ∧ (responseTy sh.result sh.rejection).within T.has = true := by
  have hw := c.within v hv
  have hin := shapes_inSites (c.checked v hv).reach hsh
  obtain ⟨⟨ks, snd, S⟩, hS, hks, -, xd, hxd, hinp⟩ := shapes_from (allShapes_of_mem hsh)
  refine ⟨fun t ht => ?_, ?_⟩
  · simp only [PendingShape.fields, ExternalKind.fields, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · rw [hks]
      simp only [requesterShapes, List.mem_append, List.mem_map] at hS
      rcases hS with ⟨m, hm, he⟩ | ⟨x, hx, he⟩ <;> cases he
      · simp [(hw.decl.machines m hm).1]
      · simp
    · exact (hw.declared xd hxd).wire _ hinp
    · rcases sh.ensures.capturedΓ_cases with he | ⟨s, hs, he⟩
      · simp [ExternalKind.ensuresΓ, he]
      · simp only [ExternalKind.ensuresΓ]; rw [he]; exact s.2.site.captures.within
    · exact sh.onResponse.site.captures.within
  · have := site_within c sh.onResponse.site
    exact (Ty.within_fn.1 this).1 _ (by simp)

theorem shape_ground : ∀ sh ∈ shapes v, ∀ t ∈ sh.fields, t.paramsBelow 0 = true :=
  shapes_ground (c.ok v hv) (fun x _ => (c.loaded.ok.2 x.site).1.below rfl) (c.checked v hv).reach

/-- The service's record, built once per service: its pending shapes and its layout table. -/
def LayoutFacts.ofService (U : ProgramUses T) : LayoutFacts v :=
  LayoutFacts.build U c.loaded.table.noPending (c.within v hv).decl (fun _ hsh => shape_within hv hsh) (shape_ground hv)

/-- The types a step uses are the spec's: within its table. -/
theorem useTys_within : ∀ t ∈ useTys lf (Layout.kindsOf lf), t.within T.has = true := by
  have hw := c.within v hv
  intro t ht
  simp only [useTys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_flatMap] at ht
  rcases ht with (((((((((rfl | rfl | rfl) | ⟨x, hx, rfl | rfl⟩) | ⟨m, hm, rfl | rfl | rfl | rfl | rfl⟩) |
    ⟨x, hx, rfl | rfl | rfl | rfl⟩) | ⟨q, hq, rfl | rfl | rfl⟩) | ⟨x, hx, rfl | rfl | rfl | rfl⟩) |
    ⟨q, hq, rfl | rfl | rfl⟩) | ⟨s, hs, rfl⟩) | ⟨sh, hsh, rfl⟩) | ⟨k, hk, ht⟩
  · simp [hw.decl.event]
  · rw [Ty.within_applyContext]; exact hw.decl.data
  · rw [Ty.within_option]; rfl
  · rw [Ty.within_reactionContext]; exact hw.decl.data
  · simp [hw.decl.event]
  · exact Ty.within_machineContext.2 ⟨hw.decl.data, hw.decl.machines m hm⟩
  · rw [Ty.within_next]; exact (hw.decl.machines m hm).2
  · rw [Ty.within_option, Ty.within_timer]; exact (hw.decl.machines m hm).2
  · simp [(hw.decl.machines m hm).1]
  · exact Ty.within_timerContext.2 ⟨hw.decl.data, hw.decl.machines m hm⟩
  · exact Ty.within_commandContext.2 ⟨hw.decl.data, hw.decl.caller, (hw.command hx).1⟩
  · exact Ty.within_result.2 ⟨by simp [hw.decl.event], (hw.command hx).2⟩
  · exact (hw.command hx).1
  · exact Ty.within_after.2 ⟨hw.decl.data, hw.decl.caller, (hw.command hx).1⟩
  · exact Ty.within_queryContext.2 ⟨hw.decl.data, hw.decl.caller, (hw.query hq).1⟩
  · exact (hw.query hq).2
  · exact (hw.query hq).1
  · exact Ty.within_ownCommandContext.2 ⟨hw.decl.data, (hw.ownCommand hx).1⟩
  · exact Ty.within_result.2 ⟨by simp [hw.decl.event], (hw.ownCommand hx).2⟩
  · exact (hw.ownCommand hx).1
  · exact Ty.within_ownAfter.2 ⟨hw.decl.data, (hw.ownCommand hx).1⟩
  · exact Ty.within_ownQueryContext.2 ⟨hw.decl.data, (hw.ownQuery hq).1⟩
  · exact (hw.ownQuery hq).2
  · exact (hw.ownQuery hq).1
  · exact hw.decl.subscriptions s hs
  · exact (lf.shapesWithin _ hsh).2
  · obtain ⟨e, _ | k⟩ := k
    · cases ht
    obtain ⟨-, hx⟩ := own_kind hv hk
    have hΓ : (Ty.tuple k.site.Γ).within T.has = true := k.site.site.captures.within
    cases k <;> simp only [RequestKind.stepTys, OwnKind.stepTys, List.mem_cons, List.not_mem_nil, or_false] at ht
    · obtain ⟨x, hx, -, -, rfl⟩ := hx
      rcases ht with rfl | rfl | rfl
      · exact Ty.within_nil
      · exact Ty.within_result.2 ⟨Ty.within_nil, (hw.ownCommand hx).2⟩
      · exact hΓ
    · subst ht; exact hΓ

theorem machineGot_ofService {m : MachineV T v.data v.event} (hm : m ∈ v.machines) :
    MachineGot (Layout.ofService lf bnd) m := by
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
  refine ⟨got_of_avail (avail_stepTy v (table_mem_stepTys hm) (by simp [MachineV.table, hw.decl.machines m hm])) ht, avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp)),
    avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp)),
    got_of_avail (avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp))) (by simp [Ty.next, Alt.tys, hst]),
    got_of_avail (avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp)))
      (by simp [Ty.option, Ty.timer, Alt.tys, hst]),
    got_of_avail (avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp))) (by simp [hkey]), chk.keys m hm, ?_,
    avail_stepTy v (by simp [stepTys]) hw.decl.data, avail_stepTy v (by simp [stepTys]) hw.decl.event,
    got_of_avail (avail_stepTy v (requests_mem_stepTys hm) (by simp [hw.decl.event])) (by simp [sorted_of_embeddable _ hee]),
    got_of_avail (avail_stepTy v (keyTuple_mem_stepTys hm) (by simp [(hw.decl.machines m hm).1])) (by simp [hkey])⟩
  intro x y hx hy
  rw [count_ofService v hx, count_ofService v hy]
  have hany : v.machines.any (fun m' => (Ty.same m'.table m.table).isSome) = true :=
    List.any_eq_true.2 ⟨m, hm, Ty_same_self _⟩
  simp only [LayoutTypes.requestSlots, MachineV.table]
  exact stepSlots_instances v bnd (heldColls lf) (reachLits lf.uses v) (reachCaps v) hany

theorem sorted_of_line {what : String} {t : Ty} (h : (what, t) ∈ v.lineTypes) : t.sorted T = true := by
  have he := (c.checked v hv).wire
  simp only [ServiceIn.wireOk, List.all_eq_true, Bool.and_eq_true] at he
  exact sorted_of_encodes _ (he _ (ServiceIn.wire_of_line h)).1

theorem commandTys_ofService {x : CommandV T v.data v.event v.caller} (hx : x ∈ v.commands) :
    Got (Layout.ofService lf bnd) T (Ty.commandContext v.data v.caller x.payload) ∧
      Got (Layout.ofService lf bnd) T (Ty.result (.list v.event) x.rejection) ∧
      Got (Layout.ofService lf bnd) T (Ty.after v.data v.caller x.payload) := by
  obtain ⟨⟨her, -⟩, -, -, ⟨hee, -⟩, ⟨hec, -⟩⟩ := stateTysOk_iff.1 (c.checked v hv).stateTysOk
  have hl : ∀ what t, (what, t) ∈ [(x.name ++ " payload", x.payload), (x.name ++ " rejection", x.rejection)] →
      t.sorted T = true := fun what t ht => sorted_of_line hv (what := what) (by
    simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inl (.inr ⟨x, hx, ht⟩))))
  have hu : ∀ t ∈ [Ty.commandContext v.data v.caller x.payload, Ty.result (.list v.event) x.rejection, x.payload,
      Ty.after v.data v.caller x.payload], t ∈ useTys lf (Layout.kindsOf lf) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨x, hx, ht⟩))))))
  exact ⟨got_of_avail (avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp))) (by
      simp [Ty.commandContext, Alt.tys, sorted_of_embeddable _ her, sorted_of_embeddable _ hec, hl (x.name ++ " payload") x.payload (by simp)]),
    got_of_avail (avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp))) (by
      simp [Ty.result, Alt.tys, sorted_of_embeddable _ hee, hl (x.name ++ " rejection") x.rejection (by simp)]),
    got_of_avail (avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp))) (by
      simp [Ty.after, Ty.commandContext, Alt.tys, sorted_of_embeddable _ her, sorted_of_embeddable _ hec, hl (x.name ++ " payload") x.payload (by simp)])⟩

theorem ownCommandTys_ofService {x : OwnCommandV T v.data v.event} (hx : x ∈ v.ownCommands) :
    Got (Layout.ofService lf bnd) T (Ty.ownCommandContext v.data x.payload) ∧
      Got (Layout.ofService lf bnd) T (Ty.result (.list v.event) x.rejection) ∧
      Got (Layout.ofService lf bnd) T (Ty.ownAfter v.data x.payload) := by
  obtain ⟨⟨her, -⟩, -, -, ⟨hee, -⟩, -⟩ := stateTysOk_iff.1 (c.checked v hv).stateTysOk
  have hl : ∀ what t, (what, t) ∈ [(x.name ++ " payload", x.payload), (x.name ++ " rejection", x.rejection)] →
      t.sorted T = true := fun what t ht => sorted_of_line hv (what := what) (by
    simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨x, hx, ht⟩))
  have hu : ∀ t ∈ [Ty.ownCommandContext v.data x.payload, Ty.result (.list v.event) x.rejection, x.payload,
      Ty.ownAfter v.data x.payload], t ∈ useTys lf (Layout.kindsOf lf) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inr ⟨x, hx, ht⟩))))
  exact ⟨got_of_avail (avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp))) (by
      simp [Ty.ownCommandContext, Alt.tys, sorted_of_embeddable _ her, hl (x.name ++ " payload") x.payload (by simp)]),
    got_of_avail (avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp))) (by
      simp [Ty.result, Alt.tys, sorted_of_embeddable _ hee, hl (x.name ++ " rejection") x.rejection (by simp)]),
    got_of_avail (avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp))) (by
      simp [Ty.ownAfter, Ty.ownCommandContext, Alt.tys, sorted_of_embeddable _ her, hl (x.name ++ " payload") x.payload (by simp)])⟩

theorem commandOk_ofService {x : CommandV T v.data v.event v.caller} (hx : x ∈ v.commands) :
    CommandOk W (Layout.ofService lf bnd) T.sites v.declared (T.code.collect handlesC) v x := by
  have chk := c.checked v hv
  have hr := chk.reach.commands x hx
  have hx' := root_command hx
  have ha : ∀ t ∈ [Ty.commandContext v.data v.caller x.payload, Ty.result (.list v.event) x.rejection, x.payload,
      Ty.after v.data v.caller x.payload], Avail (Layout.ofService lf bnd) T t :=
    fun t ht => avail_use v (useTys_within (lf := lf) hv) (by
      simp only [useTys, List.mem_append, List.mem_flatMap]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨x, hx, ht⟩)))))))
  exact ⟨ruleCodes_sound (ha _ (by simp)) fun r h => Fun.body_ofService c hv _ (hx'.1 r h),
    Closure.define_sound (Fun.body_ofService c hv _ hx'.2.1)
      (by simpa [Side.commandContext] using ha _ (by simp)) (ha _ (by simp)),
    ruleCodes_sound (ha _ (by simp [Side.after])) fun r h => Fun.body_ofService c hv _ (hx'.2.2 r h),
    ha _ (by simp),
    fun _ => (got_adt (commandTys_ofService hv hx).2.1 ⟨"Error", [⟨none, x.rejection⟩]⟩ (by simp) x.rejection (by simp [Alt.tys])).1⟩

theorem ownCommandOk_ofService {x : OwnCommandV T v.data v.event} (hx : x ∈ v.ownCommands) :
    CommandOk W (Layout.ofService lf bnd) T.sites v.declared (T.code.collect handlesC) v x := by
  have chk := c.checked v hv
  have hr := chk.reach.ownCommands x hx
  have hx' := root_ownCommand hx
  have ha : ∀ t ∈ [Ty.ownCommandContext v.data x.payload, Ty.result (.list v.event) x.rejection, x.payload,
      Ty.ownAfter v.data x.payload], Avail (Layout.ofService lf bnd) T t :=
    fun t ht => avail_use v (useTys_within (lf := lf) hv) (by
      simp only [useTys, List.mem_append, List.mem_flatMap]
      exact .inl (.inl (.inl (.inl (.inr ⟨x, hx, ht⟩)))))
  exact ⟨ruleCodes_sound (ha _ (by simp)) fun r h => Fun.body_ofService c hv _ (hx'.1 r h),
    Closure.define_sound (Fun.body_ofService c hv _ hx'.2.1)
      (by simpa [Side.commandContext] using ha _ (by simp)) (ha _ (by simp)),
    ruleCodes_sound (ha _ (by simp [Side.after])) fun r h => Fun.body_ofService c hv _ (hx'.2.2 r h),
    ha _ (by simp),
    fun _ => (got_adt (ownCommandTys_ofService hv hx).2.1 ⟨"Error", [⟨none, x.rejection⟩]⟩ (by simp) x.rejection (by simp [Alt.tys])).1⟩

theorem queryOk_ofService {q : QueryV T v.data v.caller} (hq : q ∈ v.queries) :
    QueryOk W (Layout.ofService lf bnd) T.sites v.declared (T.code.collect handlesC) v q := by
  have chk := c.checked v hv
  have hu : ∀ t ∈ [Ty.queryContext v.data v.caller q.payload, q.result, q.payload],
      t ∈ useTys lf (Layout.kindsOf lf) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inl (.inr ⟨q, hq, ht⟩)))))
  have hr := chk.reach.queries q hq
  have hq' := root_query hq
  exact ⟨ruleCodes_sound (avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp))) fun r h =>
    Fun.body_ofService c hv _ (hq'.1 r h),
    Closure.define_sound (Fun.body_ofService c hv _ hq'.2)
      (by simpa [Side.queryContext] using avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp)))
      (avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp))),
    avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp)), avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp))⟩

theorem ownQueryOk_ofService {q : OwnQueryV T v.data} (hq : q ∈ v.ownQueries) :
    QueryOk W (Layout.ofService lf bnd) T.sites v.declared (T.code.collect handlesC) v q := by
  have chk := c.checked v hv
  have hu : ∀ t ∈ [Ty.ownQueryContext v.data q.payload, q.result, q.payload],
      t ∈ useTys lf (Layout.kindsOf lf) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inr ⟨q, hq, ht⟩)))
  have hr := chk.reach.ownQueries q hq
  have hq' := root_ownQuery hq
  exact ⟨ruleCodes_sound (avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp))) fun r h =>
    Fun.body_ofService c hv _ (hq'.1 r h),
    Closure.define_sound (Fun.body_ofService c hv _ hq'.2)
      (by simpa [Side.queryContext] using avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp)))
      (avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp))),
    avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp)), avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp))⟩

theorem queryContext_ofService {q : QueryV T v.data v.caller} (hq : q ∈ v.queries) :
    Got (Layout.ofService lf bnd) T (Ty.queryContext v.data v.caller q.payload) := by
  obtain ⟨⟨her, -⟩, -, -, -, ⟨hec, -⟩⟩ := stateTysOk_iff.1 (c.checked v hv).stateTysOk
  refine got_of_avail (avail_use v (useTys_within (lf := lf) hv) ?_) ?_
  · simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inl (.inl (.inr ⟨q, hq, by simp⟩)))))
  · simp [Ty.queryContext, Alt.tys, sorted_of_embeddable _ her, sorted_of_embeddable _ hec, sorted_of_line hv (what := q.name ++ " payload") (t := q.payload) (by
        simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inr ⟨q, hq, by simp⟩)))]

theorem ownQueryContext_ofService {q : OwnQueryV T v.data} (hq : q ∈ v.ownQueries) :
    Got (Layout.ofService lf bnd) T (Ty.ownQueryContext v.data q.payload) := by
  obtain ⟨⟨her, -⟩, -, -, -, -⟩ := stateTysOk_iff.1 (c.checked v hv).stateTysOk
  refine got_of_avail (avail_use v (useTys_within (lf := lf) hv) ?_) ?_
  · simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inl (.inr ⟨q, hq, by simp⟩)))
  · simp [Ty.ownQueryContext, Alt.tys, sorted_of_embeddable _ her, sorted_of_line hv (what := q.name ++ " payload") (t := q.payload) (by
        simp only [ServiceIn.lineTypes, List.mem_append, List.mem_flatMap]; exact .inr ⟨q, hq, by simp⟩)]

omit hv in
theorem own_mem_requests {k : Nat × OwnKind T v.event} (hk : k ∈ (Layout.ofService lf bnd).ownsOf v.event) :
    ⟨v.event, .own k.2⟩ ∈ (Layout.kindsOf lf).requests :=
  Layout.mem_requestsOf.1 (List.mem_of_getElem? (Layout.mem_ownsOf.1 hk))

theorem ownTys_ofService {k : OwnKind T v.event} (hk : ⟨v.event, .own k⟩ ∈ (Layout.kindsOf lf).requests) :
    ∀ t ∈ k.stepTys, Got (Layout.ofService lf bnd) T t := by
  have hf := kindsOf_sorted lf _ hk
  have hu : ∀ t ∈ k.stepTys, t ∈ useTys lf (Layout.kindsOf lf) := fun t ht => by
    simp only [useTys, List.mem_append, List.mem_flatMap]
    exact .inr ⟨_, hk, ht⟩
  have got {t : Ty} (ht : t ∈ k.stepTys) (hs : t.sorted T = true) : Got (Layout.ofService lf bnd) T t :=
    got_of_avail (avail_use v (useTys_within (lf := lf) hv) (hu t ht)) hs
  have hΓ : (Ty.tuple k.site.Γ).sorted T = true := lf.sorted_pull _ (by
    simp only [RequestKind.fields, OwnKind.fields, Ty.sorteds_cons, Bool.and_eq_true] at hf; exact hf.2.1)
  obtain ⟨-, hx⟩ := own_kind hv hk
  intro t ht
  refine got ht ?_
  cases k <;> simp only [OwnKind.stepTys, List.mem_cons, List.not_mem_nil, or_false] at ht
  · obtain ⟨x, hx, -, -, rfl⟩ := hx
    have hrj : x.rejection.sorted T = true := by
      have := (ownCommandTys_ofService (bnd := bnd) (lf := lf) hv hx).2.1.2
      simp [Ty.result, Alt.tys] at this
      exact this.2
    rcases ht with rfl | rfl | rfl
    · simp [Ty.nil, Alt.tys]
    · simp [Ty.nil, Ty.result, Alt.tys, hrj]
    · exact hΓ
  · subst ht; exact hΓ

theorem ownOk_ofService {k : Nat × OwnKind T v.event} (hk : k ∈ (Layout.ofService lf bnd).ownsOf v.event) :
    OwnOk W (Layout.ofService lf bnd) T.sites v.declared (T.code.collect handlesC) v k.2 := by
  have hm := own_mem_requests hk
  have hg := ownTys_ofService (bnd := bnd) hv hm
  have hs := (own_kind hv hm).1
  obtain ⟨sh, hsh⟩ := ownShape_some hv hm
  unfold OwnOk
  rw [hsh]
  generalize k.2 = kd at sh hg hs
  cases sh with
  | command n x hx site =>
    exact ⟨ownCommandOk_ofService hv hx, hg _ (by simp [OwnKind.stepTys, OwnKind.site]), StructureFreeSite.code_ofService c hv _ hs⟩
  | query n x hx site =>
    exact ⟨ownQueryOk_ofService hv hx, hg _ (by simp [OwnKind.stepTys, OwnKind.site]), StructureFreeSite.code_ofService c hv _ hs⟩

omit hv in
theorem shapes_root {sh : PendingShape T v.event} (hsh : sh ∈ shapes v) :
    ∃ r ∈ rootFuns v, sh.InSites (r.2.row (T.code.reached sitesC)) := by
  obtain ⟨⟨ks, snd, S⟩, hS, -, hin, -⟩ := shapes_from (allShapes_of_mem hsh)
  simp only [requesterShapes, List.mem_append, List.mem_map] at hS
  rcases hS with ⟨m, hm, he⟩ | ⟨x, hx, he⟩ <;> cases he
  · exact ⟨_, (root_machine hm).2.2.2.2, hin⟩
  · exact ⟨_, root_reaction hx, hin⟩

/-- The pending table is in the layout under the service's layout table, where its entry type is declared. -/
theorem table_ofService (lf : LayoutFacts v) : Got (Layout.ofService lf bnd) lf.table pendingTable := by
  have chk := c.checked v hv
  obtain ⟨-, -, hep, -, -⟩ := stateTysOk_iff.1 chk.stateTysOk
  exact ⟨stepTys_has chk lf _ (by simp [stepTys]),
    sorted_of_embeddable _ (embeddable_pending (lf.entry_embeddable fun t ht => (hep t ht).1))⟩

theorem entry_ofService (lf : LayoutFacts v) : Got (Layout.ofService lf bnd) lf.table pendingEntry :=
  (got_table (table_ofService hv lf)).2.1

theorem responseOk_ofService (lf : LayoutFacts v) {sh : PendingShape T v.event} (hsh : sh ∈ lf.shapes) :
    ResponseOk W (Layout.ofService lf bnd) T.sites v.declared (T.code.collect handlesC) sh := by
  obtain ⟨a, ha, hat⟩ := exists_pendingAlts (k := 0) hsh
  have hf : ∀ t ∈ sh.fields, Got (Layout.ofService lf bnd) T t := fun t ht =>
    lf.got_pull (got_adt (entry_ofService (bnd := bnd) hv lf) a (by rw [lf.altsAt]; exact ha) t (by rw [hat]; exact ht))
  simp only [PendingShape.fields, ExternalKind.fields] at hf
  have hs := lf.mem_shapes hsh
  have hin := shapes_inSites (c.checked v hv).reach hs
  obtain ⟨r, hr, hr1⟩ := shapes_root hs
  exact ⟨hf _ (by simp), hf _ (by simp), avail_of_got (hf _ (by simp)),
    avail_use v (useTys_within (lf := lf) hv) (by simp only [useTys, List.mem_append, List.mem_map]; exact .inl (.inr ⟨_, hsh, rfl⟩)),
    StructureFreeSite.code_ofService c hv _ ⟨r, hr, hr1.1⟩,
    fun s hs => StructureFreeSite.code_ofService c hv _ ⟨r, hr, hr1.2 s hs⟩⟩

theorem timerDefine_ofService {m : MachineV T v.data v.event} (hm : m ∈ v.machines) :
    ∀ {t : TermTable} {gs : GlobalTable (Layout.ofService lf bnd) t}, GapsOk W (m.timerDefine gs) := by
  have hr := (c.checked v hv).reach.machines m hm
  have hg := machineGot_ofService (lf := lf) (bnd := bnd) hv hm
  intro _
  unfold MachineV.timerDefine
  split
  · rename_i t ht
    exact soundG_bind (Closure.define_sound (Fun.body_ofService c hv _ ((root_machine hm).2.2.1 t ht))
      (by simpa using hg.tctx) (avail_of_got hg.timer)) fun _ _ _ => soundG_pure (p := fun _ => True) trivial
  · exact soundG_look (foundOf_sound (lf.sortedLayout_pull (sorted_ofService c hv lf)) (avail_of_got hg.timer) has_find) fun _ _ _ =>
      soundG_pure (p := fun _ => True) trivial

theorem serviceGot_ofService (lf : LayoutFacts v) :
    ServiceGot W (Layout.ofService lf bnd) T.sites v.declared (T.code.collect handlesC) lf := by
  have chk := c.checked v hv
  have hw := c.within v hv
  obtain ⟨⟨her, -⟩, hms, hep, ⟨hee, -⟩, ⟨hec, -⟩⟩ := stateTysOk_iff.1 chk.stateTysOk
  have hev := sorted_of_embeddable _ hee
  refine ⟨sorted_ofService c hv lf, got_of_avail (avail_stepTy v (by simp [stepTys]) hw.decl.data) (sorted_of_embeddable _ her),
    got_of_avail (avail_stepTy v (by simp [stepTys]) hw.decl.event) hev,
    got_of_avail (avail_stepTy v (by simp [stepTys]) hw.decl.caller) (sorted_of_embeddable _ hec),
    got_of_avail (avail_use v (useTys_within (lf := lf) hv) (by simp [useTys])) (by simpa using hev),
    got_of_avail (avail_stepTy v (by simp [stepTys]) (by simp)) (by simp),
    table_ofService hv lf,
    Closure.define_sound (Fun.body_ofService c hv _ root_apply)
      (by simpa using ⟨avail_use v (useTys_within (lf := lf) hv) (by simp [useTys]), avail_stepTy v (by simp [stepTys]) hw.decl.event⟩)
      (avail_stepTy v (by simp [stepTys]) hw.decl.data),
    avail_use v (useTys_within (lf := lf) hv) (by simp [useTys]),
    ruleCodes_sound (avail_stepTy v (by simp [stepTys]) hw.decl.data) fun r h =>
      Fun.body_ofService c hv _ (root_invariants r h),
    fun m hm => ?_, fun x hx => ?_, fun x hx => commandOk_ofService hv hx, fun q hq => queryOk_ofService hv hq,
    fun x hx => ownCommandOk_ofService hv hx, fun q hq => ownQueryOk_ofService hv hq,
    fun i => ?_, fun key hk => ownOk_ofService hv hk⟩
  · have hr := chk.reach.machines m hm
    have hkey : m.key.sorted T = true := by
      have ht := sorted_of_embeddable _ (hms m hm).1
      simp only [MachineV.table, Ty.sorted_table, Bool.and_eq_true] at ht; exact ht.1
    have hm' := root_machine hm
    have hg := machineGot_ofService (lf := lf) (bnd := bnd) hv hm
    exact ⟨hg, Fun.body_ofService c hv _ hm'.1,
      Fun.body_ofService c hv _ hm'.2.1, timerDefine_ofService hv hm,
      Closure.body_ofService c hv _ hm'.2.2.2.2 rfl,
      ruleCodes_sound hg.context fun r h => Fun.body_ofService c hv _ (hm'.2.2.2.1 r h)⟩
  · have hu : ∀ t ∈ [Ty.reactionContext v.data, .list (.dsl .request [v.event])],
        t ∈ useTys lf (Layout.kindsOf lf) := fun t ht => by
      simp only [useTys, List.mem_append, List.mem_flatMap]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨x, hx, ht⟩))))))))
    exact ⟨Closure.body_ofService c hv _ (root_reaction hx)
      (by simp [Ty.siteAndHandleFree, Ty.siteAndHandleFrees, siteAndHandleFree_of_isStructureFree _ v.event_isStructureFree, Ty.reactionContext]),
      avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp)), got_of_avail (avail_use v (useTys_within (lf := lf) hv) (hu _ (by simp))) (by simpa using hev)⟩
  · exact ⟨avail_use v (useTys_within (lf := lf) hv) (by simp only [useTys, List.mem_append, List.mem_map]; exact .inl (.inl (.inr ⟨_, List.get_mem _ i, rfl⟩))),
      Fun.body_ofService c hv _ (root_subscribe (List.get_mem _ i))⟩

/-- Every error of the service's environment at its own layout is a gap that check reports, given that the errors of
its input types and initial state are (`inputs_ofService`): the layout's parts all have their values there. -/
theorem serviceEnv_ofService {lf : LayoutFacts v}
    (hin : ∀ t, AllReported W ((Report.check (t := t) (InputsCoded.check (Layout.ofService lf bnd) lf)).both fun _ =>
      .one (BuildE.orGap (initGap (Layout.ofService lf bnd) v) (initState (Layout.ofService lf bnd) lf)))) :
    ∀ r ∈ errorsOf (ServiceEnv.of (Layout.ofService lf bnd) v (c.checked v hv).termTys lf),
      r.Reportable W := by
  have hL : SortedLayout (Layout.ofService lf bnd) lf.table := sorted_ofService c hv lf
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
    (xs := ((Layout.ofService lf bnd).ownsOf v.event).flatMap (·.2.stepTys)) fun t ht => by
      obtain ⟨k, hk, ht⟩ := List.mem_flatMap.1 ht
      exact found_stepTy ht (ownTys_ofService hv (own_mem_requests hk) t ht).1
  obtain ⟨as, has⟩ := Found.all_of (L := Layout.ofService lf bnd) (t := fun sh => .tuple sh.responseΓ) (xs := lf.shapes)
    fun _ hsh => has_find_tuple (responseOk_ofService hv lf hsh).responseΓ.1
  obtain ⟨ns, hns⟩ := Found.all_of (L := Layout.ofService lf bnd) (t := fun sh => .tuple sh.ensuresΓ) (xs := lf.shapes)
    fun _ hsh => has_find_tuple (responseOk_ofService hv lf hsh).ensuresΓ.1
  obtain ⟨dts, hdts⟩ := datatypes_ofService c hv lf (bnd := bnd)
  obtain ⟨ow, how⟩ : ∃ ow, Owners.of (Layout.ofService lf bnd) v.event v.declared = .ok ow :=
    needAll_of (ownersOk_ofService v (bnd := bnd))
  have hL' := lf.sortedLayout_pull hL
  have hms : ∀ (ms : List (MachineV T v.data v.event)) (_ : ∀ m ∈ ms, m ∈ v.machines) hk {t : TermTable}
      (gs : GlobalTable (Layout.ofService lf bnd) t),
      AllReported W (machineEnvs chk.termTys.data chk.termTys.event ms hk gs) := by
    intro ms
    induction ms with
    | nil => intro _ _ _ _; exact allReported_pure fun _ h => nomatch h
    | cons m ms ih =>
      intro hin hk _ _
      obtain ⟨hgot, hcodes⟩ := hg.machines m (hin m (by simp))
      refine fun _ hr => reportable_of (mem_errorsOf_map hr) (allReported_both (allReported_andThen (allReported_both ?_ fun _ => ?_) fun _ r =>
        allReported_one (hgot.env hL' (hk m (by simp)) _ _)) fun _ => ih (fun m' hm' => hin m' (by simp [hm'])) _ _)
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
            nofun) fun _ _ _ => soundG_pure (p := fun _ => True) trivial))
          fun _ => allReported_check (errorsOf_defined (foundOf_sound hL' hgot.context fun h => has_find h)))
          fun _ => allReported_check (errorsOf_defined (foundOf_sound hL' hgot.tctx fun h => has_find h)))
  have hHC : ∀ {t} (gs : GlobalTable (Layout.ofService lf bnd) t), AllReported W (HandlerCodes.of gs v chk.termTys) := fun _ => by
    refine fun _ hr => reportable_of (mem_errorsOf_map hr) (allReported_both (allReported_both (allReported_both (allReported_both
      (allReported_both (allReported_both (allReported_both
      (allReported_one (serviceCode_sound hg))
      fun _ => allReported_ofMemAll fun _ x hx => allReported_one (commandEnv_sound (hg.commands x hx)))
      fun _ => allReported_ofMemAll fun _ q hq => allReported_one (queryEnv_sound (hg.queries q hq)))
      fun _ => allReported_ofMemAll fun _ x hx => allReported_one (commandCode_sound (hg.ownCommands x hx)))
      fun _ => allReported_ofMemAll fun _ q hq => allReported_one (queryCode_sound (hg.ownQueries q hq)))
      fun _ => allReported_ofMemAll fun _ x hx => allReported_one (p := fun _ => True) ?_)
      fun _ => allReported_ofMemAll fun _ x hx => allReported_one (p := fun _ => True) ?_)
      fun _ => allReported_ofMemAll fun _ x hd => ?_)
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
      have hw := hg.subscriptions i
      exact Closure.define_sound hw.2 (by simpa using hw.1) (avail_of_got hg.event)
    · have hx := hg.reactions x hx
      exact Closure.define_sound hx.code (by simpa using ⟨hx.context, avail_of_got hg.event⟩) (avail_of_got hx.requests)
    · have hreach := chk.reach.deadlines x hd
      have hroot := root_deadline hd
      have hev := avail_of_got hg.event
      have hopt : Avail (Layout.ofService lf bnd) T (Ty.option (.point .ms)) :=
        avail_use v (useTys_within hv) (by simp [useTys])
      exact fun _ hr => reportable_of (mem_errorsOf_map hr) (allReported_both (allReported_both
        (allReported_one (Closure.define_sound (Fun.body_ofService c hv _ hroot.1) (by simpa using hev)
          avail_bool))
        fun _ => (allReported_one (Closure.define_sound (Fun.body_ofService c hv _ hroot.2.1) (by simpa using hev)
          avail_bool)))
        fun _ => (allReported_one (Closure.define_sound (Fun.body_ofService c hv _ hroot.2.2)
          (by simpa using ⟨avail_of_got hg.data, hev⟩) hopt)))
  have hOE : ∀ k ∈ (Layout.ofService lf bnd).ownsOf v.event,
      ∀ {t} (gs : GlobalTable (Layout.ofService lf bnd) t), AllReported W (OwnEntry.of gs v chk.termTys k.2) := by
    rintro ⟨i, k⟩ hk _ _
    have ho := hg.owns _ hk
    have hF := fun t ht => avail_of_got (ownTys_ofService (bnd := bnd) hv (own_mem_requests hk) t ht)
    dsimp only at ho hF ⊢
    unfold OwnOk at ho
    unfold OwnEntry.of
    split
    · rename_i sh hsh
      rw [hsh] at ho
      refine fun _ hr => reportable_of (mem_errorsOf_map hr) (allReported_both (P := fun X c => sh.CodeOk X c) ?_ fun _ => ?_)
      · cases sh with
        | command => exact allReported_one (commandCode_sound ho.1)
        | query _ x hm => exact allReported_one (queryCode_sound ho.1 (hqt := chk.termTys.ownQueries x hm))
      · cases sh with
        | command => exact allReported_one (define_sound ho.2.2 ho.2.1 (by simpa using hF _ (by simp [OwnKind.stepTys])) (avail_of_got hg.events))
        | query => exact allReported_one (define_sound ho.2.2 ho.2.1 (by simpa using ho.1.result) (avail_of_got hg.events))
    · rename_i hsh
      obtain ⟨_, h⟩ := ownShape_some hv (own_mem_requests hk)
      rw [hsh] at h; cases h
  have hRD : ∀ sh (hm : sh ∈ lf.shapes) {t : TermTable} (gs : GlobalTable (Layout.ofService lf bnd) t), AllReported W
      (ResponseDefs.of gs sh (chk.termTys.shapes sh (lf.mem_shapes hm))) := by
    intro sh hm _ _
    have ha := responseOk_ofService (bnd := bnd) hv lf hm
    exact fun _ hr => reportable_of (mem_errorsOf_map hr) (allReported_both (allReported_one (define_sound ha.onResponse ha.responseΓ
      (by simpa using ha.response) (avail_of_got hg.events))) fun _ => allReported_one (ensuresDefine_sound ha _))
  have hAC : ∀ r ∈ errorsOf (both (single (Found.of (Layout.ofService lf bnd) T (Ty.applyContext v.data)))
      (ReactionsEnv.of (Layout.ofService lf bnd) v.data v.event v.reactions)), r.Reportable W := by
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
  have hCE : ∀ t, AllReported W (callerEqOf (Layout.ofService lf bnd) v (t := t)) := fun _ => by
    unfold callerEqOf
    split
    · exact allReported_pure fun _ h => nomatch h
    · exact fun _ hr => reportable_of (mem_errorsOf_map hr) (allReported_one (gapsOk_sure (p := fun _ => True)
        (soundG_bind (eqFn_sound hL' v.caller (avail_of_got hg.caller)) fun _ _ _ => soundG_pure trivial)))
  have hP : AllReported W (ServiceParts.of (Layout.ofService lf bnd) v chk.termTys lf (t := .empty)) := by
    unfold ServiceParts.of
    refine allReported_andThen (allReported_one (stepEnv_ofService (bnd := bnd) c hv lf)) fun _ _ => ?_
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
    · refine allReported_build fun _ _ => ?_
      exact allReported_andThen (allReported_both (allReported_both (allReported_both (allReported_both (allReported_both
        (hHC _) fun _ => hms v.machines (fun _ h => h) _ _)
        fun _ => allReported_ofMemAll fun _ key hk => hOE key hk _)
        fun _ => allReported_ofMemAll fun _ sh hm => hRD sh hm _) fun _ => hin _)
        fun _ => allReported_both (allReported_check hAC) fun _ => hCE _) fun _ _ => fun _ h => nomatch h
    · rename_i hd'; simp [hdts] at hd'
  intro r hr
  unfold ServiceEnv.of at hr
  dsimp only at hr
  split at hr
  · cases hr
  · rename_i h
    exact hP r (by rw [h]; exact hr)

end

end Tazuna.Smt
