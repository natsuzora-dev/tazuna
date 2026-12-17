import Tazuna.Smt.PendingEntry
import Tazuna.Smt.Handlers

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- What one step's encoding reads of the layout for the service `v`: the request and pending entry datatypes, the
pending table, and their defaults. The pending entry type is read under the service's layout table `lf.table`. -/
structure StepEnv (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) where
  dE : Nat
  nE : Nat
  hE : L.find? (.dsl .request [v.event]) = some (dE, nE)
  dP : Nat
  nP : Nat
  hPE : L.find? (pendingEntry T) = some (dP, nP)
  dT : Nat
  nT : Nat
  dtT : Nat
  hT : collD L lf.table (pendingTable T) [.dsl .fresh [], pendingEntry T] = .ok (dT, nT, dtT)
  dflt : Term (L.sort (.dsl .request [v.event]))
  hdflt : requestDefault L T v.event = some dflt
  pdflt : Term (L.sort (pendingEntry T))
  hpdflt : defaultT L lf.table (pendingEntry T) = some pdflt
  optMs : Found L (Ty.option (.point .ms))
  requests : RequestKeys L v.event

def StepEnv.of (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) : Except EncodeGap (StepEnv L lf) :=
  match hE : L.find? (.dsl .request [v.event]), hPE : L.find? (pendingEntry T),
    hT : collD L lf.table (pendingTable T) [.dsl .fresh [], pendingEntry T], hdflt : requestDefault L T v.event,
    hpdflt : defaultT L lf.table (pendingEntry T) with
  | some (dE, nE), some (dP, nP), .ok (dT, nT, dtT), some dflt, some pdflt => do
    pure ⟨dE, nE, hE, dP, nP, hPE, dT, nT, dtT, hT, dflt, hdflt, pdflt, hpdflt, ← Found.of L T (Ty.option (.point .ms)),
      RequestKeys.of L v.event⟩
  | none, _, _, _, _ => .error (lacks T (.dsl .request [v.event]))
  | _, none, _, _, _ => .error (lacks lf.table (pendingEntry T))
  | _, _, .error r, _, _ => .error r
  | _, _, _, none, _ => .error (lacks T (.dsl .request [v.event]))
  | _, _, _, _, none => .error (lacks lf.table (pendingEntry T))

/-- Each machine's environment, its handlers defined: every machine's errors, not only the first's. -/
def machineEnvs (L : Layout) {d e : Ty} (hd : d.termCoded = true) (he : e.termCoded = true) :
    (ms : List (MachineV T d e)) → (∀ m ∈ ms, m.key.termCoded = true) →
    Except (List EncodeGap) (PerMachine (MachineEnv L) ms)
  | [], _ => .ok .nil
  | m :: ms, hk => (fun p => .cons p.1 p.2) <$>
    both (do single (MachineEnv.of L hd he m (hk m (by simp)) (← MachineCode.of L hd he m)))
      (machineEnvs L hd he ms fun m' h => hk m' (by simp [h]))

def siteFor (P : List (AnySite T)) (t : Ty) (k : SiteKey) : Option ((Γ : List Ty) × StructureFreeSite T Γ t) :=
  (sitesOf P t).find? fun s => siteMatch s.2 k

theorem siteFor_spec {P : List (AnySite T)} {t : Ty} {k : SiteKey} {Γ : List Ty} {s : StructureFreeSite T Γ t}
    (h : siteFor P t k = some ⟨Γ, s⟩) : s.any ∈ P ∧ s.site = k.site ∧ Γ = k.Γ := by
  have hm := List.mem_of_find?_eq_some h
  have hs := List.find?_some h
  simp only [siteMatch, Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨mem_sitesOf.1 hm, hs.1, eq_of_sames hs.2⟩

inductive OwnShape (v : ServiceV T) (key : OwnKey) where
  | command (x : OwnCommandV T v.data v.event) (hx : x ∈ v.ownCommands) (Γ : List Ty)
      (site : StructureFreeSite T Γ (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event)))
      (htys : key.stepTys = [Ty.nil, Ty.result Ty.nil x.rejection, .tuple Γ])
  | query (x : OwnQueryV T v.data) (hx : x ∈ v.ownQueries) (Γ : List Ty)
      (site : StructureFreeSite T Γ (Ty.fn [x.result] (.list v.event))) (htys : key.stepTys = [.tuple Γ])

def ownShape (v : ServiceV T) (P : List (AnySite T)) : (key : OwnKey) → Option (OwnShape v key)
  | .command _ name i j a =>
    match Step.ownCommand (v := v) name i j with
    | some ⟨x, hx, _, hj⟩ =>
      match hs : siteFor P (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event)) a with
      | some ⟨Γ, s⟩ => some (.command x hx Γ s (by simp only [OwnKey.stepTys, hj, (siteFor_spec hs).2.2]))
      | none => none
    | none => none
  | .query _ name i o a =>
    match Step.ownQuery (v := v) name i o with
    | some ⟨x, hx, _⟩ =>
      match hs : siteFor P (Ty.fn [x.result] (.list v.event)) a with
      | some ⟨Γ, s⟩ => some (.query x hx Γ s (by simp only [OwnKey.stepTys, (siteFor_spec hs).2.2]))
      | none => none
    | none => none

/-- The codes of an own kind's handlers: its command's or its query's. -/
abbrev OwnShape.Code (L : Layout) {v : ServiceV T} {key : OwnKey} : OwnShape v key → Type
  | .command x .. => CommandCode L x
  | .query x .. => QueryCode L x

def OwnShape.code (L : Layout) {v : ServiceV T} {key : OwnKey} (tys : TermTys v) :
    (sh : OwnShape v key) → Except EncodeGap (sh.Code L × Term .bool)
  | .command x hx .. => CommandCode.of L x (tys.ownCommands x hx)
  | .query x hx .. => QueryCode.of L x (tys.ownQueries x hx)

/-- The definition of an own kind's `on_response`: its site's, applied to the command's result or the query's. -/
abbrev OwnShape.Response (L : Layout) {v : ServiceV T} {key : OwnKey} : OwnShape v key → Type
  | .command x _ Γ _ _ => SiteDef T L Γ [Ty.result Ty.nil x.rejection] (.list v.event)
  | .query x _ Γ _ _ => SiteDef T L Γ [x.result] (.list v.event)

def OwnShape.respond (L : Layout) {v : ServiceV T} {key : OwnKey} (tys : TermTys v) :
    (sh : OwnShape v key) → Except EncodeGap (sh.Response L)
  | .command _ _ _ site _ => site.define L rfl rfl
  | .query x hx _ site _ => site.define L (by simp [(tys.ownQueries x hx).2]) rfl

/-- An own kind the service sends: its shape, its handlers' codes, and its `on_response`'s definition, each encoded
once. -/
structure OwnEntry (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (tys : TermTys v) (key : OwnKey) where
  shape : OwnShape v key
  shape_eq : ownShape v P key = some shape
  code : Defined (shape.code L tys)
  onResponse : Defined (shape.respond L tys)

def OwnEntry.of (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (tys : TermTys v) (key : OwnKey) :
    Except (List EncodeGap) (OwnEntry L P v tys key) :=
  match h : ownShape v P key with
  | some sh => (fun (c, r) => ⟨sh, h, c, r⟩) <$> both (Defined.of (sh.code L tys)) (Defined.of (sh.respond L tys))
  | none => .error [.layout (.externalKind key.name.name)]

theorem responseTy_termCoded {o : Ty} (h : o.termCoded = true) : (j : Option Ty) → (responseTy o j).termCoded = true
  | some _ => rfl
  | none => h

/-- A request's `ensures` defined once, if it has one. -/
def _root_.Tazuna.Ir.ExternalShape.ensuresDefine (L : Layout) {e : Ty} (sh : ExternalShape T e)
    (hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true) :
    Except EncodeGap (Option ((Γ : List Ty) × SiteDef T L Γ [sh.payload, responseTy sh.result sh.rejection] .bool)) :=
  match sh.ensures.get? with
  | none => .ok none
  | some ⟨Γ, es⟩ => (fun d => some ⟨Γ, d⟩) <$> es.define L (by simp [hsh.1, responseTy_termCoded hsh.2]) rfl

/-- A pending request's response handlers, each defined once: its `on_response` and its `ensures`. -/
structure ResponseDefs (L : Layout) {e : Ty} (sh : PendingShape T e) where
  hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true
  onResponse : Defined (sh.onResponse.define L (by simp [responseTy_termCoded hsh.2]) rfl)
  ensures : Defined (sh.ensuresDefine L hsh)

def ResponseDefs.of (L : Layout) {e : Ty} (sh : PendingShape T e) (hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true) :
    Except (List EncodeGap) (ResponseDefs L sh) :=
  (fun (o, n) => ⟨hsh, o, n⟩) <$>
    both (Defined.of (sh.onResponse.define L (by simp [responseTy_termCoded hsh.2]) rfl)) (Defined.of (sh.ensuresDefine L hsh))

structure ServiceEnv (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (lf : LayoutFacts v) extends StepEnv L lf where
  tys : TermTys v
  machines : PerMachine (MachineEnv L) v.machines
  events : FoundColl L T (.list v.event) [v.event]
  commandContexts : ∀ x ∈ v.commands, Found L (Ty.commandContext v.data v.caller x.payload)
  afters : ∀ x ∈ v.commands, Found L (Ty.after v.data v.caller x.payload)
  commandResults : ∀ x ∈ v.commands, Found L (Ty.result (.list v.event) x.rejection)
  queryContexts : ∀ q ∈ v.queries, Found L (Ty.queryContext v.data v.caller q.payload)
  ownCommandContexts : ∀ x ∈ v.ownCommands, Found L (Ty.ownCommandContext v.data x.payload)
  ownAfters : ∀ x ∈ v.ownCommands, Found L (Ty.ownAfter v.data x.payload)
  ownCommandResults : ∀ x ∈ v.ownCommands, Found L (Ty.result (.list v.event) x.rejection)
  ownQueryContexts : ∀ q ∈ v.ownQueries, Found L (Ty.ownQueryContext v.data q.payload)
  ownTys : ∀ t ∈ (L.ownsOf v.event).flatMap OwnKey.stepTys, Found L t
  responseΓs : ∀ sh ∈ lf.shapes, Found L (.tuple sh.responseΓ)
  ensuresΓs : ∀ sh ∈ lf.shapes, Found L (.tuple sh.ensuresΓ)
  datatypes : List Datatype
  hdatatypes : L.datatypes? lf.table = some datatypes
  owners : Owners L v.event v.declared
  ownEntries : PerItem (OwnEntry L P v tys) (L.ownsOf v.event)
  responses : PerItem (ResponseDefs L) lf.shapes
  code : HandlerCodes L v tys

/-- The service's environment: its layout's parts, and each of its handlers defined. Its errors are the layout's first
gap, or every handler's gap, in the order the service lists them: check prints them. -/
def ServiceEnv.of (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (tys : TermTys v) (lf : LayoutFacts v) :
    Except (List EncodeGap) (ServiceEnv L P v lf) := do
  let s ← single (StepEnv.of L lf)
  let es ← single (FoundColl.of L T (.list v.event) [v.event])
  let cs ← single (Found.all L T (fun x => Ty.commandContext v.data v.caller x.payload) v.commands)
  let afs ← single (Found.all L T (fun x => Ty.after v.data v.caller x.payload) v.commands)
  let rs ← single (Found.all L T (fun x => Ty.result (.list v.event) x.rejection) v.commands)
  let qs ← single (Found.all L T (fun q => Ty.queryContext v.data v.caller q.payload) v.queries)
  let ocs ← single (Found.all L T (fun x => Ty.ownCommandContext v.data x.payload) v.ownCommands)
  let oafs ← single (Found.all L T (fun x => Ty.ownAfter v.data x.payload) v.ownCommands)
  let ors ← single (Found.all L T (fun x => Ty.result (.list v.event) x.rejection) v.ownCommands)
  let oqs ← single (Found.all L T (fun q => Ty.ownQueryContext v.data q.payload) v.ownQueries)
  let os ← single (Found.all L T id ((L.ownsOf v.event).flatMap OwnKey.stepTys))
  let as ← single (Found.all L T (fun sh => .tuple sh.responseΓ) lf.shapes)
  let ns ← single (Found.all L T (fun sh => .tuple sh.ensuresΓ) lf.shapes)
  let ow ← single (Owners.of L v.event v.declared)
  match hd : L.datatypes? lf.table with
  | some dts => do
    let (((hc, ms), oes), rds) ← both (both (both (HandlerCodes.of L v tys) (machineEnvs L tys.data tys.event v.machines tys.keys))
      (PerItem.ofMemAll fun key _ => OwnEntry.of L P v tys key))
      (PerItem.ofMemAll fun sh h => ResponseDefs.of L sh (tys.shapes sh (lf.mem_shapes h)))
    pure ⟨s, tys, ms, es, cs, afs, rs, qs, ocs, oafs, ors, oqs, os, as, ns, dts, hd, ow, oes, rds, hc⟩
  | none => .error [.layout (.type v.data)]

def ServiceEnv.owns {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (key : OwnKey) (hk : key ∈ L.ownsOf v.event) : OwnEntry L P v senv.tys key :=
  senv.ownEntries.find key hk

def ServiceEnv.own {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {key : OwnKey} (hk : key ∈ L.ownsOf v.event) {t : Ty} (ht : t ∈ key.stepTys) : Found L t :=
  senv.ownTys t (List.mem_flatMap.2 ⟨key, hk, ht⟩)

end Tazuna.Smt
