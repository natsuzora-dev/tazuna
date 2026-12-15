import Tazuna.Smt.PendingEntry

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

structure StepEnv (L : Layout) {e : Ty} (shs : List (PendingShape T e)) where
  dE : Nat
  nE : Nat
  hE : L.find? (.dsl .request [e]) = some (dE, nE)
  dP : Nat
  nP : Nat
  hPE : L.find? (pendingEntry shs) = some (dP, nP)
  dT : Nat
  nT : Nat
  dtT : Nat
  hT : collD L (pendingTable shs) [.dsl .fresh [], pendingEntry shs] = .ok (dT, nT, dtT)
  dflt : Term (L.sort (.dsl .request [e]))
  hdflt : requestDefault L e = some dflt
  pdflt : Term (L.sort (pendingEntry shs))
  hpdflt : defaultT L (pendingEntry shs) = some pdflt
  optMs : Found L (Ty.option (.point .ms))
  requests : RequestKeys L e

def StepEnv.of (L : Layout) {e : Ty} (shs : List (PendingShape T e)) : Except EncodeGap (StepEnv L shs) :=
  match hE : L.find? (.dsl .request [e]), hPE : L.find? (pendingEntry shs),
    hT : collD L (pendingTable shs) [.dsl .fresh [], pendingEntry shs], hdflt : requestDefault L e,
    hpdflt : defaultT L (pendingEntry shs) with
  | some (dE, nE), some (dP, nP), .ok (dT, nT, dtT), some dflt, some pdflt => do
    pure ⟨dE, nE, hE, dP, nP, hPE, dT, nT, dtT, hT, dflt, hdflt, pdflt, hpdflt, ← Found.of L (Ty.option (.point .ms)),
      RequestKeys.of L e⟩
  | none, _, _, _, _ => .error (lacks (.dsl .request [e]))
  | _, none, _, _, _ => .error (lacks (pendingEntry shs))
  | _, _, .error r, _, _ => .error r
  | _, _, _, none, _ => .error (lacks (.dsl .request [e]))
  | _, _, _, _, none => .error (lacks (pendingEntry shs))

def machineEnvs (L : Layout) {d e : Ty} : (ms : List (MachineV T d e)) → (∀ m ∈ ms, m.key.termCoded = true) →
    Except EncodeGap (PerMachine (MachineEnv L) ms)
  | [], _ => pure .nil
  | m :: ms, hk => do
    pure (.cons (← MachineEnv.of L m (hk m (by simp))) (← machineEnvs L ms fun m' h => hk m' (by simp [h])))

structure TermTys (v : ServiceV T) : Prop where
  data : v.data.termCoded = true
  event : v.event.termCoded = true
  caller : v.caller.termCoded = true
  keys : ∀ m ∈ v.machines, m.key.termCoded = true
  commands : ∀ x ∈ v.commands, x.payload.termCoded = true
  queries : ∀ q ∈ v.queries, q.payload.termCoded = true ∧ q.result.termCoded = true
  ownCommands : ∀ x ∈ v.ownCommands, x.payload.termCoded = true
  ownQueries : ∀ q ∈ v.ownQueries, q.payload.termCoded = true ∧ q.result.termCoded = true
  subscriptions : ∀ s ∈ v.subscriptions, s.event.termCoded = true
  shapes : ∀ sh ∈ shapes v, sh.payload.termCoded = true ∧ sh.result.termCoded = true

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

structure ServiceEnv (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (shs : List (PendingShape T v.event)) extends StepEnv L shs where
  tys : TermTys v
  machines : PerMachine (MachineEnv L) v.machines
  events : FoundColl L (.list v.event) [v.event]
  commandContexts : ∀ x ∈ v.commands, Found L (Ty.commandContext v.data v.caller x.payload)
  afters : ∀ x ∈ v.commands, Found L (Ty.after v.data v.caller x.payload)
  commandResults : ∀ x ∈ v.commands, Found L (Ty.result (.list v.event) x.rejection)
  queryContexts : ∀ q ∈ v.queries, Found L (Ty.queryContext v.data v.caller q.payload)
  ownCommandContexts : ∀ x ∈ v.ownCommands, Found L (Ty.ownCommandContext v.data x.payload)
  ownAfters : ∀ x ∈ v.ownCommands, Found L (Ty.ownAfter v.data x.payload)
  ownCommandResults : ∀ x ∈ v.ownCommands, Found L (Ty.result (.list v.event) x.rejection)
  ownQueryContexts : ∀ q ∈ v.ownQueries, Found L (Ty.ownQueryContext v.data q.payload)
  ownTys : ∀ t ∈ (L.ownsOf v.event).flatMap OwnKey.stepTys, Found L t
  responseΓs : ∀ sh ∈ shs, Found L (.tuple sh.responseΓ)
  ensuresΓs : ∀ sh ∈ shs, Found L (.tuple sh.ensuresΓ)
  datatypes : List Datatype
  hdatatypes : L.datatypes? = some datatypes
  owners : Owners L v.event v.declared
  owns : ∀ key ∈ L.ownsOf v.event, {sh : OwnShape v key // ownShape v P key = some sh}

def ServiceEnv.of (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (tys : TermTys v) (shs : List (PendingShape T v.event)) :
    Except EncodeGap (ServiceEnv L P v shs) := do
  let s ← StepEnv.of L shs
  let ms ← machineEnvs L v.machines tys.keys
  let es ← FoundColl.of L (.list v.event) [v.event]
  let cs ← Found.all L (fun x => Ty.commandContext v.data v.caller x.payload) v.commands
  let afs ← Found.all L (fun x => Ty.after v.data v.caller x.payload) v.commands
  let rs ← Found.all L (fun x => Ty.result (.list v.event) x.rejection) v.commands
  let qs ← Found.all L (fun q => Ty.queryContext v.data v.caller q.payload) v.queries
  let ocs ← Found.all L (fun x => Ty.ownCommandContext v.data x.payload) v.ownCommands
  let oafs ← Found.all L (fun x => Ty.ownAfter v.data x.payload) v.ownCommands
  let ors ← Found.all L (fun x => Ty.result (.list v.event) x.rejection) v.ownCommands
  let oqs ← Found.all L (fun q => Ty.ownQueryContext v.data q.payload) v.ownQueries
  let os ← Found.all L id ((L.ownsOf v.event).flatMap OwnKey.stepTys)
  let as ← Found.all L (fun sh => .tuple sh.responseΓ) shs
  let ns ← Found.all L (fun sh => .tuple sh.ensuresΓ) shs
  match hd : L.datatypes? with
  | some dts => pure ⟨s, tys, ms, es, cs, afs, rs, qs, ocs, oafs, ors, oqs, os, as, ns, dts, hd, ← Owners.of L v.event v.declared,
    ← needAll (fun key : OwnKey => .layout (.externalKind key.name.name)) (ownShape v P) (L.ownsOf v.event)⟩
  | none => .error (.layout (.type v.data))

def ServiceEnv.own {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {shs : List (PendingShape T v.event)} (senv : ServiceEnv L P v shs)
    {key : OwnKey} (hk : key ∈ L.ownsOf v.event) {t : Ty} (ht : t ∈ key.stepTys) : Found L t :=
  senv.ownTys t (List.mem_flatMap.2 ⟨key, hk, ht⟩)

end Tazuna.Smt
