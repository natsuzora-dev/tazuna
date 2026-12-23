import Tazuna.Smt.PendingEntry
import Tazuna.Smt.Handlers
import Tazuna.Smt.LayoutHas

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir BuildE

/-- What one step's encoding reads of the layout for the service `v`: the request and pending entry datatypes, the
pending table, and their defaults. The pending entry type is read under the service's layout table `lf.table`. -/
structure StepEnv (L : Layout T) {v : ServiceV T} (lf : LayoutFacts v) where
  dE : Nat
  nE : Nat
  hE : L.find? (.dsl .request [v.event]) = some (dE, nE)
  dP : Nat
  nP : Nat
  hPE : L.find? pendingEntry = some (dP, nP)
  dT : Nat
  nT : Nat
  dtT : Nat
  hT : collD L lf.table pendingTable [.dsl .fresh [], pendingEntry] = .ok (dT, nT, dtT)
  dflt : Tm (L.sort (.dsl .request [v.event]))
  pdflt : Tm (L.sort pendingEntry)
  optMs : Found L (Ty.option (.point .ms))
  requests : RequestKeys L v.event

def StepEnv.of (L : Layout T) {v : ServiceV T} (lf : LayoutFacts v) {t : TermTable} :
    BuildE t (In fun X (s : StepEnv L lf) => s.dflt.Valid X ∧ s.pdflt.Valid X) :=
  match hE : L.find? (.dsl .request [v.event]), hPE : L.find? pendingEntry,
    hT : collD L lf.table pendingTable [.dsl .fresh [], pendingEntry] with
  | some (dE, nE), some (dP, nP), .ok (dT, nT, dtT) =>
    bindE (orGap (lacks T (.dsl .request [v.event])) (G.requestDefault L T v.event)) fun _ dflt =>
    bindE (orGap (lacks lf.table pendingEntry) (G.defaultT L lf.table pendingEntry)) fun h pdflt =>
    look (Found.of L T (Ty.option (.point .ms))) fun optMs _ =>
    .pure (.ok ⟨⟨dE, nE, hE, dP, nP, hPE, dT, nT, dtT, hT, dflt.tm, pdflt.tm, optMs, RequestKeys.of L v.event⟩, dflt.valid.le h, pdflt.valid⟩)
  | none, _, _ => .pure (.error (lacks T (.dsl .request [v.event])))
  | _, none, _ => .pure (.error (lacks lf.table pendingEntry))
  | _, _, .error r => .pure (.error r)

instance {L : Layout T} {d e : Ty} {m : MachineV T d e} : Stays fun X (me : MachineEnv L m) => me.Ok X :=
  ⟨fun h hle => ⟨h.code.le hle, h.checks.le hle, h.stateDefault.le hle, h.keyDefault.le hle⟩⟩

/-- What each machine's environment built in `X` means. -/
def MachineEnvsOk {L : Layout T} {d e : Ty} {ms : List (MachineV T d e)} (X : TermTable) (mes : PerMachine (MachineEnv L) ms) : Prop :=
  ∀ p ∈ mes.toSigma, p.2.Ok X

instance {L : Layout T} {d e : Ty} {ms : List (MachineV T d e)} : Stays (MachineEnvsOk (L := L) (ms := ms)) :=
  ⟨fun h hle p hp => Stays.le (V := fun X (me : MachineEnv L p.1) => me.Ok X) (h p hp) hle⟩

/-- Each machine's environment, its handlers defined: every machine's errors, not only the first's. -/
def machineEnvs {L : Layout T} {d e : Ty} (hd : d.termCoded = true) (he : e.termCoded = true) :
    (ms : List (MachineV T d e)) → (∀ m ∈ ms, m.key.termCoded = true) → {t : TermTable} → GlobalTable L t →
    Report t (In (MachineEnvsOk (L := L) (ms := ms)))
  | [], _, _, _ => .pure (.ok ⟨.nil, fun _ h => nomatch h⟩)
  | m :: ms, hk, _, gs =>
    (Report.both (P := fun X (me : MachineEnv L m) => me.Ok X)
      (((MachineCode.of gs hd he m).both fun _ => MachineChecks.of L m).andThen fun _ r =>
        .one (MachineEnv.of hd he m (hk m (by simp)) ⟨r.val.1, r.valid.1⟩ ⟨r.val.2, r.valid.2⟩))
      fun h => machineEnvs hd he ms (fun m' h => hk m' (by simp [h])) (gs.lift h)).map (fun p => .cons p.1 p.2)
    fun h => by
      simp only [MachineEnvsOk, PerMachine.toSigma_cons, List.mem_cons, forall_eq_or_imp]
      exact h

/-- The own command or own query of the service that a request of the kind runs. -/
inductive OwnShape (v : ServiceV T) : OwnKind T v.event → Type where
  | command (n : HandleName) (x : OwnCommandV T v.data v.event) (hx : x ∈ v.ownCommands)
      (site : SiteOf T (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))) (h : x.payload.comparable T = true) :
      OwnShape v ⟨n, x.payload, .command x.rejection, site, h⟩
  | query (n : HandleName) (x : OwnQueryV T v.data) (hx : x ∈ v.ownQueries)
      (site : SiteOf T (Ty.fn [x.result] (.list v.event))) (h : x.payload.comparable T = true) :
      OwnShape v ⟨n, x.payload, .query x.result, site, h⟩

def OwnShape.ofCommand {v : ServiceV T} (n : HandleName) (x : OwnCommandV T v.data v.event) (hx : x ∈ v.ownCommands) :
    {i j : Ty} → i = x.payload → j = x.rejection → (s : SiteOf T (Ty.fn [Ty.result Ty.nil j] (.list v.event))) →
    (h : i.comparable T = true) → OwnShape v ⟨n, i, .command j, s, h⟩
  | _, _, rfl, rfl, s, h => .command n x hx s h

def OwnShape.ofQuery {v : ServiceV T} (n : HandleName) (x : OwnQueryV T v.data) (hx : x ∈ v.ownQueries) :
    {i o : Ty} → i = x.payload → o = x.result → (s : SiteOf T (Ty.fn [o] (.list v.event))) →
    (h : i.comparable T = true) → OwnShape v ⟨n, i, .query o, s, h⟩
  | _, _, rfl, rfl, s, h => .query n x hx s h

def ownShape (v : ServiceV T) : (k : OwnKind T v.event) → Option (OwnShape v k)
  | ⟨n, i, .command j, s, h⟩ => (Step.ownCommand (v := v) n i j).map fun ⟨x, hx, hi, hj⟩ => .ofCommand n x hx hi hj s h
  | ⟨n, i, .query o, s, h⟩ => (Step.ownQuery (v := v) n i o).map fun ⟨x, hx, hi, ho⟩ => .ofQuery n x hx hi ho s h

/-- The shape's command or query is the first of the service's that its handle and types name, which is the one a step runs. -/
def OwnShape.Found {v : ServiceV T} {k : OwnKind T v.event} : OwnShape v k → Prop
  | .command n x hx _ _ => Step.ownCommand (v := v) n x.payload x.rejection = some ⟨x, hx, rfl, rfl⟩
  | .query n x hx _ _ => Step.ownQuery (v := v) n x.payload x.result = some ⟨x, hx, rfl, rfl⟩

theorem ownShape_found {v : ServiceV T} {k : OwnKind T v.event} {sh : OwnShape v k} (h : ownShape v k = some sh) : sh.Found := by
  obtain ⟨_, _, _ | _, _, _⟩ := k <;> obtain ⟨⟨x, hx, hi, hj⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 h <;> subst hi hj <;> exact hf

/-- The codes of an own kind's handlers: its command's or its query's. -/
abbrev OwnShape.Code (L : Layout T) {v : ServiceV T} {k : OwnKind T v.event} : OwnShape v k → Type
  | .command _ x .. => CommandCode L x
  | .query _ x .. => QueryCode L x

/-- The definition of an own kind's `on_response`: its site's, applied to the command's result or the query's. -/
abbrev OwnShape.Response (L : Layout T) {v : ServiceV T} {k : OwnKind T v.event} : OwnShape v k → Type
  | .command _ x _ site _ => SiteDef T L site.1 [Ty.result Ty.nil x.rejection] (.list v.event)
  | .query _ x _ site _ => SiteDef T L site.1 [x.result] (.list v.event)

/-- An own kind the service sends: its shape, its handlers' codes, and its `on_response`'s definition, each encoded
once. -/
structure OwnEntry (L : Layout T) (v : ServiceV T) (k : OwnKind T v.event) where
  shape : OwnShape v k
  shape_eq : ownShape v k = some shape
  code : shape.Code L × Tm .bool
  onResponse : shape.Response L

section
variable {L : Layout T} {v : ServiceV T} {k : OwnKind T v.event}
open TermTable

/-- What an own kind's handler codes built in `X` mean: its command's or query's definitions, and a condition exact
for their fittings. -/
def OwnShape.CodeOk (X : TermTable) : (sh : OwnShape v k) → sh.Code L × Tm .bool → Prop
  | .command _ x .., c => CommandCode.Ok X c.1 ∧ Decides (x.fits L.count) X c.2
  | .query _ x .., c => QueryCode.Ok X c.1 ∧ Decides (x.fits L.count) X c.2

/-- What an own kind's `on_response` built in `X` means: its site's function. -/
def OwnShape.ResponseOk (X : TermTable) : (sh : OwnShape v k) → sh.Response L → Prop
  | .command _ _ _ site _, d => SiteDef.Ok X site.2 d
  | .query _ _ _ site _, d => SiteDef.Ok X site.2 d

theorem OwnShape.CodeOk.le {X X' : TermTable} {sh : OwnShape v k} {c : sh.Code L × Tm .bool}
    (h : sh.CodeOk X c) (hle : X.Le X') : sh.CodeOk X' c := by
  cases sh with
  | command => exact ⟨h.1.le hle, h.2.le hle⟩
  | query => exact ⟨h.1.le hle, h.2.le hle⟩

instance {sh : OwnShape v k} : Stays fun X (c : sh.Code L × Tm .bool) => sh.CodeOk X c := ⟨.le⟩

theorem OwnShape.ResponseOk.le {X X' : TermTable} {sh : OwnShape v k} {d : sh.Response L}
    (h : sh.ResponseOk X d) (hle : X.Le X') : sh.ResponseOk X' d := by
  cases sh <;> exact SiteDef.Ok.le h hle

def OwnShape.code {t : TermTable} (gs : GlobalTable L t) (tys : TermTys v) :
    (sh : OwnShape v k) → BuildE t (In fun X (c : sh.Code L × Tm .bool) => sh.CodeOk X c)
  | .command _ x hx .. => CommandCode.of gs x (tys.ownCommands x hx)
  | .query _ x hx .. => QueryCode.of gs x (tys.ownQueries x hx)

def OwnShape.respond {t : TermTable} (gs : GlobalTable L t) (tys : TermTys v) :
    (sh : OwnShape v k) → BuildE t (In fun X (d : sh.Response L) => sh.ResponseOk X d)
  | .command _ _ _ site _ => site.2.define gs rfl rfl
  | .query _ x hx site _ => site.2.define gs (by simp [(tys.ownQueries x hx).2]) rfl

/-- What an own kind's entry built in `X` means: its handlers' codes and its `on_response`. -/
structure OwnEntry.Ok (X : TermTable) (e : OwnEntry L v k) : Prop where
  code : e.shape.CodeOk X e.code
  onResponse : e.shape.ResponseOk X e.onResponse

instance : Stays fun X (e : OwnEntry L v k) => e.Ok X := ⟨fun h hle => ⟨h.code.le hle, h.onResponse.le hle⟩⟩

def OwnEntry.of {t : TermTable} (gs : GlobalTable L t) (v : ServiceV T) (tys : TermTys v) (k : OwnKind T v.event) :
    Report t (In fun X (e : OwnEntry L v k) => e.Ok X) :=
  match h : ownShape v k with
  | some sh => (Report.one (sh.code gs tys)).both (fun h => .one (sh.respond (gs.lift h) tys)) |>.map
      (fun (c, r) => ⟨sh, h, c, r⟩) fun h => ⟨h.1, h.2⟩
  | none => .pure (.error [(EncodeGap.layout (.requestKind k.handle.name) : EncodeGaps)])

end

theorem responseTy_termCoded {o : Ty} (h : o.termCoded = true) : (j : Option Ty) → (responseTy o j).termCoded = true
  | some _ => rfl
  | none => h

/-- A pending request's response handlers, each defined once: its `on_response` and its `ensures`. -/
structure ResponseDefs (L : Layout T) {ds : List (String × ExternalDeclaredV T)} {e : Ty} (sh : PendingShape T ds e) where
  hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true
  onResponse : SiteDef T L sh.responseΓ [responseTy sh.result sh.rejection] (.list e)
  ensures : Option ((Γ : List Ty) × SiteDef T L Γ [sh.payload, responseTy sh.result sh.rejection] .bool)

section
variable {L : Layout T} {ds : List (String × ExternalDeclaredV T)}
open TermTable

/-- What a request's `ensures` defined in `X` means: none where the request has none, else its site's function. -/
def EnsuresOk (X : TermTable) {e : Ty} (k : ExternalKind T e)
    (d : Option ((Γ : List Ty) × SiteDef T L Γ [k.payload, responseTy k.result k.rejection] .bool)) : Prop :=
  (k.ensures.get? = none ∧ d = none) ∨
    ∃ Γ es dΓ, k.ensures.get? = some ⟨Γ, es⟩ ∧ d = some ⟨Γ, dΓ⟩ ∧ SiteDef.Ok X es dΓ

/-- A request's `ensures` defined once, if it has one. -/
def _root_.Tazuna.Ir.ExternalKind.ensuresDefine {t : TermTable} (gs : GlobalTable L t) {e : Ty} (k : ExternalKind T e)
    (hk : k.payload.termCoded = true ∧ k.result.termCoded = true) : BuildE t (In fun X d => EnsuresOk (L := L) X k d) :=
  match h : k.ensures.get? with
  | none => .pure (.ok ⟨none, .inl ⟨h, rfl⟩⟩)
  | some ⟨Γ, es⟩ => bindE (es.define gs (by simp [hk.1, responseTy_termCoded hk.2]) rfl) fun _ d =>
    .pure (.ok ⟨some ⟨Γ, d.val⟩, .inr ⟨Γ, es, d.val, h, rfl, d.valid⟩⟩)

/-- What a pending request's response handlers defined in `X` mean: each its site's function. -/
structure ResponseDefs.Ok (X : TermTable) {e : Ty} {sh : PendingShape T ds e} (rd : ResponseDefs L sh) : Prop where
  onResponse : SiteDef.Ok X sh.onResponse.2 rd.onResponse
  ensures : EnsuresOk X sh.toExternalKind rd.ensures

instance {e : Ty} {k : ExternalKind T e} : Stays fun X d => EnsuresOk (L := L) X k d :=
  ⟨fun h hle => h.imp id fun ⟨Γ, es, d, h1, h2, h3⟩ => ⟨Γ, es, d, h1, h2, h3.le hle⟩⟩

instance {e : Ty} {sh : PendingShape T ds e} : Stays fun X (rd : ResponseDefs L sh) => rd.Ok X :=
  ⟨fun h hle => ⟨h.onResponse.le hle, Stays.le (V := fun X d => EnsuresOk X _ d) h.ensures hle⟩⟩

def ResponseDefs.of {t : TermTable} (gs : GlobalTable L t) {e : Ty} (sh : PendingShape T ds e)
    (hsh : sh.payload.termCoded = true ∧ sh.result.termCoded = true) :
    Report t (In fun X (rd : ResponseDefs L sh) => rd.Ok X) :=
  (Report.one (sh.onResponse.2.define gs (by simp [responseTy_termCoded hsh.2]) rfl)).both (fun h => .one (sh.ensuresDefine (gs.lift h) hsh))
  |>.map (fun (o, n) => ⟨hsh, o, n⟩) fun h => ⟨h.1, h.2⟩

end

def lacksType (T : TypeTable) (t : Ty) : EncodeGap :=
  if !t.embeddable T then .unencodable (.unsortable t) else .layout (.type t)

/-- A type of a step input's values that the layout `L` codes: `L` holds it under `T`, it has SMT values, and its
tables' keys are keyable, so every atoms check of its values has terms (`atomsOf`). -/
def TyCoded (L : Layout T) (T : TypeTable) (t : Ty) : Prop :=
  L.Has T t ∧ t.embeddable T = true ∧ t.keysKeyable T = true

instance {L : Layout T} {T : TypeTable} {t : Ty} : Decidable (TyCoded L T t) := by
  unfold TyCoded; infer_instance

/-- The atoms check `W` of a value of a coded type: `atomsT`, which has one for a coded type. -/
def atomsOf {L : Layout T} {t : Ty} (h : TyCoded L T t) {b : TermTable} (W : AtomCheck b) :
    Check b (L.sort t) :=
  (atomsT L W T t).get (atomsT_isSome t h.1 h.2.1 fun _ => h.2.2)

theorem atomsOf_eq {L : Layout T} {t : Ty} (h : TyCoded L T t) {b : TermTable} (W : AtomCheck b) :
    atomsT L W T t = some fun {_} => atomsOf h W :=
  (Option.some_get _).symm

/-- The sort of a coded type. -/
def TyCoded.sort {L : Layout T} {t : Ty} (h : TyCoded L T t) : SmtSort :=
  (L.sort? t).get (sort?_of_has t h.1 (sorted_of_embeddable t h.2.1))

theorem TyCoded.sort_eq {L : Layout T} {t : Ty} (h : TyCoded L T t) : L.sort? t = some h.sort :=
  (Option.some_get _).symm

/-- The types of the values a step's input carries, kind by kind, and the service's event, which a deadline's trigger
is. -/
def kindTys (v : ServiceV T) (lf : LayoutFacts v) : List Ty :=
  v.caller :: v.commands.map (·.payload) ++ v.queries.map (·.payload) ++
    lf.shapes.map (fun sh => responseTy sh.result sh.rejection) ++ v.subscriptions.map (·.event) ++
    v.machines.map (·.key) ++ [v.event]

/-- The layout codes every type of `kindTys`, so each input's checks have terms whatever its terms are. -/
def InputsCoded (L : Layout T) {v : ServiceV T} (lf : LayoutFacts v) : Prop := ∀ t ∈ kindTys v lf, TyCoded L T t

instance {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} : Decidable (InputsCoded L lf) := by
  unfold InputsCoded; infer_instance

section
variable {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} (h : InputsCoded L lf)
include h

theorem InputsCoded.caller : TyCoded L T v.caller := h _ (by simp [kindTys])
theorem InputsCoded.command (i : Fin v.commands.length) : TyCoded L T (v.commands.get i).payload :=
  h _ (List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
    List.mem_append_left _ <| List.mem_cons_of_mem _ <| List.mem_map_of_mem (List.get_mem _ _))
theorem InputsCoded.query (i : Fin v.queries.length) : TyCoded L T (v.queries.get i).payload :=
  h _ (List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
    List.mem_append_right _ <| List.mem_map_of_mem (List.get_mem _ _))
theorem InputsCoded.response (k : Fin (shapes v).length) :
    TyCoded L T (responseTy (lf.shape k).result (lf.shape k).rejection) :=
  h _ (List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_right _ <|
    List.mem_map_of_mem (f := fun sh : PendingShape T v.declared v.event => responseTy sh.result sh.rejection) (List.getElem_mem _))
theorem InputsCoded.event (i : Fin v.subscriptions.length) : TyCoded L T (v.subscriptions.get i).event :=
  h _ (List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_right _ <|
    List.mem_map_of_mem (List.get_mem _ _))
theorem InputsCoded.key (j : Fin v.machines.length) : TyCoded L T (v.machines.get j).key :=
  h _ (List.mem_append_left _ <| List.mem_append_right _ <| List.mem_map_of_mem (List.get_mem _ _))
theorem InputsCoded.trigger : TyCoded L T v.event := h _ (by simp [kindTys])

end

section
variable {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

inductive SlotRole where
  | int | value
deriving DecidableEq

def _root_.Tazuna.Ir.StepKind.values (lf : LayoutFacts v) : StepKind v → List (Ty × SlotRole)
  | .command i => [(v.caller, .value), ((v.commands.get i).payload, .value)]
  | .query i => [(v.caller, .value), ((v.queries.get i).payload, .value)]
  | .response k => [(.int, .int), (responseTy (lf.shape k).result (lf.shape k).rejection, .value)]
  | .event i => [((v.subscriptions.get i).event, .value)]
  | .clock => [(.int, .int)]
  | .timer j _ => [((v.machines.get j).key, .value)]

def _root_.Tazuna.Ir.StepKind.tys (lf : LayoutFacts v) (k : StepKind v) : List Ty := (k.values lf).map (·.1)

def SymInput.tys (inp : SymInput lf n) : List Ty := inp.kind.tys lf

def SymInput.vars (inp : SymInput lf n) : List Nat := (List.range inp.tys.length).map (inp.base + ·)

end

def _root_.Tazuna.Ir.StepKind.sorts {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} (h : InputsCoded L lf) :
    StepKind v → List SmtSort
  | .command i => [h.caller.sort, (h.command i).sort]
  | .query i => [h.caller.sort, (h.query i).sort]
  | .response k => [.int, (h.response k).sort]
  | .event i => [(h.event i).sort]
  | .clock => [.int]
  | .timer j _ => [(h.key j).sort]

/-- Whether the layout codes the input types, or the gap of each type it does not. -/
def InputsCoded.check (L : Layout T) {v : ServiceV T} (lf : LayoutFacts v) : Except (List EncodeGaps) (PLift (InputsCoded L lf)) :=
  if h : InputsCoded L lf then .ok ⟨h⟩
  else .error (((kindTys v lf).filter fun t => !decide (TyCoded L T t)).map fun t => (lacksType T t : EncodeGaps))

/-- That the variable `n` is a natural number. -/
def natT {t : TermTable} (n : Nat) : Build t (TmIn · .bool) :=
  (G.int 0).bind fun _ z =>
  (G.var _ n).bind fun h2 x =>
  G.le (z.lift h2) x

/-- What the input's values hold where they are well formed (`SymInput.wf`), total over coded input types. -/
def SymInput.wfT {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (h : InputsCoded L lf) {t : TermTable} :
    SymInput lf n → Build t (TmIn · .bool)
  | ⟨⟨.command i, _⟩, b⟩ => both (wf h.caller b) (wf (h.command i) (b + 1))
  | ⟨⟨.query i, _⟩, b⟩ => both (wf h.caller b) (wf (h.query i) (b + 1))
  | ⟨⟨.response k, _⟩, b⟩ => both (natT b) (wf (h.response k) (b + 1))
  | ⟨⟨.event i, _⟩, b⟩ => wf (h.event i) b
  | ⟨⟨.clock, _⟩, b⟩ => natT b
  | ⟨⟨.timer j _, _⟩, b⟩ => wf (h.key j) b
where
  wf {t : TermTable} {ty : Ty} (h : TyCoded L T ty) (k : Nat) : Build t (TmIn · .bool) :=
    atomsOf h .wf (.refl t) (.var _ k)
  both {t : TermTable} (a : Build t (TmIn · .bool)) (b : {u : TermTable} → Build u (TmIn · .bool)) :
      Build t (TmIn · .bool) :=
    a.bind fun _ a => b.bind fun h2 b => G.andT (a.lift h2) b

section
variable {M : SolverModel}

theorem SymInput.wfT.wf_keeps {L : Layout T} {ty : Ty} (h : TyCoded L T ty) (k : Nat) {t : TermTable} :
    (SymInput.wfT.wf (t := t) h k).Keeps fun X c => ∀ M, ((∃ y : ty.den T, decodeV L ty (M.vars k) = some y) →
      X.Holds M c.tm) ∧ (Sorted L T ty (M.vars k) → X.Holds M c.tm → ∃ y : ty.den T, decodeV L ty (M.vars k) = some y) :=
  (wfT_keeps ty _ (atomsOf_eq h .wf) _ (Read.gives_var _ k)).mono fun _ _ hc M =>
    ⟨fun ⟨_, hd⟩ => hc.holds_of_decode hd, fun hs hH => Option.isSome_iff_exists.1 ((hc M hs).1 hH)⟩

theorem natT_keeps (n : Nat) {t : TermTable} :
    (natT (t := t) n).Keeps fun X c => ∀ M, ((∃ k, natOf (M.vars n) = some k) → X.Holds M c.tm) ∧
      ((∃ i, M.vars n = .int i) → X.Holds M c.tm → ∃ k, natOf (M.vars n) = some k) := by
  unfold natT
  refine Build.Keeps.bind (G.int_keeps 0) fun h1 z hz => ?_
  refine Build.Keeps.bind (G.var_keeps _ n) fun h2 x hx => ?_
  refine (G.le_keeps _ _).mono fun X hX hc M => ?_
  have l2 := (G.le _ _).le.trans hX
  have e : ∀ i, M.vars n = .int i → (X.Holds M (G.le (z.lift h2) x).val.tm ↔ 0 ≤ i) := fun i hi => by
    simp only [TermTable.Holds, TmIn.tm, hc M, TmIn.lift_id, hz X (by le_chain) M, hx X l2 M, hi]
    exact decide_eq_true_iff
  exact ⟨fun ⟨k, hk⟩ => (e _ (natOf_eq hk)).2 (Int.natCast_nonneg k), fun ⟨i, hi⟩ hH =>
    ⟨i.toNat, by simp [natOf, hi, (e i hi).1 hH]⟩⟩

theorem SymInput.wfT.both_keeps {t : TermTable} {a : Build t (TmIn · .bool)}
    {b : {u : TermTable} → Build u (TmIn · .bool)} {D1 D2 S1 S2 : SolverModel → Prop}
    (ha : a.Keeps fun X c => ∀ M, (D1 M → X.Holds M c.tm) ∧ (S1 M → X.Holds M c.tm → D1 M))
    (hb : ∀ {u : TermTable}, (b (u := u)).Keeps fun X c => ∀ M, (D2 M → X.Holds M c.tm) ∧
      (S2 M → X.Holds M c.tm → D2 M)) :
    (SymInput.wfT.both a b).Keeps fun X c => ∀ M, (D1 M ∧ D2 M → X.Holds M c.tm) ∧
      (S1 M ∧ S2 M → X.Holds M c.tm → D1 M ∧ D2 M) := by
  unfold SymInput.wfT.both
  refine Build.Keeps.bind ha fun h1 a ha => ?_
  refine Build.Keeps.bind hb fun h2 b hb => ?_
  refine (G.andT_holds _ _).mono fun X hX hc M => ?_
  have l2 := (G.andT _ _).le.trans hX
  have ha := ha X (by le_chain) M
  have hb := hb X l2 M
  rw [hc M, TmIn.lift_tm]
  exact ⟨fun h => ⟨ha.1 h.1, hb.1 h.2⟩, fun hs h => ⟨ha.2 hs.1 h.1, hb.2 hs.2 h.2⟩⟩

/-- The well-formedness check of an input: it holds wherever the input decodes, and where it holds of values in their
sorts, the input decodes. -/
theorem SymInput.wfT_keeps {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (h : InputsCoded L lf)
    {hc : v.caller.isStructureFree T = true} (inp : SymInput lf n) {t : TermTable} :
    (inp.wfT h (t := t)).Keeps fun X c => ∀ M, (∀ x, inp.decode M L hc = some x → X.Holds M c.tm) ∧
      (Forall2 (fun t x => Sorted L T t (M.vars x)) inp.tys inp.vars → X.Holds M c.tm →
        ∃ x, inp.decode M L hc = some x) := by
  obtain ⟨⟨k, slot⟩, b⟩ := inp
  cases k with
  | command i | query i =>
    refine (wfT.both_keeps (wfT.wf_keeps h.caller b) (wfT.wf_keeps _ (b + 1))).mono
      fun X _ hc M => ⟨fun x hd => (hc M).1 ?_, fun hs hH => ?_⟩
    · obtain ⟨y1, h1, hd⟩ := Option.bind_eq_some_iff.1 hd
      obtain ⟨y2, hy2, -⟩ := Option.map_eq_some_iff.1 hd
      exact ⟨⟨y1, h1⟩, y2, hy2⟩
    · obtain ⟨⟨y1, h1⟩, y2, h2⟩ := (hc M).2 ⟨hs.1, hs.2.1⟩ hH
      exact ⟨_, by simp only [SymInput.decode, h1, h2]; rfl⟩
  | response k =>
    refine (wfT.both_keeps (natT_keeps b) (wfT.wf_keeps (h.response k) (b + 1))).mono
      fun X _ hc M => ⟨fun x hd => (hc M).1 ?_, fun hs hH => ?_⟩
    · simp only [SymInput.decode, decodeResponse] at hd
      split at hd
      · obtain ⟨k', h1, hd⟩ := Option.bind_eq_some_iff.1 hd
        obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 hd
        exact ⟨⟨k', h1⟩, y, hy⟩
      · cases hd
    · obtain ⟨⟨m, hm⟩, y, hy⟩ := (hc M).2 ⟨by simpa [Sorted] using hs.1, hs.2.1⟩ hH
      have hrs : (responseTy (lf.shape k).result (lf.shape k).rejection).isStructureFree T = true :=
        (lf.shape k).response_isStructureFree
      exact Option.isSome_iff_exists.1 (by simp only [SymInput.decode, decodeResponse, hrs, dite_true, hm,
        Option.bind_some, hy, Option.map_some, Option.isSome_some])
  | event i =>
    refine (wfT.wf_keeps (h.event i) b).mono fun X _ hc M => ⟨fun x hd => (hc M).1 ?_, fun hs hH => ?_⟩
    · obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 hd; exact ⟨y, hy⟩
    · obtain ⟨y, hy⟩ := (hc M).2 hs.1 hH
      exact ⟨_, by simp only [SymInput.decode, hy]; rfl⟩
  | clock =>
    refine (natT_keeps b).mono fun X _ hc M => ⟨fun x hd => (hc M).1 ?_, fun hs hH => ?_⟩
    · obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.1 hd; exact ⟨k, hk⟩
    · obtain ⟨m, hm⟩ := (hc M).2 (by simpa [Sorted] using hs.1) hH
      exact ⟨_, by simp only [SymInput.decode, hm]; rfl⟩
  | timer j =>
    refine (wfT.wf_keeps (h.key j) b).mono fun X _ hc M => ⟨fun x hd => (hc M).1 ?_, fun hs hH => ?_⟩
    · obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 hd; exact ⟨y, hy⟩
    · obtain ⟨y, hy⟩ := (hc M).2 hs.1 hH
      exact ⟨_, by simp only [SymInput.decode, hy]; rfl⟩

end

section
variable {L : Layout T}

/-- The term of a table with no rows; none where the layout lacks the table or a default of its columns. -/
def emptyTable {S : Signatures} (L : Layout S) (k w : Ty) {x : (Ty.table k w).den S} (hx : x.1 = []) :
    Option (Make (In (TermOf L (.table k w) x))) :=
  match hc : L.coll? (.table k w) [k, w], G.defaultsS L S [k, w] with
  | some (d, n, dt), some b => some fun _ => (b _).bind fun _ xs =>
    ((G.freeSlotsTerm (L.dtOf (.table k w)) dt n xs).sure (P := fun r => ∀ M, RelV L (.table k w) x (r.den M)) fun M => by
      have e := G.freeSlotsTerm_keeps (d := L.dtOf (.table k w)) (dt := dt) (n := n) xs _ (.refl _) M
      refine (RelWith_table L).2 ⟨d, n, dt, _, hc, List.length_replicate, e.trans (by rw [LayoutTypes.dtOf_eq (LayoutTypes.coll?_eq.1 hc).1]), fun p hp => ?_, [], hx ▸ .refl _, ?_⟩
      · rw [(List.mem_replicate.1 hp).2, SlotItems.length_dens]; rfl
      · simp [Holds2, occupied, Forall2]).bind fun _ r => .pure ⟨r.1.tm, r.1.valid, r.2⟩
  | _, _ => none

theorem Ty.up_table_length (k w : Ty) (h : (Ty.table k w).isStructureFree T = true) (x : (Ty.table k w).den0 T) :
    (Ty.up (T := T) (.table k w) h x).1.length = x.1.length := by
  have hk : k.isStructureFree T = true := (Bool.and_eq_true _ _ ▸ h).1
  have hw : w.isStructureFree T = true := (Bool.and_eq_true _ _ ▸ h).2
  rw [Ty.up_table k w h hk hw, List.length_map]

theorem MachinesRel.le {v : ServiceV T} {X X' : TermTable} {M : SolverModel} (hle : X.Le X') :
    (ms : List (MachineV T v.data v.event)) → (xs : PerMachine (fun m => Tm (L.sort m.table)) ms) →
    (sms : Step.Machines ms) → (∀ p ∈ xs.toSigma, p.2.Valid X) → MachinesRel X M L ms xs sms → MachinesRel X' M L ms xs sms
  | [], .nil, .nil, _, _ => trivial
  | _ :: ms, .cons x xs, .cons _ sms, hv, h => by
    obtain ⟨⟨tbl, hr, he⟩, h⟩ := h
    have hx : x.Valid X := hv ⟨_, x⟩ (by simp [PerMachine.toSigma])
    exact ⟨⟨tbl, by rw [TermTable.den_le hle M hx.1]; exact hr, he⟩,
      MachinesRel.le hle ms xs sms (fun p hp => hv p (by simp [PerMachine.toSigma, hp])) h⟩

theorem StateRel.le {v : ServiceV T} {lf : LayoutFacts v} {X X' : TermTable} {M : SolverModel} {S : SymState L v}
    {s : State v} (hle : X.Le X') (hv : S.Valid X) (h : StateRel X M L lf S s) : StateRel X' M L lf S s where
  data := by rw [TermTable.den_le hle M hv.data.1]; exact h.data
  now := by rw [TermTable.den_le hle M hv.now.1]; exact h.now
  fresh := by rw [TermTable.den_le hle M hv.fresh.1]; exact h.fresh
  nextId := by rw [TermTable.den_le hle M hv.nextId.1]; exact h.nextId
  pending := by rw [TermTable.den_le hle M hv.pending.1]; exact h.pending
  machines := MachinesRel.le hle _ _ _ hv.machines h.machines

/-- What a state's terms built in `X` mean: the state `s`. -/
def SymState.Of {v : ServiceV T} (lf : LayoutFacts v) (s : State v) (X : TermTable) (S : SymState L v) : Prop := S.Valid X ∧ ∀ M, StateRel X M L lf S s

instance {v : ServiceV T} {lf : LayoutFacts v} {s : State v} : Stays (SymState.Of (L := L) lf s) :=
  ⟨fun h hle => ⟨h.1.le hle, fun M => (h.2 M).le hle h.1⟩⟩

/-- The tables of machines with no instance. -/
def noInstances (L : Layout T) {v : ServiceV T} : (ms : List (MachineV T v.data v.event)) →
    Option (Make (In fun X (ts : PerMachine (fun m => Tm (L.sort m.table)) ms) => (∀ p ∈ ts.toSigma, p.2.Valid X) ∧
      ∀ M, MachinesRel X M L ms ts (PerMachine.ofFn (fun _ => ⟨[], .nil⟩) ms)))
  | [] => some fun _ => .pure ⟨.nil, fun _ h => (nomatch h), fun _ => trivial⟩
  | m :: ms => do
    let b ← emptyTable L m.key m.state (x := Ty.up (T := T) m.table m.table_isStructureFree ⟨[], List.Pairwise.nil⟩)
      (List.eq_nil_of_length_eq_zero (Ty.up_table_length m.key m.state m.table_isStructureFree ⟨[], List.Pairwise.nil⟩))
    let bs ← noInstances L ms
    pure fun _ => (b _).bind fun _ x => (bs _).bind fun h xs => .pure ⟨.cons x.val xs.val, by
        simp only [PerMachine.toSigma, List.mem_cons, forall_eq_or_imp]; exact ⟨x.valid.1.le h, xs.valid.1⟩,
      fun M => ⟨⟨⟨[], List.Pairwise.nil⟩, (TermOf.stays.le x.valid h).2 M, by simp [instancesIn, instancesOf]⟩, xs.valid.2 M⟩⟩

/-- The initial state's terms; none where its data exceeds its slots or the layout lacks a type of it. -/
def initState (L : Layout T) {v : ServiceV T} (lf : LayoutFacts v) : Option (Make (In (SymState.Of (L := L) lf (Step.State.init v)))) := do
  let r ← embedT (T := T) L v.data (Ty.up _ v.data_isStructureFree v.initial)
  let p ← emptyTable (L.toLayoutTypes.bare (T := lf.table)) (.dsl .fresh []) pendingEntry (x := ⟨[], List.Pairwise.nil⟩) rfl
  let tables ← noInstances L v.machines
  pure fun _ => (r _).bind fun _ r => (p _).bind fun h1 p => (tables _).bind fun h2 ts => ((G.int 0).sure (P := fun z => ∀ M, z.den M = .int 0) (G.int_keeps 0 _ (.refl _))).bind fun h3 z =>
    .pure ⟨⟨r.1.tm, z.1.tm, z.1.tm, z.1.tm, p.val, ts.val⟩,
      ⟨r.1.valid.le (by le_chain), z.1.valid, z.1.valid, z.1.valid, p.valid.1.le (by le_chain), fun q hq => (ts.valid.1 q hq).le h3⟩,
      fun M => ⟨by
        show RelV L _ _ (TermTable.den _ M r.1.id); rw [r.1.den_at (by le_chain) M]; exact r.2 M, z.2 M, z.2 M, z.2 M,
        ⟨⟨[], List.Pairwise.nil⟩, (TermOf.stays.le p.valid (by le_chain)).2 M, .nil⟩, .le h3 _ _ _ ts.valid.1 (ts.valid.2 M)⟩⟩

end

/-- The gap of an initial state with no terms: its data's slots exceed the bounds, or the layout lacks its type. -/
def initGap (L : Layout T) (v : ServiceV T) : EncodeGap :=
  if (embedV (T := T) L v.data (Ty.up _ v.data_isStructureFree v.initial)).isSome then .layout (.type v.data)
  else .unencodable (.slots v.data)

/-- What a service's reactions read of the layout: their context's datatype, the request list each returns, and the
empty tuple a request slot's tail is. -/
structure ReactionsEnv (L : Layout T) (d e : Ty) where
  context : Found L (Ty.reactionContext d)
  requests : FoundColl L (.list (.dsl .request [e])) [.dsl .request [e]]
  unit : Found L (.tuple [])

/-- The reactions' layout parts, checked only for a service with reactions, the only one that reads them. -/
def ReactionsEnv.of (L : Layout T) (d e : Ty) {α : Type} :
    (xs : List α) → Except (List EncodeGaps) (xs ≠ [] → ReactionsEnv L d e)
  | [] => .ok fun h => absurd rfl h
  | _ :: _ => (fun ((c, r), u) _ => ⟨c, r, u⟩) <$> both (both (single (Found.of L T (Ty.reactionContext d)))
      (single (FoundColl.of L (.list (.dsl .request [e])) [.dsl .request [e]]))) (single (Found.of L T (.tuple [])))

/-- The caller type's equality, defined when a command or query admits callers: admission compares the caller with
each one its handler lists. -/
def callerEqOf (L : Layout T) (v : ServiceV T) {t : TermTable} :
    Report t (In fun X (eq : v.commands ≠ [] ∨ v.queries ≠ [] → EqT (L.sort v.caller)) => ∀ h, (eq h).ok X ∧ ∀ M, EqMeans (T := T) M L v.caller (eq h)) :=
  if h : v.commands.isEmpty ∧ v.queries.isEmpty then .pure (.ok ⟨fun h' => absurd h' (by simp_all [List.isEmpty_iff]),
    fun h' => absurd h' (by simp_all [List.isEmpty_iff])⟩)
  else (Report.one (eqOf L v.caller)).map (fun e _ => e) fun h _ => h

/-- What a service's questions read, each built once: its layout's parts, its handlers' definitions, its input types'
coding and its initial state. -/
structure ServiceParts (L : Layout T) (v : ServiceV T) (lf : LayoutFacts v) extends StepEnv L lf where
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
  ownTys : ∀ t ∈ (L.ownsOf v.event).flatMap (·.2.stepTys), Found L t
  responseΓs : ∀ sh ∈ lf.shapes, Found L (.tuple sh.responseΓ)
  ensuresΓs : ∀ sh ∈ lf.shapes, Found L (.tuple sh.ensuresΓ)
  datatypes : List Datatype
  hdatatypes : L.datatypes? lf.table = some datatypes
  ownEntries : PerItem (fun k => OwnEntry L v k.2) (L.ownsOf v.event)
  responses : PerItem (ResponseDefs L) lf.shapes
  code : HandlerCodes L v
  inputs : InputsCoded L lf
  init : SymState L v
  applyContext : Found L (Ty.applyContext v.data)
  reactions : v.reactions ≠ [] → ReactionsEnv L v.data v.event
  callerEq : v.commands ≠ [] ∨ v.queries ≠ [] → EqT (L.sort v.caller)

section
variable {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v}

/-- What the service's parts built in `X` mean: the defaults' and the initial state's terms are built there, and each
definition means its function there. -/
structure ServiceParts.Ok (X : TermTable) (p : ServiceParts L v lf) : Prop where
  dflt : p.dflt.Valid X
  pdflt : p.pdflt.Valid X
  code : p.code.Ok X
  machines : MachineEnvsOk X p.machines
  ownEntries : AllItems (fun X k (e : OwnEntry L v k.2) => e.Ok X) X p.ownEntries
  responses : AllItems (fun X _ (rd : ResponseDefs L _) => rd.Ok X) X p.responses
  init : p.init.Of lf (Step.State.init v) X
  callerEq : ∀ h, (p.callerEq h).ok X ∧ ∀ M, EqMeans (T := T) M L v.caller (p.callerEq h)

end

/-- The service's parts. Its errors are the layout's first gap, or every handler's gap in the order the
service lists them, then each input type's and the initial state's, then the apply and reaction contexts' and the caller
equality's: check prints them. -/
def ServiceParts.of (L : Layout T) (v : ServiceV T) (tys : TermTys v) (lf : LayoutFacts v) {t : TermTable} :
    Report t (In fun X (p : ServiceParts L v lf) => p.Ok X) :=
  (Report.one (StepEnv.of L lf)).andThen fun _ s =>
  .look (FoundColl.of L (.list v.event) [v.event]) fun es =>
  .look (Found.all L (fun x => Ty.commandContext v.data v.caller x.payload) v.commands) fun cs =>
  .look (Found.all L (fun x => Ty.after v.data v.caller x.payload) v.commands) fun afs =>
  .look (Found.all L (fun x => Ty.result (.list v.event) x.rejection) v.commands) fun rs =>
  .look (Found.all L (fun q => Ty.queryContext v.data v.caller q.payload) v.queries) fun qs =>
  .look (Found.all L (fun x => Ty.ownCommandContext v.data x.payload) v.ownCommands) fun ocs =>
  .look (Found.all L (fun x => Ty.ownAfter v.data x.payload) v.ownCommands) fun oafs =>
  .look (Found.all L (fun x => Ty.result (.list v.event) x.rejection) v.ownCommands) fun ors =>
  .look (Found.all L (fun q => Ty.ownQueryContext v.data q.payload) v.ownQueries) fun oqs =>
  .look (Found.all L id ((L.ownsOf v.event).flatMap (·.2.stepTys))) fun os =>
  .look (Found.all L (fun sh => .tuple sh.responseΓ) lf.shapes) fun as =>
  .look (Found.all L (fun sh => .tuple sh.ensuresΓ) lf.shapes) fun ns =>
  match hd : L.datatypes? lf.table with
  | some dts =>
    (T.globalTable L).bind fun h0 gs =>
    (((((HandlerCodes.of gs v tys).both
      fun h => machineEnvs tys.data tys.event v.machines tys.keys (gs.lift h)).both
      fun h1 => .ofMemAll (P := fun X (k : Nat × OwnKind T v.event) (e : OwnEntry L v k.2) => e.Ok X) fun h k _ => OwnEntry.of (gs.lift (h1.trans h)) v tys k.2).both
      fun h1 => .ofMemAll (P := fun X sh (rd : ResponseDefs L sh) => rd.Ok X)
        fun h sh hsh => ResponseDefs.of (gs.lift (h1.trans h)) sh (tys.shapes sh (lf.mem_shapes hsh))).both
      fun _ => (Report.check (InputsCoded.check L lf)).both fun _ => .one (orGap (initGap L v) (initState L lf))).both
      (fun _ => (Report.check (both (single (Found.of L T (Ty.applyContext v.data))) (ReactionsEnv.of L v.data v.event v.reactions))).both
        fun _ => callerEqOf L v)
    |>.andThen fun h r => .pure (match r with
      | ⟨(((((hc, ms), oes), rds), ic, s0), (ac, rx), ce), hr⟩ =>
        .ok ⟨⟨s.val, tys, ms, es, cs, afs, rs, qs, ocs, oafs, ors, oqs, os, as, ns, dts, hd, oes, rds, hc, ic.down, s0, ac, rx, ce⟩,
          s.valid.1.le (h0.trans h), s.valid.2.le (h0.trans h), hr.1.1.1.1.1, hr.1.1.1.1.2, hr.1.1.1.2, hr.1.1.2, hr.1.2.2, hr.2.2⟩)
  | none => .pure (.error [(EncodeGap.layout (.type v.data) : EncodeGaps)])

/-- A service's environment: its parts, built once from the empty table, and the table they are built in. -/
structure ServiceEnv (L : Layout T) (v : ServiceV T) (lf : LayoutFacts v)
    extends ServiceParts L v lf where
  tab : TermTable
  ok : toServiceParts.Ok tab

/-- The service's environment, or its parts' gaps (`ServiceParts.of`). -/
def ServiceEnv.of (L : Layout T) (v : ServiceV T) (tys : TermTys v) (lf : LayoutFacts v) :
    Except (List EncodeGaps) (ServiceEnv L v lf) :=
  let r := ServiceParts.of L v tys lf (t := .empty)
  match r.val with
  | .ok p => .ok ⟨p.val, r.tab, p.valid⟩
  | .error e => .error e

def ServiceEnv.owns {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} (senv : ServiceEnv L v lf)
    {i : Nat} {k : OwnKind T v.event} (hk : (i, k) ∈ L.ownsOf v.event) : OwnEntry L v k :=
  senv.ownEntries.find (i, k) hk

theorem ServiceEnv.owns_ok {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v}
    (senv : ServiceEnv L v lf) {i : Nat} {k : OwnKind T v.event} (hk : (i, k) ∈ L.ownsOf v.event) : (senv.owns hk).Ok senv.tab :=
  senv.ok.ownEntries _ (PerItem.find_mem _ (i, k) hk)

def ServiceEnv.own {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} (senv : ServiceEnv L v lf)
    {k : Nat × OwnKind T v.event} (hk : k ∈ L.ownsOf v.event) {t : Ty} (ht : t ∈ k.2.stepTys) : Found L t :=
  senv.ownTys t (List.mem_flatMap.2 ⟨k, hk, ht⟩)

end Tazuna.Smt
