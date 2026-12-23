import Tazuna.Smt.Encode.Prims

/-! Each built-in's code. -/

namespace Tazuna.Smt

open Tazuna.Ir BuildE G
variable {T : Signatures} {L : Layout T} {t : TermTable}

/-- The `i`th type argument. -/
abbrev argOf (args : List Ty) (i : Nat) : Ty := (Ty.param i).inst args

/-- A built-in of plain type arguments has a plain `i`th one. -/
theorem plainArg {p : Prim} {args : List Ty} (h : p.ok T args = true) (hp : p.sig.structureFreeArgs = true) (i : Nat) :
    (argOf args i).isStructureFree T = true :=
  (Ty.isStructureFree_inst (Prim.structureFreeOf h hp) (.param i)).trans rfl

variable (L) in
def primCode (p : Prim) (lit : p.Lit) (args : List Ty) (h : p.ok T args = true) : Except EncodeGaps (CodeIn L (p.ty.inst args) t) :=
  match p, lit, args, h with
  | .length, _, _, _ => .ok <| closed fun xs => one (len (xs.hd.term rfl))
  | .dateFromEpochDay, _, _, _ | .durationMilliseconds, _, _, _ => .ok <| closed fun xs => one (.pure (xs.hd.term rfl))
  | .dateAddDays, _, _, _ | .durationAdd, _, _, _ | .instantAdd, _, _, _ =>
    .ok <| closed fun xs => one (add (xs.hd.term rfl) (xs.tl.hd.term rfl))
  | .dateDaysBetween, _, _, _ | .instantDiff, _, _, _ => .ok <| closed fun xs => one (sub (xs.tl.hd.term rfl) (xs.hd.term rfl))
  | .durationSeconds, _, _, _ => .ok <| closed fun xs => one (G.scaleT (xs.hd.term rfl) 1000)
  | .durationMinutes, _, _, _ => .ok <| closed fun xs => one (G.scaleT (xs.hd.term rfl) 60000)
  | .durationHours, _, _, _ => .ok <| closed fun xs => one (G.scaleT (xs.hd.term rfl) 3600000)
  | .instantIsBefore, _, _, _ => .ok <| closed fun xs => one (lt (xs.hd.term rfl) (xs.tl.hd.term rfl))
  | .instantIsAfter, _, _, _ => .ok <| closed fun xs => one (lt (xs.tl.hd.term rfl) (xs.hd.term rfl))
  | .require, _, args, _ => .ok <| closed fun xs =>
    bindE (xs.tl.tl.hd.app .nil) fun h1 v => termOf (xs.tl.hd.up h1) fun r =>
    bindE (variant T (Ty.result (argOf args 0) (argOf args 1)) 1 (.one r)) fun h2 err =>
    ofG (chooseT ((xs.hd.term rfl : TmIn _ .bool).lift (by le_chain)) (v.1.up h2, v.2.lift h2) err)
  | .bagSize, _, args, _ => .ok <| closed fun xs => onBag T (argOf args 0) (xs.hd.term rfl) fun _ _ S => one (G.sizeT S)
  | .bagFilter, _, args, _ => .ok <| closed (bagOver T (argOf args 0) .bool (.bag (argOf args 0)) fun dt _ S qs => keptT (L.dtOf (.bag (argOf args 0))) dt S qs)
  | .bagCount, _, args, _ => .ok <| closed (bagOver T (argOf args 0) .bool .int fun _ _ S qs => G.countT S qs)
  | .bagSum, _, args, _ => .ok <| closed (bagOver T (argOf args 0) .int .int fun _ _ S qs => G.sumSlotT S qs)
  | .bagAny, _, args, _ => .ok <| closed (bagOver T (argOf args 0) .bool .bool fun _ _ S qs => G.anySlotT S qs)
  | .bagAll, _, args, _ => .ok <| closed (bagOver T (argOf args 0) .bool .bool fun _ _ S qs => G.allSlotT S qs)
  | .bagMap, _, args, _ => .ok <| closed fun xs => onBag T (argOf args 0) (xs.hd.term rfl) fun h _ S =>
    mapOver T rfl (xs.tl.hd.up h) S (.bag (argOf args 1)) [argOf args 1] (fun _ q => (q, ())) fun _ hq => ⟨hq, trivial⟩
  | .bagInsert, _, args, _ => .ok <| closed fun xs => termOf xs.tl.hd fun x => bindE (ofG (G.lit true)) fun h1 tr =>
    onBag T (argOf args 0) ((xs.hd.up h1).term rfl) fun h2 dt S =>
    ofG ((G.insertSlots (ss := [L.sort (argOf args 0)]) ⟨(x.tm, ()), show _ ∧ True from ⟨x.valid.le (by le_chain), trivial⟩⟩ (tr.lift h2) S.val S.valid).bind fun _ r =>
      (G.slotsTerm (L.dtOf (.bag (argOf args 0))) dt r.1).bind fun h4 b => (G.not (r.2.lift h4)).bind fun h5 c =>
      .pure (.ofTerm rfl (b.lift h5), c))
  | .bagContains, _, args, _ => .ok <| closed fun xs => bindE (G.eqFn L T (argOf args 0)) fun h1 eq =>
    termOf (xs.tl.hd.up h1) fun x => onBag T (argOf args 0) ((xs.hd.up h1).term rfl) fun h2 _ S =>
    one ((G.hitQs (eq.lift h2) (x.lift h2) S).bind fun h3 qs => G.anySlotT (S.lift h3) qs)
  | .bagMinBy, _, args, _ => .ok <| closed fun xs => pickCode T (fun k k' => lt k k') (argOf args 0) (xs.hd.term rfl) xs.tl.hd
  | .bagMaxBy, _, args, _ => .ok <| closed fun xs => pickCode T (fun k k' => lt k' k) (argOf args 0) (xs.hd.term rfl) xs.tl.hd
  | .tableNew, _, args, _ => .ok <| closed fun _ => look (collD L T (.table (argOf args 0) (argOf args 1)) [argOf args 0, argOf args 1])
    fun (_, n, dt) _ => bindE (G.emptySlots L T [argOf args 0, argOf args 1] n) fun _ S =>
      one (G.slotsTerm (L.dtOf (.table (argOf args 0) (argOf args 1))) dt S)
  | .tableSize, _, args, _ => .ok <| closed fun xs => onTable T (argOf args 0) (argOf args 1) (xs.hd.term rfl) fun _ _ S => one (G.sizeT S)
  | .tableFilter, _, args, _ => .ok <| closed (tableOver T (argOf args 0) (argOf args 1) .bool (.table (argOf args 0) (argOf args 1)) fun dt _ S qs => keptT (L.dtOf (.table (argOf args 0) (argOf args 1))) dt S qs)
  | .tableCount, _, args, _ => .ok <| closed (tableOver T (argOf args 0) (argOf args 1) .bool .int fun _ _ S qs => G.countT S qs)
  | .tableAny, _, args, _ => .ok <| closed (tableOver T (argOf args 0) (argOf args 1) .bool .bool fun _ _ S qs => G.anySlotT S qs)
  | .tableAll, _, args, _ => .ok <| closed (tableOver T (argOf args 0) (argOf args 1) .bool .bool fun _ _ S qs => G.allSlotT S qs)
  | .tableMap, _, args, _ => .ok <| closed fun xs => onTable T (argOf args 0) (argOf args 1) (xs.hd.term rfl) fun h _ S =>
    mapOver T rfl (xs.tl.hd.up h) S (.table (argOf args 0) (argOf args 2)) [argOf args 0, argOf args 2]
      (fun (x, _) q => (x, q, ())) fun hx hq => ⟨hx.1, hq, trivial⟩
  | .tableKeys, _, args, _ => .ok <| closed fun xs => onTable T (argOf args 0) (argOf args 1) (xs.hd.term rfl) fun _ _ S =>
    viewOver T S (.bag (argOf args 0)) [argOf args 0] (fun (x, _) => (x, ())) fun hx => ⟨hx.1, trivial⟩
  | .tableValues, _, args, _ => .ok <| closed fun xs => onTable T (argOf args 0) (argOf args 1) (xs.hd.term rfl) fun _ _ S =>
    viewOver T S (.bag (argOf args 1)) [argOf args 1] (fun (_, y, _) => (y, ())) fun hx => ⟨hx.2.1, trivial⟩
  | .tableRemove, _, args, _ => .ok <| closed fun xs => look (collD L T (.table (argOf args 0) (argOf args 1)) [argOf args 0, argOf args 1])
    fun _ _ => bindE (G.eqFn L T (argOf args 0)) fun h1 eq => termOf (xs.tl.hd.up h1) fun k =>
    onTable T (argOf args 0) (argOf args 1) ((xs.hd.up h1).term rfl) fun h2 dt S =>
    one ((G.keepQs (eq.lift h2) (k.lift h2) S).bind fun h3 qs => (G.filterSlots S.val qs.val (S.valid.le h3) qs.valid).bind fun _ S' =>
      G.slotsTerm (L.dtOf (.table (argOf args 0) (argOf args 1))) dt S')
  | .tableInsert, _, args, _ => .ok <| closed fun xs => look (collD L T (.table (argOf args 0) (argOf args 1)) [argOf args 0, argOf args 1])
    fun _ _ => bindE (G.eqFn L T (argOf args 0)) fun h1 eq => termOf (xs.tl.hd.up h1) fun k => termOf (xs.tl.tl.hd.up h1) fun v =>
    onTable T (argOf args 0) (argOf args 1) ((xs.hd.up h1).term rfl) fun h2 dt S =>
    ofG ((G.putSlots (eq.lift h2) S (k.lift h2) (v.lift h2)).bind fun _ r =>
      (G.slotsTerm (L.dtOf (.table (argOf args 0) (argOf args 1))) dt r.1).bind fun h4 x => .pure (.ofTerm rfl x, r.2.lift h4))
  | .bagFromList, _, args, _ => .ok <| closed fun xs => look (collD L T (.list (argOf args 0)) [argOf args 0]) fun (_, n, dt) _ =>
    bindE (ofG (G.slotsOf (L.dtOf (.list (argOf args 0))) dt n [L.sort (argOf args 0)] (xs.hd.term rfl))) fun _ S =>
    bindE (G.collOf L T (.bag (argOf args 0)) [argOf args 0] S) fun _ x => .pure (.ok (.ofTerm rfl x.1, x.2))
  | .tableFromList, _, args, _ => .ok <| closed fun xs =>
    look (collD L T (.table (argOf args 0) (argOf args 1)) [argOf args 0, argOf args 1]) fun (d, n, dt) _ =>
    look (collD L T (.list (.tuple [argOf args 0, argOf args 1])) [.tuple [argOf args 0, argOf args 1]]) fun (_, nl, dtl) _ =>
    bindE (G.eqFn L T (argOf args 0)) fun h1 eq => look (tupleD L T [argOf args 0, argOf args 1]) fun dp _ =>
    bindE (G.emptySlots L T [argOf args 0, argOf args 1] n) fun h2 S0 =>
    ofG ((G.slotsOf (L.dtOf (.list (.tuple [argOf args 0, argOf args 1]))) dtl nl [.dt dp] ((xs.hd.up (by le_chain)).term rfl)).bind fun h3 P =>
      (G.putFrom d dt dp (eq.lift (by le_chain)) (S0.lift h3) P.val P.valid).bind fun _ r =>
      (G.slotsTerm (L.dtOf (.table (argOf args 0) (argOf args 1))) dt r.1).bind fun h5 x => .pure (.ofTerm rfl x, r.2.lift h5))
  | .tableGet, _, args, _ => .ok <| closed fun xs => termOf xs.tl.hd fun k =>
    bindE (G.lookupCode L T (argOf args 0) (argOf args 1) (xs.hd.term rfl) k) fun _ r =>
    bindE (variant T (Ty.result (argOf args 1) Ty.nil) 0 (.one r.2)) fun h2 ok => bindE (variant (L := L) T Ty.nil 0 .nil) fun h3 nil =>
    bindE (variant T (Ty.result (argOf args 1) Ty.nil) 1 (.one nil)) fun h4 err =>
    one (ite (r.1.lift (by le_chain)) (ok.lift (by le_chain)) err)
  | .tableLookup, _, args, _ => .ok <| closed fun xs => termOf xs.tl.hd fun k =>
    bindE (G.lookupCode L T (argOf args 0) (argOf args 1) (xs.hd.term rfl) k) fun h1 r =>
    needs ((argOf args 1).termCoded = true) (.unencodable (.function (argOf args 1))) fun hv =>
    bindE ((xs.tl.tl.tl.hd.up h1).app (.cons (.ofTerm hv r.2) .nil)) fun h2 v => termOf (xs.tl.tl.hd.up (by le_chain)) fun rej =>
    bindE (variant T (Ty.result (argOf args 2) (argOf args 3)) 1 (.one rej)) fun h3 err =>
    ofG (chooseT (r.1.lift (by le_chain)) (v.1.up h3, v.2.lift h3) err)
  | .fresh, _, _, _ => .ok <| closed fun xs => bindE (variant T .id 0 (.cons (xs.hd.term rfl) (.one (xs.tl.hd.term rfl)))) fun _ x =>
    one (.pure x)
  | .outsideId, _, _, _ => .ok <| closed fun xs => bindE (variant T .id 1 (.one (xs.hd.term rfl))) fun _ x => one (.pure x)
  | .externalCommand, n, _, _ | .command, n, _, _ | .ownCommand, n, _, _ | .query, n, _, _ | .ownQuery, n, _, _ =>
    .ok <| closed fun _ => always (.pure ⟨n, trivial⟩)
  | .externalQuery, n, _, _ => .ok <| closed fun xs => always (.pure ⟨(n, xs.hd.val), xs.hd.valid⟩)
  | .outside, _, _, _ => .ok <| closed fun _ => always (.pure ⟨(⟨"", ""⟩ : HandleName), trivial⟩)
  | .rule, _, _, _ => .ok <| closed fun _ => one (G.lit true)
  | .requestExternalCommand, _, args, h => .ok <| closed fun xs => termOf xs.tl.hd fun x =>
    let f : ClosureCode T (.fn [Ty.result (argOf args 2) (argOf args 3)] (.list (argOf args 0))) := xs.tl.tl.hd.val
    bindE (externalT ⟨xs.hd.val, argOf args 1, argOf args 2, some (argOf args 3), .command, f.site.1, f.site.2, plainArg h rfl 1⟩ x .nil
      ⟨f.env, xs.tl.tl.hd.valid⟩) fun _ x => one (.pure x)
  | .requestExternalQuery, _, args, h => .ok <| closed fun xs => termOf xs.tl.hd fun x =>
    let g : ClosureCode T (.fn [argOf args 1, argOf args 2] .bool) := xs.hd.val.2
    let f : ClosureCode T (.fn [argOf args 2] (.list (argOf args 0))) := xs.tl.tl.hd.val
    bindE (externalT ⟨xs.hd.val.1, argOf args 1, argOf args 2, none, .query g.site, f.site.1, f.site.2, plainArg h rfl 1⟩ x
      ⟨g.env, xs.hd.valid⟩ ⟨f.env, xs.tl.tl.hd.valid⟩) fun _ x => one (.pure x)
  | .requestCommand, _, args, h => .ok <| closed fun xs => termOf xs.tl.hd fun x =>
    let f : ClosureCode T (.fn [Ty.result Ty.nil (argOf args 3)] (.list (argOf args 1))) := xs.tl.tl.hd.val
    bindE (ownT (.command xs.hd.val (argOf args 2) (argOf args 3) f.site (Prim.comparableOf h rfl)) x
      ⟨f.env, xs.tl.tl.hd.valid⟩) fun _ x => one (.pure x)
  | .requestQuery, _, args, h => .ok <| closed fun xs => termOf xs.tl.hd fun x =>
    let f : ClosureCode T (.fn [argOf args 3] (.list (argOf args 1))) := xs.tl.tl.hd.val
    bindE (ownT (.query xs.hd.val (argOf args 2) (argOf args 3) f.site (Prim.comparableOf h rfl)) x
      ⟨f.env, xs.tl.tl.hd.valid⟩) fun _ x => one (.pure x)
  | p@.spec, _, _, _ | p@.service, _, _, _ | p@.anyService, _, _, _ | p@.machine, _, _, _ | p@.timers, _, _, _
  | p@.noTimers, _, _, _ | p@.lateByAtMost, _, _, _ | p@.unbounded, _, _, _ | p@.reaction, _, _, _ | p@.external, _, _, _
  | p@.topic, _, _, _ | p@.declareCommand, _, _, _ | p@.declareQuery, _, _, _ | p@.declareOwnCommand, _, _, _
  | p@.declareOwnQuery, _, _, _ | p@.declareTopic, _, _, _
  | p@.declareExternalCommand, _, _, _ | p@.declareExternalQuery, _, _, _ | p@.subscribe, _, _, _ | p@.model, _, _, _
  | p@.scope, _, _, _ | p@.explore, _, _, _ | p@.search, _, _, _ | p@.values, _, _, _ | p@.valuesFor, _, _, _ | p@.commandInput, _, _, _ | p@.queryInput, _, _, _ | p@.topicInput, _, _, _
  | p@.externalCommandInput, _, _, _ | p@.externalQueryInput, _, _, _ | p@.budgets, _, _, _
  | p@.bounds, _, _, _ | p@.bound, _, _, _ | p@.instancesBound, _, _, _ | p@.deadline, _, _, _
    => .error (EncodeGap.unencodable (.builtin p.sig.name))
end Tazuna.Smt
