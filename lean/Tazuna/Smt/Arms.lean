import Tazuna.Smt.Known

namespace Tazuna.Smt

/-! A handler matches on its last argument's constructor: `apply`, a reaction's `react` and a machine's `on` on the
event. Called at a constructor the step builds, only that constructor's arm can be taken: the body read at the
constructor, folded (`Term.substC`), is one function per constructor, and a call at a known constructor calls its arm
(lambda lifting of match arms after partial evaluation; GHC's case-of-known-constructor at the call). Each handler's arms
are built once, with the equation that defines each (`Term.Arms.ok`). -/

namespace Term

abbrev SubstCache := SharedMap (Σ s, Term s)

mutual
/-- `t` read at the arguments `as`, folded where an operand is known: a tester or selector of a constructor, a branch
on a literal, a connective with a literal. A shared part is read once (the cache) and stays shared. -/
def substC {s : SmtSort} : Term s → List (Σ s, Term s) → SubstCache → Term s × SubstCache
  | .shared h t, as, c =>
    match c.find? h t with
    | some r => if hs : r.1 = s then (hs ▸ r.2, c) else substC t as c
    | none => let (r, c) := substC t as c; let r := r.share; (r, c.add h t ⟨_, r⟩)
  | .param i, as, c => (paramAt as i, c)
  | .var n, _, c => (.var n, c)
  | .int n, _, c => (.int n, c)
  | .str x, _, c => (.str x, c)
  | .bool b, _, c => (.bool b, c)
  | .not a, as, c => let (a, c) := substC a as c; (notK a, c)
  | .len a, as, c => let (a, c) := substC a as c; (.len a, c)
  | .and a b, as, c => let (a, c) := substC a as c; let (b, c) := substC b as c; (andK a b, c)
  | .or a b, as, c => let (a, c) := substC a as c; let (b, c) := substC b as c; (orK a b, c)
  | .eq a b, as, c => let (a, c) := substC a as c; let (b, c) := substC b as c; (.eq a b, c)
  | .lt a b, as, c => let (a, c) := substC a as c; let (b, c) := substC b as c; (.lt a b, c)
  | .le a b, as, c => let (a, c) := substC a as c; let (b, c) := substC b as c; (.le a b, c)
  | .add a b, as, c => let (a, c) := substC a as c; let (b, c) := substC b as c; (.add a b, c)
  | .sub a b, as, c => let (a, c) := substC a as c; let (b, c) := substC b as c; (.sub a b, c)
  | .mul a b, as, c => let (a, c) := substC a as c; let (b, c) := substC b as c; (.mul a b, c)
  | .div a b, as, c => let (a, c) := substC a as c; let (b, c) := substC b as c; (.div a b, c)
  | .mod a b, as, c => let (a, c) := substC a as c; let (b, c) := substC b as c; (.mod a b, c)
  | .cat a b, as, c => let (a, c) := substC a as c; let (b, c) := substC b as c; (.cat a b, c)
  | .slt a b, as, c => let (a, c) := substC a as c; let (b, c) := substC b as c; (.slt a b, c)
  | .ite x a b, as, c =>
    let (x, c) := substC x as c
    match x with
    | .bool true => substC a as c
    | .bool false => substC b as c
    | x => let (a, c) := substC a as c; let (b, c) := substC b as c; (.ite x a b, c)
  | .ctor d k fs, as, c => let (fs, c) := substsC fs as c; (.ctor d k fs, c)
  | .is d k a, as, c => let (a, c) := substC a as c; (isK d k a, c)
  | .sel d k j a, as, c => let (a, c) := substC a as c; (selF d k j a, c)
  | .app f xs, as, c => let (xs, c) := IntArgs.substC xs as c; (.app f xs, c)
  | .call b xs, as, c => let (xs, c) := substsC xs as c; (.call b xs, c)
def substsC : List (Σ s, Term s) → List (Σ s, Term s) → SubstCache → List (Σ s, Term s) × SubstCache
  | [], _, c => ([], c)
  | ⟨_, t⟩ :: ts, as, c => let (t, c) := substC t as c; let (ts, c) := substsC ts as c; (⟨_, t⟩ :: ts, c)
def _root_.Tazuna.Smt.IntArgs.substC {n : Nat} : IntArgs n → List (Σ s, Term s) → SubstCache → IntArgs n × SubstCache
  | .nil, _, c => (.nil, c)
  | .cons t ts, as, c => let (t, c) := substC t as c; let (ts, c) := IntArgs.substC ts as c; (.cons t ts, c)
end

variable {M : SolverModel}

/-- The cache's entries: each shared term with its reading at `as`, of its sort and the same value in every model. -/
def SubstOk (as : List (Σ s, Term s)) (c : SubstCache) : Prop :=
  SharedMap.Ok (fun t r => r.1 = t.1 ∧ ∀ M, r.2.denote M = t.2.denote (M.at (Term.denotes M as))) c

theorem substOk_empty (as : List (Σ s, Term s)) : SubstOk as {} := SharedMap.ok_empty

mutual
theorem substC_ok {s : SmtSort} : (t : Term s) → (as : List (Σ s, Term s)) → (c : SubstCache) → SubstOk as c →
    (∀ M, (substC t as c).1.denote M = t.denote (M.at (Term.denotes M as))) ∧ SubstOk as (substC t as c).2
  | .shared h t, as, c, hc => by
    simp only [substC]
    split
    · rename_i r hf
      obtain ⟨hs, hr⟩ := SharedMap.find?_ok hc hf
      split
      · rename_i hs'
        refine ⟨fun M => ?_, hc⟩
        have := hr M
        revert this; obtain ⟨rs, rt⟩ := r; simp only at hs' ⊢; subst hs'; intro this
        simpa [Term.denote] using this
      · exact absurd hs (by assumption)
    · have ih := substC_ok t as c hc
      refine ⟨fun M => by simp [Term.denote, ih.1 M], ?_⟩
      exact SharedMap.add_ok ih.2 h ⟨rfl, fun M => by simp [ih.1 M]⟩
  | .param i, as, c, hc => ⟨fun M => denote_paramAt M as i, hc⟩
  | .var _, _, c, hc | .int _, _, c, hc | .str _, _, c, hc | .bool _, _, c, hc => ⟨fun _ => rfl, hc⟩
  | .not a, as, c, hc | .len a, as, c, hc => by
    have ih := substC_ok a as c hc
    exact ⟨fun M => by simp [substC, Term.denote, ih.1 M], ih.2⟩
  | .is d k a, as, c, hc => by
    have ih := substC_ok a as c hc
    exact ⟨fun M => by simp only [substC, denote_isK]; simp only [Term.denote, ih.1 M], ih.2⟩
  | .sel d k j a, as, c, hc => by
    have ih := substC_ok a as c hc
    exact ⟨fun M => by simp only [substC, denote_selF]; simp only [Term.denote, ih.1 M]; rfl, ih.2⟩
  | .and a b, as, c, hc | .or a b, as, c, hc | .eq a b, as, c, hc | .lt a b, as, c, hc | .le a b, as, c, hc
  | .add a b, as, c, hc | .sub a b, as, c, hc | .mul a b, as, c, hc | .div a b, as, c, hc | .mod a b, as, c, hc
  | .cat a b, as, c, hc | .slt a b, as, c, hc => by
    have ha := substC_ok a as c hc
    have hb := substC_ok b as _ ha.2
    exact ⟨fun M => by simp [substC, Term.denote, ha.1 M, hb.1 M] <;> rfl, hb.2⟩
  | .ite x a b, as, c, hc => by
    have hx := substC_ok x as c hc
    simp only [substC]
    generalize hX : substC x as c = X at hx
    obtain ⟨x', c'⟩ := X
    simp only at hx ⊢
    split
    · have ha := substC_ok a as c' hx.2
      refine ⟨fun M => ?_, ha.2⟩
      have := hx.1 M; simp only [Term.denote] at this
      show _ = (if _ then _ else _); rw [← this]; exact ha.1 M
    · have hb := substC_ok b as c' hx.2
      refine ⟨fun M => ?_, hb.2⟩
      have := hx.1 M; simp only [Term.denote] at this
      show _ = (if _ then _ else _); rw [← this]; exact hb.1 M
    · have ha := substC_ok a as c' hx.2
      have hb := substC_ok b as _ ha.2
      exact ⟨fun M => by simp [Term.denote, ha.1 M, hb.1 M, hx.1 M], hb.2⟩
  | .ctor d k fs, as, c, hc => by
    have h := substsC_ok fs as c hc
    exact ⟨fun M => by simp only [substC, Term.denote, h.1 M], h.2⟩
  | .app f xs, as, c, hc => by
    have h := IntArgs.substC_ok xs as c hc
    exact ⟨fun M => by simp only [substC, Term.denote, h.1 M]; rfl, h.2⟩
  | .call b xs, as, c, hc => by
    have h := substsC_ok xs as c hc
    exact ⟨fun M => by simp only [substC, Term.denote, h.1 M]; rfl, h.2⟩
theorem substsC_ok : (ts : List (Σ s, Term s)) → (as : List (Σ s, Term s)) → (c : SubstCache) → SubstOk as c →
    (∀ M, Term.denotes M (substsC ts as c).1 = Term.denotes (M.at (Term.denotes M as)) ts) ∧ SubstOk as (substsC ts as c).2
  | [], _, c, hc => ⟨fun _ => rfl, hc⟩
  | ⟨_, t⟩ :: ts, as, c, hc => by
    have ht := substC_ok t as c hc
    have hs := substsC_ok ts as _ ht.2
    exact ⟨fun M => by simp only [substsC, Term.denotes, ht.1 M, hs.1 M], hs.2⟩
theorem _root_.Tazuna.Smt.IntArgs.substC_ok {n : Nat} : (ts : IntArgs n) → (as : List (Σ s, Term s)) → (c : SubstCache) →
    SubstOk as c →
    (∀ M, (IntArgs.substC ts as c).1.denotes M = ts.denotes (M.at (Term.denotes M as))) ∧ SubstOk as (IntArgs.substC ts as c).2
  | .nil, _, c, hc => ⟨fun _ => rfl, hc⟩
  | .cons t ts, as, c, hc => by
    have ht := substC_ok t as c hc
    have hs := IntArgs.substC_ok ts as _ ht.2
    exact ⟨fun M => by simp only [IntArgs.substC, IntArgs.denotes, ht.1 M, hs.1 M], hs.2⟩
end

def paramsFrom : List SmtSort → Nat → List (Σ s, Term s)
  | [], _ => []
  | s :: ss, i => ⟨s, .param i⟩ :: paramsFrom ss (i + 1)

theorem denotes_paramsFrom (M : SolverModel) (pre : List Val) : (ss : List SmtSort) → (vs : List Val) →
    vs.length = ss.length → (post : List Val) →
    Term.denotes (M.at (pre ++ vs ++ post)) (paramsFrom ss pre.length) = vs
  | [], [], _, _ => rfl
  | s :: ss, v :: vs, h, post => by
    simp only [paramsFrom, Term.denotes, Term.denote]
    have := denotes_paramsFrom M (pre ++ [v]) ss vs (by simpa using h) post
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at this
    simp only [List.append_assoc, List.cons_append] at this ⊢
    rw [this]
    simp [SolverModel.at]

/-- The arm of `body`, a function of parameters of the sorts `pre` then a value of datatype `e`, at constructor `k`
whose fields have the sorts `fs`: the body read at the parameters before and at `k` built from the fields' parameters
after them, folded (`substC`). -/
def armOf {s : SmtSort} (body : Term s) (pre : List SmtSort) (e k : Nat) (fs : List SmtSort) : Term s :=
  (substC body (paramsFrom pre 0 ++ [⟨.dt e, .ctor e k (paramsFrom fs pre.length)⟩]) {}).1

/-- A call of `k`'s arm at the arguments before and `k`'s fields is the body's call at them and `k` built from the
fields. -/
theorem armOf_call (M : SolverModel) {s : SmtSort} (body : Term s) (pre : List (Σ s, Term s)) (e k : Nat)
    (xs : List (Σ s, Term s)) :
    (Term.call (armOf body (pre.map (·.1)) e k (xs.map (·.1))) (pre ++ xs)).denote M =
      (Term.call body (pre ++ [⟨.dt e, .ctor e k xs⟩])).denote M := by
  simp only [Term.denote, armOf]
  rw [(substC_ok body _ {} (substOk_empty _)).1]
  congr 1
  have hd : Term.denotes M (pre ++ xs) = Term.denotes M pre ++ Term.denotes M xs := by
    simp [Term.denotes_eq_map]
  have hl : (Term.denotes M pre).length = (pre.map (·.1)).length := by simp [Term.denotes_eq_map]
  have hp0 := denotes_paramsFrom M [] (pre.map (·.1)) (Term.denotes M pre) hl (Term.denotes M xs)
  have hp1 := denotes_paramsFrom M (Term.denotes M pre) (xs.map (·.1)) (Term.denotes M xs)
    (by simp [Term.denotes_eq_map]) []
  simp only [List.nil_append, List.length_nil, List.append_nil] at hp0 hp1
  rw [hd]
  have e2 : Term.denotes (M.at (Term.denotes M pre ++ Term.denotes M xs))
      (paramsFrom (pre.map (·.1)) 0 ++ [⟨SmtSort.dt e, Term.ctor e k (paramsFrom (xs.map (·.1)) (pre.map (·.1)).length)⟩]) =
      Term.denotes M pre ++ [.ctor e k (Term.denotes M xs)] := by
    rw [Term.denotes_eq_map, List.map_append, ← Term.denotes_eq_map, hp0]
    simp only [List.map_cons, List.map_nil, List.length_map]
    congr 2
    simp only [Term.denote]
    rw [show pre.length = (Term.denotes M pre).length by simp [Term.denotes_eq_map], hp1]
  rw [e2]
  simp [SolverModel.at, Term.denotes_eq_map, Term.denote]

/-- Arms of `body` (a function of parameters of the sorts `pre` then a value of datatype `e`): the `k`-th, with its
fields' sorts, is `armOf` at them (`ok`). -/
structure Arms {s : SmtSort} (body : Term s) (pre : List SmtSort) (e : Nat) where
  arms : Array (List SmtSort × Term s)
  ok : ∀ k p, arms[k]? = some p → p.2 = armOf body pre e k p.1

/-- The arm at each constructor of `ctors`, the constructors' field sorts. -/
def Arms.of {s : SmtSort} (body : Term s) (pre : List SmtSort) (e : Nat) (ctors : List (List SmtSort)) :
    Arms body pre e :=
  ⟨(ctors.mapIdx fun k fs => (fs, armOf body pre e k fs)).toArray, fun k p h => by
    simp only [List.getElem?_toArray, List.getElem?_mapIdx, Option.map_eq_some_iff] at h
    obtain ⟨fs, -, rfl⟩ := h
    rfl⟩

/-- The arm of constructor `k` at the fields `xs`, where they have the arm's sorts: a constructor term carries no
sorts of its fields, so they are compared here. -/
def Arms.find? {s : SmtSort} {body : Term s} {pre : List SmtSort} {e : Nat} (A : Arms body pre e) (k : Nat)
    (xs : List (Σ s, Term s)) : Option (Term s) :=
  match A.arms[k]? with
  | some (fs, b) => if fs = xs.map (·.1) then some b else none
  | none => none

theorem Arms.find?_eq {s : SmtSort} {body : Term s} {pre : List SmtSort} {e : Nat} (A : Arms body pre e)
    {k : Nat} {xs : List (Σ s, Term s)} {b : Term s} (h : A.find? k xs = some b) :
    b = armOf body pre e k (xs.map (·.1)) := by
  unfold Arms.find? at h
  split at h
  · rename_i fs b' hk
    split at h
    · rename_i hfs; cases h; subst hfs; exact A.ok k _ hk
    · cases h
  · cases h

/-- `body` called at the arguments `as` and the value `t`: each constructor `t` builds calls its arm, through `t`'s
branches; any other value calls the body. -/
def Arms.call {s : SmtSort} {body : Term s} {pre : List SmtSort} {e : Nat} (A : Arms body pre e)
    (as : List (Σ s, Term s)) : Term (.dt e) → Term s
  | .ite c a b => .ite c (A.call as a) (A.call as b)
  | .shared h t => if t.isOpen then A.call as t else .call body (as ++ [⟨_, .shared h t⟩])
  | .ctor _ k xs =>
    match A.find? k xs with
    | some b => leafCall b (as ++ xs)
    | none => .call body (as ++ [⟨_, .ctor e k xs⟩])
  | t => .call body (as ++ [⟨_, t⟩])

theorem Arms.call_denote (M : SolverModel) {s : SmtSort} {body : Term s} {pre : List SmtSort} {e : Nat}
    (A : Arms body pre e) {as : List (Σ s, Term s)} (hpre : as.map (·.1) = pre) : (t : Term (.dt e)) →
    (A.call as t).denote M = (Term.call body (as ++ [⟨_, t⟩])).denote M
  | .ite c a b => by
    simp only [Arms.call, Term.denote, Arms.call_denote M A hpre a, Arms.call_denote M A hpre b]
    split <;> rename_i hc <;> simp [Term.denotes_eq_map, Term.denote, hc]
  | .shared h t => by
    simp only [Arms.call]
    split
    · rw [Arms.call_denote M A hpre t]; simp [Term.denotes_eq_map, Term.denote]
    · rfl
  | .ctor _ k xs => by
    simp only [Arms.call]
    split
    · rename_i b hb
      rw [A.find?_eq hb, denote_leafCall, ← hpre]
      exact armOf_call M body as e k xs
    · rfl
  | .var _ | .sel .. | .param _ | .call .. => by simp only [Arms.call]

/-- Whether `t` builds a constructor in some branch: where an arm can stand for the body. -/
def knownCtor {d : Nat} : Term (.dt d) → Bool
  | .ctor .. => true
  | .ite _ a b => a.knownCtor || b.knownCtor
  | .shared _ t => t.isOpen && t.knownCtor
  | _ => false

/-- `body` called at the arguments `as` and the value `t`: `Arms.call` where `t` builds a constructor, else the one call. -/
def Arms.dispatch {s : SmtSort} {body : Term s} {pre : List SmtSort} {e : Nat} (A : Arms body pre e)
    (as : List (Σ s, Term s)) (t : Term (.dt e)) : Term s :=
  if t.knownCtor then A.call as t else .call body (as ++ [⟨_, t⟩])

theorem Arms.dispatch_denote (M : SolverModel) {s : SmtSort} {body : Term s} {pre : List SmtSort} {e : Nat}
    (A : Arms body pre e) {as : List (Σ s, Term s)} (hpre : as.map (·.1) = pre) (t : Term (.dt e)) :
    (A.dispatch as t).denote M = (Term.call body (as ++ [⟨_, t⟩])).denote M := by
  unfold Arms.dispatch; split
  · exact A.call_denote M hpre t
  · rfl

def lastOf {e : Nat} : (pre : List SmtSort) → (args : List (Σ s, Term s)) → args.map (·.1) = pre ++ [.dt e] →
    List (Σ s, Term s) × Term (.dt e)
  | [], [⟨_, t⟩], h => ([], (List.cons.inj h).1 ▸ t)
  | _ :: pre, x :: xs, h => let (as, t) := lastOf pre xs (List.cons.inj h).2; (x :: as, t)
  | [], [], h | _ :: _, [], h => absurd h (by simp)
  | [], _ :: _ :: _, h => absurd h (by simp)

theorem lastOf_eq {e : Nat} : (pre : List SmtSort) → (args : List (Σ s, Term s)) → (h : args.map (·.1) = pre ++ [.dt e]) →
    args = (lastOf pre args h).1 ++ [⟨_, (lastOf pre args h).2⟩] ∧ (lastOf pre args h).1.map (·.1) = pre
  | [], [⟨s, t⟩], h => by
    obtain rfl : s = .dt e := (List.cons.inj h).1
    exact ⟨rfl, rfl⟩
  | _ :: pre, x :: xs, h => by
    obtain ⟨h1, h2⟩ := lastOf_eq pre xs (List.cons.inj h).2
    exact ⟨by conv => lhs; rw [h1]
              rfl, by simp only [lastOf, List.map_cons, h2, (List.cons.inj h).1]⟩
  | [], [], h | _ :: _, [], h => absurd h (by simp)
  | [], _ :: _ :: _, h => absurd h (by simp)

/-- Arms of a handler's result and application condition, a function of parameters of the sorts `ss`: the last one
of datatype `e`, after those of the sorts `pre`. -/
structure LastArms {s : SmtSort} (ss : List SmtSort) (out : Term s) (fits : Term .bool) where
  pre : List SmtSort
  e : Nat
  sorts : ss = pre ++ [.dt e]
  out : Arms out pre e
  fits : Arms fits pre e

/-- `out` called at `args` through the arms where the last argument builds a constructor. -/
def LastArms.callOut {s : SmtSort} {ss : List SmtSort} {out : Term s} {fits : Term .bool} (A : LastArms ss out fits)
    (args : List (Σ s, Term s)) (h : args.map (·.1) = ss) : Term s :=
  let (as, t) := lastOf A.pre args (h.trans A.sorts)
  A.out.dispatch as t

/-- `fits` called at `args` likewise; a constant stays a constant. -/
def LastArms.callFits {s : SmtSort} {ss : List SmtSort} {out : Term s} {fits : Term .bool} (A : LastArms ss out fits)
    (args : List (Σ s, Term s)) (h : args.map (·.1) = ss) : Term .bool :=
  match fits with
  | .bool b => .bool b
  | _ => let (as, t) := lastOf A.pre args (h.trans A.sorts); A.fits.dispatch as t

theorem LastArms.callOut_denote (M : SolverModel) {s : SmtSort} {ss : List SmtSort} {out : Term s} {fits : Term .bool}
    (A : LastArms ss out fits) (args : List (Σ s, Term s)) (h : args.map (·.1) = ss) :
    (A.callOut args h).denote M = (Term.call out args).denote M := by
  obtain ⟨h1, h2⟩ := lastOf_eq A.pre args (h.trans A.sorts)
  unfold LastArms.callOut
  rw [A.out.dispatch_denote M h2, ← h1]

theorem LastArms.callFits_denote (M : SolverModel) {s : SmtSort} {ss : List SmtSort} {out : Term s} {fits : Term .bool}
    (A : LastArms ss out fits) (args : List (Σ s, Term s)) (h : args.map (·.1) = ss) :
    (A.callFits args h).denote M = (Term.call fits args).denote M := by
  obtain ⟨h1, h2⟩ := lastOf_eq A.pre args (h.trans A.sorts)
  unfold LastArms.callFits
  split
  · rfl
  · rw [A.fits.dispatch_denote M h2, ← h1]

end Term

end Tazuna.Smt
