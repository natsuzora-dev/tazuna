import Tazuna.Smt.EventMachines
import Tazuna.Semantics.PendingInv

/-! Writing an effect into the pending table. An effect value is coded by its kind's variant of the effect datatype
(`EffRel`); a pending request by its shape's variant of the pending entry (`PendingShape`). The shape of a request a
requester starts is fixed by the requester and the effect's kind: the kind names the request's types and the site ids of its
`on_answer` and `ensures`, and the external that lists the request (`RequestV.ownerIn`) depends only on the types. So
the encoder maps each kind to its shape statically (`shapeFor`), and the entry's fields are the effect variant's fields
with the requester's key in front (`entryT`). `entry_pending` proves the entry codes exactly the request the step writes,
because a closure that is a record of the program's unique sites is that site's record (`Fun.eq_siteFn`). -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {L : Layout}

mutual
/-- On data, `RelD` at a value is `RelV` at the value read at the structure level. -/
theorem relD_up : (t : Ty) → (h : t.isData = true) → (y : t.den0) → (v : Val) → RelD L t y v →
    RelV L t (Ty.up t h y) v
  | .int, _, _, _, hv | .str, _, _, _, hv | .point _, _, _, _, hv | .id, _, _, _, hv | .dsl .fresh _, _, _, _, hv | .span, _, _, _, hv
  | .bool, _, _, _, hv => hv
  | .adt i a vs, h, y, v, ⟨d, n, hf, hr⟩ => ⟨d, n, hf, relDAlts_up d i a 0 vs h y v hr⟩
  | .tuple ts, h, y, v, ⟨d, n, vals, hf, hv, hr⟩ => ⟨d, n, vals, hf, hv, relDs_up ts h y vals hr⟩
  | .bag t, h, xs, v, ⟨d, n, dt, sv, h1, h3, h4, h5, ys, hp, hh⟩ => by
    have ht : t.isData = true := by simpa [Ty.isData] using h
    rw [Ty.up_bag t h ht]
    exact ⟨d, n, dt, sv, h1, h3, h4, h5, ys.map (Ty.up t ht), hp.map _,
      forall2_map _ (fun y vs ⟨z, hz, hyz⟩ => ⟨z, hz, relD_up t ht _ z hyz⟩) hh⟩
  | .list t, h, xs, v, ⟨d, n, dt, sv, h1, h3, h4, h5, hh⟩ => by
    have ht : t.isData = true := by simpa [Ty.isData] using h
    rw [Ty.up_list t h ht]
    exact ⟨d, n, dt, sv, h1, h3, h4, h5,
      forall2_map _ (fun y vs ⟨z, hz, hyz⟩ => ⟨z, hz, relD_up t ht _ z hyz⟩) hh⟩
  | .table k w, h, x, v, ⟨d, n, dt, sv, h1, h3, h4, h5, ys, hp, hh⟩ => by
    have h' := h
    simp only [Ty.isData, Bool.and_eq_true] at h'
    have hk : k.isData = true := h'.1
    have hw : w.isData = true := h'.2
    let up : k.den0 × w.den0 → k.den × w.den := fun p => (Ty.up k hk p.1, Ty.up w hw p.2)
    refine ⟨d, n, dt, sv, h1, h3, h4, h5, ys.map up, ?_, ?_⟩
    · rw [Ty.up_table k w h hk hw]; exact hp.map _
    · exact forall2_map up (fun e vs ⟨zk, zv, hz, h1, h2⟩ =>
        ⟨zk, zv, hz, relD_up k hk _ zk h1, relD_up w hw _ zv h2⟩) hh
  | .fn .., _, _, _, hv | .param _, _, _, _, hv => hv.elim
  | .dsl .effect _, h, _, _, _ => by simp [Ty.isData] at h
  | .dsl .spec _, _, _, _, hv | .dsl .service _, _, _, _, hv | .dsl .command _, _, _, _, hv
  | .dsl .query _, _, _, _, hv | .dsl .machine _, _, _, _, hv | .dsl .reaction _, _, _, _, hv
  | .dsl .external _, _, _, _, hv | .dsl .externalCommand _, _, _, _, hv | .dsl .externalQuery _, _, _, _, hv
  | .dsl .source _, _, _, _, hv | .dsl .declared _, _, _, _, hv | .dsl .inputKind _, _, _, _, hv | .dsl .explore _, _, _, _, hv | .dsl .subscription _, _, _, _, hv
  | .dsl .model _, _, _, _, hv | .dsl .scope _, _, _, _, hv | .dsl .values _, _, _, _, hv | .dsl .bound _, _, _, _, hv | .dsl .collection _, _, _, _, hv | .dsl .response _, _, _, _, hv
  | .dsl .scenario _, _, _, _, hv | .dsl .step _, _, _, _, hv | .dsl .requester _, _, _, _, hv
  | .dsl .closure _, _, _, _, hv | .dsl .effectClosure _, _, _, _, hv => by simp [RelD, RelWith, RelDsl.base] at hv
theorem relDs_up : (ts : List Ty) → (h : (Ty.tuple ts).isData = true) → (y : (Ty.semsWith Dsl.base ts).1) →
    (vals : List Val) → RelDs L ts y vals → RelVs L ts (Ty.up (.tuple ts) h y) vals
  | [], _, _, _, hv => hv
  | t :: ts, h, y, vals, hv => by
    have h' := h
    simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true] at h'
    have ht : t.isData = true := h'.1
    have hts : (Ty.tuple ts).isData = true := by simpa [Ty.isData] using h'.2
    erw [Ty.up_tuple t ts h ht hts]
    obtain ⟨v, vs, e, h1, h2⟩ := hv
    exact ⟨v, vs, e, relD_up t ht y.1 v h1, relDs_up ts hts y.2 vs h2⟩
theorem relDAlts_up (d i : Nat) (a : List Ty) : (k : Nat) → (vs : List (List Ty)) → (h : (Ty.adt i a vs).isData = true) →
    (y : (Ty.semAltsWith Dsl.base vs).1) → (v : Val) → RelDAlts L d k vs y v →
    RelAlts L d k vs (Ty.up (.adt i a vs) h y) v
  | _, [], _, y, _, _ => nomatch y
  | k, fs :: vs, h, .inl x, v, hv => by
    have h' := h
    simp only [Ty.isData, Ty.isDatass, Bool.and_eq_true] at h'
    have hfs : (Ty.tuple fs).isData = true := by simpa [Ty.isData] using h'.1
    erw [Ty.up_inl i a fs vs h hfs x]
    obtain ⟨vals, e, hr⟩ := hv
    exact ⟨vals, e, relDs_up fs hfs x vals hr⟩
  | k, fs :: vs, h, .inr y, v, hv => by
    have h' := h
    simp only [Ty.isData, Ty.isDatass, Bool.and_eq_true] at h'
    have hvs : (Ty.adt i a vs).isData = true := by simpa [Ty.isData] using h'.2
    erw [Ty.up_inr i a fs vs h hvs y]
    exact relDAlts_up d i a (k + 1) vs hvs y v hv
end

end

theorem eq_of_same {a b : Ty} (h : (Ty.same a b).isSome = true) : a = b := by
  obtain ⟨⟨e⟩, -⟩ := Option.isSome_iff_exists.1 h; exact e

theorem eq_of_sames {a b : List Ty} (h : (Ty.sames a b).isSome = true) : a = b := by
  obtain ⟨⟨e⟩, -⟩ := Option.isSome_iff_exists.1 h; exact e

section
variable {e : Ty} {L : Layout}

/-- Whether a site is the one a kept function's code names. -/
def siteMatch {Γ : List Ty} {t : Ty} (s : DataSite Γ t) (k : SiteKey) : Bool :=
  s.site == k.site && (Ty.sames Γ k.Γ).isSome

/-- Whether two requester shapes are the same. -/
def requesterSame {ks ks' : List Ty} : RequesterShape ks → RequesterShape ks' → Bool
  | .machine n k, .machine n' k' => n == n' && (Ty.same k k').isSome
  | .reaction n, .reaction n' => n == n'
  | _, _ => false

theorem requesterSame_eq : {ks ks' : List Ty} → (a : RequesterShape ks) → (b : RequesterShape ks') → requesterSame a b = true →
    (⟨ks, a⟩ : (ks : List Ty) × RequesterShape ks) = ⟨ks', b⟩
  | _, _, .machine n k, .machine n' k', h => by
    simp only [requesterSame, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hk⟩ := h
    obtain rfl := eq_of_same hk
    rfl
  | _, _, .reaction n, .reaction n', h => by
    simp only [requesterSame, beq_iff_eq] at h
    subst h
    rfl
  | _, _, .machine _ _, .reaction _, h | _, _, .reaction _, .machine _ _, h => by simp [requesterSame] at h

/-- Whether a shape is the one a request of the effect kind `key` takes when the requester `snd` starts it and the
external `x` lists it. -/
def _root_.Tazuna.Ir.PendingShape.fits (sh : PendingShape e) (snd : (ks : List Ty) × RequesterShape ks) (key : EffectKey)
    (x : String) : Bool :=
  requesterSame sh.requester snd.2 &&
  sh.external == x && sh.name == key.name && (Ty.same sh.input key.input).isSome &&
  (Ty.same sh.output key.output).isSome && optSame (fun a b => (Ty.same a b).isSome) sh.rejection key.rejection &&
  (match sh.ensures.get?, key.ensures.get? with
    | none, none => true
    | some ⟨_, s⟩, some k => siteMatch s k
    | _, _ => false) &&
  siteMatch sh.onAnswer key.answer

/-- The external a request of the kind goes to: `RequestV.ownerIn` reads only the kind's name and types. -/
abbrev _root_.Tazuna.Smt.EffectKey.owner (key : EffectKey) : List (String × ExternalDeclaredV) → Option String :=
  Step.requestOwner key.name key.input key.output key.rejection

theorem owner_eq {key : EffectKey} {r : RequestV e} {vals : List Val} (h : key.Holds L r vals)
    (ds : List (String × ExternalDeclaredV)) : r.ownerIn ds = key.owner ds := by
  obtain ⟨name, input, output, rej, value, ens, onA⟩ := r
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

/-- A machine's key as its requester's key tuple. -/
theorem machineKey_rel {r e : Ty} (m : MachineV r e) (k : m.key.den0) {zk : Val}
    (hzk : RelV L m.key (Ty.up _ m.key_data k) zk) {dk nk : Nat} (hdk : L.find? (.tuple [m.key]) = some (dk, nk)) :
    RelD L (.tuple [m.key]) (k, ()) (.ctor dk 0 [zk]) :=
  ⟨dk, nk, [zk], hdk, rfl, zk, [], rfl, relV_up _ _ _ _ hzk, rfl⟩

theorem fits_pending {P : List AnySite} (hP : SitesUnique P) {e : Ty} {sh : PendingShape e}
    (hsh : sh.InSites P) {ks : List Ty} {sd : RequesterShape ks} {key : EffectKey} {x : String}
    (hfit : sh.fits ⟨ks, sd⟩ key x = true)
    {req : RequestV e} (hreach : (EffectV.request req).Reach P) {vals : List Val}
    (hh : key.Holds L req vals) (kv : (Ty.tuple ks).den0) {zkv : Val}
    (hK : RelD L (.tuple ks) kv zkv) (id : Nat) :
    ∃ fx : Ty.dens sh.fields, RelVs L sh.fields fx (zkv :: vals) ∧
      sh.pending id fx = ⟨id, sd.requester kv, x, req⟩ := by
  obtain ⟨⟨ext, name, input, output, rej, ens, aΓ, onA, hf⟩, ks0, snd, hks⟩ := sh
  obtain ⟨rname, rinput, routput, rrej, rvalue, rens, ronA⟩ := req
  obtain ⟨kev, kname, kinput, koutput, krej, kens, ⟨ksite, kΓ⟩⟩ := key
  obtain ⟨⟨rΓ, ⟨rs, rG, rdefs, rhΓ, rbody⟩, renv⟩, rht⟩ := ronA
  obtain ⟨h1, h2, h3, h4, h5, h6, vi, ve, va, rfl, hvi, hva, hens⟩ := hh
  dsimp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4
  simp only [PendingShape.fits, Bool.and_eq_true, beq_iff_eq, siteMatch] at hfit
  obtain ⟨⟨⟨⟨⟨⟨⟨hsnd, rfl⟩, rfl⟩, hin⟩, hout⟩, hrej⟩, hensm⟩, hans1, hans2⟩ := hfit
  cases requesterSame_eq snd sd hsnd
  · obtain rfl := eq_of_same hin
    obtain rfl := eq_of_same hout
    have hrj : rej = rrej := by
      cases rej <;> cases rrej <;> simp only [optSame, reduceCtorEq] at hrej ⊢
      exact congrArg some (eq_of_same hrej)
    subst hrj
    subst h5 h6 hans1
    obtain rfl := eq_of_sames hans2
    dsimp only at hvi hva hens hreach
    obtain ⟨hrA, hrE, -⟩ := hreach
    obtain ⟨hsA, hsE⟩ := hsh
    obtain ⟨⟨⟩, hA⟩ := Fun.eq_siteFn hP _ onA hrA hsA rfl
    cases rens with
    | command =>
      cases kens
      cases ens with
      | command =>
        obtain ⟨d0, n0, hd0, rfl⟩ := hens
        refine ⟨Ty.up (.tuple _) (PendingShape.hdata _) (kv, rvalue, (), renv, ()),
          relDs_up _ _ _ _ ⟨_, _, rfl, hK, _, _, rfl, hvi, _, _, rfl, ⟨d0, n0, [], hd0, rfl, rfl⟩, _, _, rfl, hva, rfl⟩,
          ?_⟩
        simp only [PendingShape.pending]
        erw [Ty.down_up]
        dsimp only at hA
        rw [hA]
        rfl
    | query f =>
      obtain ⟨⟨fΓ, ⟨fs, fG, fdefs, fhΓ, fbody⟩, fenv⟩, fht⟩ := f
      cases kens with
      | query sk =>
        obtain ⟨sks, skΓ⟩ := sk
        cases ens with
        | query es =>
          obtain ⟨eΓ, es⟩ := es
          obtain ⟨rfl, rfl, hve⟩ := hens
          obtain ⟨hes, hesΓ⟩ : es.site = fs ∧ (Ty.sames eΓ fΓ).isSome = true := by
            cases h : es.site == fs <;> simp_all [Ensures.get?]
          obtain rfl := eq_of_sames hesΓ
          obtain ⟨⟨⟩, hE⟩ := Fun.eq_siteFn hP _ es (hrE _ rfl) (hsE ⟨eΓ, es⟩ rfl) hes.symm
          refine ⟨Ty.up (.tuple _) (PendingShape.hdata _) (kv, rvalue, fenv, renv, ()),
            relDs_up _ _ _ _ ⟨_, _, rfl, hK, _, _, rfl, hvi, _, _, rfl, hve, _, _, rfl, hva, rfl⟩, ?_⟩
          simp only [PendingShape.pending]
          erw [Ty.down_up]
          dsimp only at hA hE
          rw [hA, hE]
          rfl

end

section
variable {e : Ty} {L : Layout}

theorem relAlts_pendingInj (d : Nat) : (shs : List (PendingShape e)) → (k j : Nat) → {sh : PendingShape e} →
    (h : shs[j]? = some sh) → (fx : Ty.dens sh.fields) → {vals : List Val} → RelVs L sh.fields fx vals →
    RelAlts L d k (shs.map PendingShape.fields) (pendingInj shs j h fx) (.ctor d (k + j) vals)
  | s :: _, k, 0, sh, h, fx, vals, hr => by
    obtain rfl : s = sh := Option.some.inj h
    exact ⟨vals, rfl, hr⟩
  | _ :: shs, k, j + 1, _, h, fx, vals, hr => by
    have := relAlts_pendingInj d shs (k + 1) j h fx hr
    simp only [pendingInj]
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact this

/-- The shape index of each request kind, for requests the requester `snd` starts: the shape that fits the kind and the
external that lists it, none where no shape of the requester fits (the requester never starts a request of that kind). Own
kinds have none: their effects never reach the pending table. -/
def shapeIdxs (shs : List (PendingShape e)) (ds : List (String × ExternalDeclaredV)) (snd : (ks : List Ty) × RequesterShape ks)
    (keys : List EffectKey) : Except EncodeGap (List (Option Nat)) :=
  keys.mapM fun key => do
    let x ← need (.layout (.effectKind key.name)) (key.owner ds)
    pure (shs.findIdx? (·.fits snd key x))

variable (L) in
/-- The pending entry of the effect kind `i`'s value `eff`, with the shape `j` and the requester's key tuple items
`keyT`; the kind's fields are read at the sorts of its key's types. -/
def entryAt (dE dP dk : Nat) (keyT : List (Σ s, TTerm s)) (eff : TTerm (.dt dE)) (key : EffectKey) (i j : Nat) :
    TTerm (.dt dP) :=
  .ctor dP j [⟨_, .ctor dk 0 keyT⟩, ⟨L.sort key.input, .sel dE i 0 eff⟩, ⟨L.sort (.tuple key.ensures.keyΓ), .sel dE i 1 eff⟩,
    ⟨L.sort (.tuple key.answer.Γ), .sel dE i 2 eff⟩]

variable (L) in
/-- The pending entry of the effect `eff`: the entry of its kind, from the kinds with their shape indices; a kind the
requester never starts has no branch. With no such kind no effect has a code, so no slot holding one is read; the entry
is then `dflt`, any term of the entry's sort. -/
def entryT (dE dP dk : Nat) (dflt : TTerm (.dt dP)) (keyT : List (Σ s, TTerm s)) (eff : TTerm (.dt dE)) :
    Nat → List (EffectKey × Option Nat) → TTerm (.dt dP)
  | _, [] => dflt
  | i, (_, none) :: js => entryT dE dP dk dflt keyT eff (i + 1) js
  | i, [(key, some j)] => entryAt L dE dP dk keyT eff key i j
  | i, (key, some j) :: js =>
    .ite (.is dE i eff) (entryAt L dE dP dk keyT eff key i j) (entryT dE dP dk dflt keyT eff (i + 1) js)

theorem entryT_den {M : Model} (dE dP dk : Nat) (dflt : TTerm (.dt dP)) (keyT : List (Σ s, TTerm s))
    (eff : TTerm (.dt dE)) {vals : List Val} :
    (js : List (EffectKey × Option Nat)) → (i0 i : Nat) → eff.raw.denote M = .ctor dE (i0 + i) vals → (key : EffectKey) →
    (j : Nat) → js[i]? = some (key, some j) →
    (entryT L dE dP dk dflt keyT eff i0 js).raw.denote M = (entryAt L dE dP dk keyT eff key (i0 + i) j).raw.denote M
  | [], _, _, _, _, _, h => by cases h
  | (_, none) :: _, _, 0, _, _, _, h => by cases h
  | (_, none) :: js, i0, i + 1, he, key, j, h => by
    rw [show i0 + (i + 1) = i0 + 1 + i by omega]
    exact entryT_den dE dP dk dflt keyT eff js (i0 + 1) i (by rw [he]; congr 1; omega) key j (by simpa using h)
  | [(_, some j')], i0, 0, _, key, j, h => by cases h; rfl
  | [(_, some _)], _, _ + 1, _, _, _, h => by cases h
  | (_, some j') :: j'' :: js, i0, 0, he, key, j, h => by
    cases h
    simp [entryT, TTerm.ite, TTerm.is, Term.denote, he, Val.toBool]
  | (_, some j') :: j'' :: js, i0, i + 1, he, key, j, h => by
    have ih := entryT_den dE dP dk dflt keyT eff (j'' :: js) (i0 + 1) i (by rw [he]; congr 1; omega) key j
      (by simpa using h)
    have hne : (Term.is dE i0 eff.raw).denote M = .bool false := by simp [Term.denote, he]
    rw [show i0 + (i + 1) = i0 + 1 + i by omega, ← ih]
    show (if (Term.denote M (.is dE i0 eff.raw)).toBool then _ else _) = _
    rw [hne]
    rfl

/-- The shapes hold every request the requester `snd` starts for the effect, with the external `x` that lists it. -/
def ShapedFrom (shs : List (PendingShape e)) (ds : List (String × ExternalDeclaredV)) (snd : Requester) (eff : EffectV e) :
    Prop :=
  ∀ req x, eff = .request req → req.ownerIn ds = some x → ∀ id, AtShapes shs ⟨id, snd, x, req⟩

theorem requesterSame_of_requester : {ks ks' : List Ty} → (a : RequesterShape ks) → (b : RequesterShape ks') →
    (ka : (Ty.tuple ks).den0) → (kb : (Ty.tuple ks').den0) → a.requester ka = b.requester kb → requesterSame a b = true
  | _, _, .machine n k, .machine n' k', (_, ()), (_, ()), h => by
    simp only [RequesterShape.requester, Requester.machine.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases h
    simp [requesterSame, Ty_same_self]
  | _, _, .reaction n, .reaction n', (), (), h => by
    simp only [RequesterShape.requester, Requester.reaction.injEq] at h
    simp [requesterSame, h]
  | _, _, .machine _ _, .reaction _, (_, ()), (), h | _, _, .reaction _, .machine _ _, (), (_, ()), h => by
    simp [RequesterShape.requester] at h

/-- A request of a kind that the shapes hold for a requester is of a shape that fits the kind, the requester and the
external. -/
theorem fits_of_atShapes {shs : List (PendingShape e)} {ks : List Ty} {sd : RequesterShape ks}
    {kv : (Ty.tuple ks).den0} {x : String} {req : RequestV e} {id : Nat} (hat : AtShapes shs ⟨id, sd.requester kv, x, req⟩)
    {key : EffectKey} {vals : List Val} (hh : key.Holds L req vals) :
    (shs.findIdx? (·.fits ⟨ks, sd⟩ key x)).isSome = true := by
  obtain ⟨y, hy⟩ := hat
  obtain ⟨sh, hsh, fx, hp⟩ := pendingOf_mem shs id y
  rw [hp] at hy
  rw [List.findIdx?_isSome, List.any_eq_true]
  refine ⟨sh, hsh, ?_⟩
  clear hsh hp
  obtain ⟨⟨ext, name, input, output, rej, ens, aΓ, onA, hf⟩, ks0, snd, hks⟩ := sh
  simp only [PendingShape.pending, Step.Pending.mk.injEq] at hy
  obtain ⟨-, hsnd, rfl, rfl⟩ := hy
  obtain ⟨kev, kname, kinput, koutput, krej, kens, kans⟩ := key
  obtain ⟨h1, h2, h3, h4, h5, h6, vi, ve, va, -, -, -, hens⟩ := hh
  dsimp only at h1 h2 h3 h4 h5 h6 hens hsnd
  subst h1 h2 h3 h4
  simp only [PendingShape.fits, Bool.and_eq_true, beq_iff_eq, Ty_same_self, requesterSame_of_requester _ _ _ _ hsnd,
    siteMatch, true_and]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · cases rej <;> simp [optSame, Ty_same_self]
  · revert hens
    cases ens with
    | command => cases kens; simp [Ensures.fn, Ensures.get?]
    | query s =>
      obtain ⟨sΓ, s⟩ := s
      cases kens with
      | query sk =>
        rintro ⟨h7, h8, -⟩
        simp only [DataSite.fn] at h7 h8
        simp only [Ensures.get?, h7, beq_self_eq_true, Bool.true_and]
        rw [h8]; exact Ty_sames_self _
  · exact h5
  · have h : aΓ = kans.Γ := h6
    rw [← h]; exact Ty_sames_self _

/-- The shapes hold every request a requester of the service starts, with the external `ds` names for it: as the
service's own shapes do (`shapesHold_shapes`). -/
def ShapesHold {v : ServiceV} (shs : List (PendingShape v.event)) (ds : List (String × ExternalDeclaredV)) : Prop :=
  ∀ x, Tazuna.Ir.FromRequester v x → ShapedFrom shs ds x.1 x.2

theorem shapesHold_shapes {v : ServiceV} {P : List AnySite} (hP : SitesUnique P) (hv : v.Reach P) :
    ShapesHold (shapes v) v.declared := by
  intro ⟨snd, eff⟩ hf req x h hx id
  dsimp only at h hf
  subst h
  exact atShapes_start hP hv hf hx id

/-- The pending entry the step writes for an effect a requester starts: wherever the effect's term and the key tuple's
items denote them, the entry term denotes an entry that codes the request with its requester and the external that lists
it. -/
theorem entry_rel {M : Model} {P : List AnySite} (hP : SitesUnique P) {e : Ty} {ks : List Ty} (sd : RequesterShape ks)
    {shs : List (PendingShape e)} (hshs : ∀ sh ∈ shs, sh.InSites P) {ds : List (String × ExternalDeclaredV)}
    {js : List (Option Nat)} (hjs : shapeIdxs shs ds ⟨ks, sd⟩ (L.effectsOf e) = .ok js)
    {dE nE dP nP dk : Nat} (hE : L.find? (.dsl .effect [e]) = some (dE, nE))
    (hPE : L.find? (pendingEntry shs) = some (dP, nP))
    (kv : (Ty.tuple ks).den0) {keyT : List (Σ s, TTerm s)}
    (hK : RelD L (.tuple ks) kv (.ctor dk 0 (Term.denotes M (keyT.map (·.2.raw)))))
    {eff : EffectV e} (hr : eff.Reach P) (hat : ShapedFrom shs ds (sd.requester kv) eff) (hreq : eff.isRequest = true)
    {effT : TTerm (.dt dE)}
    (heff : RelV L (.dsl .effect [e]) eff (effT.raw.denote M)) (id : Nat) (dflt : TTerm (.dt dP)) :
    ∃ req x, eff = .request req ∧ req.ownerIn ds = some x ∧ ∃ y,
      RelV L (pendingEntry shs) y ((entryT L dE dP dk dflt keyT effT 0 ((L.effectsOf e).zip js)).raw.denote M) ∧
      pendingOf shs id y = ⟨id, sd.requester kv, x, req⟩ := by
  cases eff with
  | own => cases hreq
  | request req =>
    obtain ⟨d, n, hd, i, key, vals, hki, hz, hh⟩ := heff
    obtain rfl : dE = d := find_det hE hd
    obtain ⟨jo, hj, hbody⟩ := forall2_getElem? (mapM_ok _ _ _ hjs) hki
    obtain ⟨x, hx, hbody⟩ := bind_ok.1 hbody
    have hown : req.ownerIn ds = some x := (owner_eq hh ds).trans (need_ok.1 hx)
    obtain ⟨j, hfind⟩ := Option.isSome_iff_exists.1 (fits_of_atShapes (hat req x rfl hown 0) hh)
    obtain rfl : jo = some j := (pure_ok.1 hbody).symm.trans hfind
    obtain ⟨hlt, hfit, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hfind
    have hsh : shs[j]? = some shs[j] := List.getElem?_eq_getElem hlt
    obtain ⟨fx, hrel, hpend⟩ := fits_pending hP (hshs _ (List.getElem_mem hlt)) hfit hr hh kv hK id
    refine ⟨req, x, rfl, hown, pendingInj shs j hsh fx, ?_, ?_⟩
    · obtain ⟨-, -, -, -, -, -, vi, ve, va, rfl, -⟩ := hh
      rw [entryT_den dE dP dk dflt keyT effT (vals := [vi, ve, va]) _ 0 i (by rw [hz, Nat.zero_add]) key j
        (List.getElem?_zip_eq_some.2 ⟨hki, hj⟩)]
      have := relAlts_pendingInj (L := L) dP shs 0 j hsh fx hrel
      simp only [Nat.zero_add] at this
      refine ⟨dP, nP, hPE, ?_⟩
      simp only [entryAt, TTerm.ctor, TTerm.sel, List.map_cons, List.map_nil, Term.denote, Term.denotes, hz]
      simpa using this
    · rw [pendingOf_inj id shs j hsh fx, hpend]

end

end Tazuna.Smt
