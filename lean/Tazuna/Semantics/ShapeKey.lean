import Tazuna.Semantics.Sites
import Tazuna.Semantics.Rename

namespace Tazuna.Ir

open Tazuna.Ir Tazuna.Ir.Step

/-! Terms that name a type, a site and a pending request's shape, injective, so that equal pending requests have one
shape key (`key_of_restTerm`). -/

mutual
def Ty.term : Ty → ErlangTerm
  | .int => .atom "int"
  | .span => .atom "span"
  | .str => .atom "str"
  | .bool => .atom "bool"
  | .list t => .tuple [.atom "list", Ty.term t]
  | .tuple ts => .tuple [.atom "tuple", .list (Ty.terms ts)]
  | .fn ps r => .tuple [.atom "fn", .list (Ty.terms ps), Ty.term r]
  | .adt i args vs => .tuple [.atom "adt", .int i, .list (Ty.terms args), .list (Ty.termss vs)]
  | .param k => .tuple [.atom "param", .int k]
  | .bag t => .tuple [.atom "bag", Ty.term t]
  | .table k v => .tuple [.atom "table", Ty.term k, Ty.term v]
  | .point u => .tuple [.atom "point", .atom (match u with | .day => "day" | .ms => "ms")]
  | .id => .atom "id"
  | .dsl k args => .tuple [.atom "dsl", .int (Dsl.all.idxOf k), .list (Ty.terms args)]
def Ty.terms : List Ty → List ErlangTerm
  | [] => []
  | t :: ts => Ty.term t :: Ty.terms ts
def Ty.termss : List (Alt Ty) → List ErlangTerm
  | [] => []
  | ⟨n, ts⟩ :: vs =>
    .tuple [.list (Ty.termFields ts), .bin n, .list ((ts.map Field.label).map fun l => .list (l.toList.map .bin))] :: Ty.termss vs
def Ty.termFields : List (Field Ty) → List ErlangTerm
  | [] => []
  | ⟨_, t⟩ :: ts => Ty.term t :: Ty.termFields ts
end

section Terms
variable (σ : Nat → Nat) (fn : {t : Ty} → Fun t → ErlangTerm)

def siteTerm (s : SiteId) : ErlangTerm := .tuple [.bin s.global, .int s.ordinal, .bin s.digest, .bin s.label]

/-- A kept function by its site and captured values. The values' types are part of the term, as in every term of a
value whose type differs between items, so that equal terms read values of one type. -/
def funTerm {t : Ty} (f : Fun t) : ErlangTerm := .tuple [siteTerm f.source.site, Ty.term (.tuple f.Γ), Ty.canonBy σ 0 (.tuple f.Γ) f.env]

def wireTerm (w : WireVal) : ErlangTerm := .tuple [Ty.term w.1, Ty.canonBy σ 0 w.1 w.2]

def requesterTerm : Requester → ErlangTerm
  | .machine n k => .tuple [.bin n, wireTerm σ k]
  | .reaction n => .tuple [.bin n]

/-- A request with its types, so requests of two shapes never share a term, and its kept functions read by `fn`. -/
def requestTerm {e : Ty} (r : RequestV e) : ErlangTerm :=
  .tuple [.bin r.name, Ty.term r.input, Ty.term r.output, .list (r.rejection.toList.map Ty.term),
    Ty.canonBy σ 0 r.input r.value, .list (r.ensures.get?.toList.map fun f => fn f), fn r.onAnswer]

end Terms

theorem siteTerm_inj {s s' : SiteId} (h : siteTerm s = siteTerm s') : s = s' := by
  obtain ⟨⟨g, o⟩, d, l⟩ := s
  obtain ⟨⟨g', o'⟩, d', l'⟩ := s'
  simp only [siteTerm, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.bin.injEq, ErlangTerm.int.injEq,
    Int.ofNat_inj, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

theorem Dsl.idxOf_inj {k k' : Dsl} (h : Dsl.all.idxOf k = Dsl.all.idxOf k') : k = k' := by
  have hk := List.getElem_idxOf (List.idxOf_lt_length_iff.2 (Dsl.mem_all k))
  have hk' := List.getElem_idxOf (List.idxOf_lt_length_iff.2 (Dsl.mem_all k'))
  simp only [h] at hk
  exact hk.symm.trans hk'

mutual
theorem Ty.term_inj : (t : Ty) → {t' : Ty} → Ty.term t = Ty.term t' → t = t'
  | .int, t', h | .str, t', h | .id, t', h | .span, t', h | .bool, t', h => by cases t' <;> first | rfl | (simp [Ty.term] at h)
  | .point u, t', h => by
    cases t' <;> simp [Ty.term] at h
    rename_i u'
    cases u <;> cases u' <;> simp_all
  | .param k, t', h => by
    cases t' <;> simp [Ty.term] at h
    rw [Int.ofNat_inj.1 h]
  | .list a, t', h => by
    cases t' <;> simp [Ty.term] at h
    exact congrArg Ty.list (Ty.term_inj a h)
  | .bag a, t', h => by
    cases t' <;> simp [Ty.term] at h
    exact congrArg Ty.bag (Ty.term_inj a h)
  | .table a b, t', h => by
    cases t' <;> simp [Ty.term] at h
    rw [Ty.term_inj a h.1, Ty.term_inj b h.2]
  | .tuple ts, t', h => by
    cases t' <;> simp [Ty.term] at h
    exact congrArg Ty.tuple (Ty.terms_inj ts h)
  | .fn ps r, t', h => by
    cases t' <;> simp [Ty.term] at h
    rw [Ty.terms_inj ps h.1, Ty.term_inj r h.2]
  | .adt i args vs, t', h => by
    cases t' <;> simp [Ty.term] at h
    rw [Int.ofNat_inj.1 h.1, Ty.terms_inj args h.2.1, Ty.termss_inj vs h.2.2]
  | .dsl k args, t', h => by
    cases t' <;> simp [Ty.term] at h
    rw [Dsl.idxOf_inj (Int.ofNat_inj.1 h.1), Ty.terms_inj args h.2]
theorem Ty.terms_inj : (ts : List Ty) → {ts' : List Ty} → Ty.terms ts = Ty.terms ts' → ts = ts'
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [Ty.terms] at h
  | t :: ts, t' :: ts', h => by
    simp only [Ty.terms, List.cons.injEq] at h
    rw [Ty.term_inj t h.1, Ty.terms_inj ts h.2]
theorem Ty.termss_inj : (vs : List (Alt Ty)) → {vs' : List (Alt Ty)} → Ty.termss vs = Ty.termss vs' → vs = vs'
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [Ty.termss] at h
  | ⟨n, ts⟩ :: vs, ⟨n', ts'⟩ :: vs', h => by
    simp only [Ty.termss, List.cons.injEq, ErlangTerm.tuple.injEq, ErlangTerm.list.injEq, ErlangTerm.bin.injEq,
      and_true] at h
    obtain ⟨⟨hts, rfl, hls⟩, hvs⟩ := h
    have hl : ts.map Field.label = ts'.map Field.label := by
      generalize ts.map Field.label = ls at hls ⊢
      generalize ts'.map Field.label = ls' at hls ⊢
      induction ls generalizing ls' with
      | nil => cases ls' <;> simp_all
      | cons l ls ih =>
        cases ls' with
        | nil => simp at hls
        | cons l' ls' =>
          simp only [List.map_cons, List.cons.injEq, ErlangTerm.list.injEq] at hls
          rw [ih _ hls.2]
          cases l <;> cases l' <;> simp_all
    rw [Field.ext_map ts ts' hl (Ty.termFields_inj ts hts), Ty.termss_inj vs hvs]
theorem Ty.termFields_inj : (ts : List (Field Ty)) → {ts' : List (Field Ty)} → Ty.termFields ts = Ty.termFields ts' →
    ts.map Field.ty = ts'.map Field.ty
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [Ty.termFields] at h
  | ⟨_, t⟩ :: ts, ⟨_, t'⟩ :: ts', h => by
    simp only [Ty.termFields, List.cons.injEq] at h
    simp only [List.map_cons, Ty.term_inj t h.1, Ty.termFields_inj ts h.2]
end

section Shapes
variable {e : Ty}

def restTerm (p : Step.Pending e) : ErlangTerm :=
  .tuple [requesterTerm _root_.id p.requester, .bin p.external, requestTerm _root_.id (funTerm _root_.id) p.request]
theorem rejection_term_inj {j j' : Option Ty} (h : ErlangTerm.list (j.toList.map Ty.term) = .list (j'.toList.map Ty.term)) :
    j = j' := by
  cases j <;> cases j' <;> simp only [Option.toList, List.map, ErlangTerm.list.injEq, List.cons.injEq, and_true, List.nil_eq, List.cons_ne_nil] at h ⊢
  exact congrArg some (Ty.term_inj _ h)

theorem requester_of_terms : {ks ks' : List Ty} → (rq : RequesterShape ks) → (rq' : RequesterShape ks') →
    {yk : (Ty.tuple ks).den0} → {yk' : (Ty.tuple ks').den0} →
    requesterTerm _root_.id (rq.requester yk) = requesterTerm _root_.id (rq'.requester yk') →
    ∃ h : ks = ks', HEq rq rq' ∧ Ty.canon (.tuple ks) yk = Ty.canon (.tuple ks) (h ▸ yk')
  | _, _, .machine n k, .machine n' k', (y, ()), (y', ()), h => by
    simp only [RequesterShape.requester, requesterTerm, wireTerm, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.bin.injEq, and_true] at h
    obtain ⟨rfl, hT, hk⟩ := h
    obtain rfl := Ty.term_inj _ hT
    exact ⟨rfl, HEq.rfl, by simp only [Ty.canon, Ty.canonBy, Ty.canonsBy, hk]⟩
  | _, _, .reaction n, .reaction n', (), (), h => by
    simp only [RequesterShape.requester, requesterTerm, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.bin.injEq, and_true] at h
    subst h
    exact ⟨rfl, HEq.rfl, rfl⟩
  | _, _, .machine .., .reaction .., (_, ()), (), h => by
    simp [RequesterShape.requester, requesterTerm] at h
  | _, _, .reaction .., .machine .., (), (_, ()), h => by
    simp [RequesterShape.requester, requesterTerm] at h

theorem key_of_restTerm {sh sh' : PendingShape e} {n n' : Nat} {fx : Ty.dens sh.fields} {fx' : Ty.dens sh'.fields}
    (h : restTerm (sh.pending n fx) = restTerm (sh'.pending n' fx')) : sh.key = sh'.key := by
  simp only [restTerm, PendingShape.pending, ErlangTerm.tuple.injEq, List.cons.injEq, and_true] at h
  obtain ⟨hreq, hext, hrq⟩ := h
  generalize Ty.down (.tuple sh.fields) sh.hdata fx = y at hreq hrq
  generalize Ty.down (.tuple sh'.fields) sh'.hdata fx' = y' at hreq hrq
  obtain ⟨⟨x, nm, i, o, rj, ens, aΓ, ans, hf⟩, ks, rq, hks⟩ := sh
  obtain ⟨⟨x', nm', i', o', rj', ens', aΓ', ans', hf'⟩, ks', rq', hks'⟩ := sh'
  obtain ⟨yk, yi, ye, ya, ⟨⟩⟩ := y
  obtain ⟨yk', yi', ye', ya', ⟨⟩⟩ := y'
  simp only [requestTerm, funTerm, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.bin.injEq, and_true] at hrq
  obtain ⟨rfl, hI, hO, hJ, -, hens, hsite, hG, -⟩ := hrq
  cases Ty.term_inj _ hI
  cases Ty.term_inj _ hO
  cases rejection_term_inj hJ
  obtain rfl := ErlangTerm.bin.inj hext
  have hG' := Ty.term_inj _ hG
  simp only [Ty.tuple.injEq] at hG'
  subst hG'
  obtain ⟨hks1, hrq1, -⟩ := requester_of_terms rq rq' hreq
  subst hks1
  cases eq_of_heq hrq1
  have hek : ens.get?.map (fun s => (s.2.site, s.1)) = ens'.get?.map (fun s => (s.2.site, s.1)) := by
    cases ens with
    | command => cases ens'; rfl
    | query s =>
      cases ens' with
      | query s' =>
        obtain ⟨Γ, s⟩ := s
        obtain ⟨Γ', s'⟩ := s'
        simp only [Ensures.fn, Ensures.get?, Option.toList, List.map, DataSite.fn, ErlangTerm.list.injEq, List.cons.injEq,
          ErlangTerm.tuple.injEq, and_true] at hens
        obtain ⟨hs1, hG1, -⟩ := hens
        have hG1' := Ty.term_inj _ hG1
        simp only [Ty.tuple.injEq] at hG1'
        subst hG1'
        simp only [Ensures.get?, Option.map_some, siteTerm_inj hs1]
  simp only [PendingShape.key, hek, ShapeKey.mk.injEq, Prod.mk.injEq, true_and]
  exact ⟨siteTerm_inj hsite, rfl⟩

theorem index_of_key {shs : List (PendingShape e)} (hnd : shs.Pairwise fun a b => decide (b.key = a.key) = false)
    {j j' : Nat} {sh sh' : PendingShape e} (h : shs[j]? = some sh) (h' : shs[j']? = some sh') (hk : sh.key = sh'.key) :
    j = j' := by
  obtain ⟨hl, hg⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨hl', hg'⟩ := List.getElem?_eq_some_iff.1 h'
  rcases Nat.lt_trichotomy j j' with hj | hj | hj
  · have := List.pairwise_iff_getElem.1 hnd j j' hl hl' hj
    rw [hg, hg', hk] at this; simp at this
  · exact hj
  · have := List.pairwise_iff_getElem.1 hnd j' j hl' hl hj
    rw [hg, hg', hk] at this; simp at this

end Shapes

end Tazuna.Ir
