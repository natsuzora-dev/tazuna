import Tazuna.Smt.Encode.ExprThm

/-! The program's globals as codes, built once for a layout: every handler's body reads this one table. -/

namespace Tazuna.Smt

variable {T : Ir.Program} {L : Layout} {t : TermTable}

open Tazuna.Ir BuildE

namespace GlobalCodes
variable {T : Signatures} {n m : Nat}

def nil : GlobalCodes L T 0 := ⟨#v[], nofun⟩

def push (gs : GlobalCodes L T n) (s : Signature) (h : T.signatures[n]? = some s) (c : (entryCoded L s).Code) :
    GlobalCodes L T (n + 1) where
  entries := gs.entries.push ⟨s, c⟩
  signature i hi := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · rw [Vector.getElem_push_lt hi']; exact gs.signature i hi'
    · rw [Vector.getElem_push_eq]; exact h

theorem valid_push {gs : GlobalCodes L T n} {s : Signature} {h : T.signatures[n]? = some s} {c : (entryCoded L s).Code}
    (hg : gs.Valid t) (hc : (entryCoded L s).Valid t c) : (gs.push s h c).Valid t := by
  have key : ∀ e, e = (gs.push s h c).entries[n] ∨ (∃ i, ∃ hi : i < n, e = gs.entries[i]) → (entryCoded L e.1).Valid t e.2 := by
    rintro e (rfl | ⟨i, hi, rfl⟩)
    · rw [show (gs.push s h c).entries[n] = ⟨s, c⟩ from Vector.getElem_push_eq]; exact hc
    · exact hg i hi
  intro i hi
  refine key _ ?_
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
  · exact .inr ⟨i, hi', Vector.getElem_push_lt hi'⟩
  · exact .inl rfl

theorem entry_spec (gs : GlobalCodes L T n) {s : Signature} (h : T.At m s) (hn : h.place < n) :
    gs.entries[h.place] = ⟨s, gs.entry h hn⟩ := by
  have key : ∀ (e : (s : Signature) × (entryCoded L s).Code) (hs : e.1 = s),
      e = ⟨s, cast (congrArg (fun s => (entryCoded L s).Code) hs) e.2⟩ := by
    rintro ⟨_, _⟩ rfl; rfl
  exact key _ (Option.some.inj ((gs.signature _ hn).symm.trans h.getElem?_place))

theorem entry_of (gs : GlobalCodes L T n) {s : Signature} (h : T.At m s) (hn : h.place < n) {c : (entryCoded L s).Code}
    (e : gs.entries[h.place] = ⟨s, c⟩) : gs.entry h hn = c :=
  eq_of_heq (Sigma.mk.inj ((gs.entry_spec h hn).symm.trans e)).2

end GlobalCodes

/-- The codes of the first `n` definitions, each global's standing for its value exactly where it fits. -/
structure EncodedGlobals (L : Layout) (T : Program) (n : Nat) (t : TermTable) where
  codes : GlobalsIn L T.toSignatures n t
  ok : ∀ M, GlobalsOk (T := T) M codes

/-- What a definition's code says at `X`: a global's stands for its value, exactly where it fits. -/
def EntryOk (M : SolverModel) (X : TermTable) {k : Nat} : (s : Signature) → s.Def T.toSignatures k → (entryCoded L s).Code → Prop
  | .global _ a, e, c => ∀ r, c = .ok r →
      Stands (fun _ : Unit => True) (fun _ => ExprAt.fits L.count T.look (T.fits L.count) e () ())
        (Rel M L X a (ExprAt.eval T.look e ()) r.1) (FRel M L X a (ExprAt.eval T.look e ()) · r.1) (X.Holds M r.2)
  | .site .., _, _ => True

def entryCode {k : Nat} (gs : EncodedGlobals L T k t) :
    (s : Signature) → (d : s.Def T.toSignatures k) →
    Build t fun u => { c : (entryCoded L s).Code // (entryCoded L s).Valid u c ∧ ∀ M, EntryOk (T := T) (L := L) M u s d c }
  | .global _ _, e =>
    let r := encode (Nat.le_refl k) e gs.codes .nil
    ⟨r.tab, r.le, ⟨r.val.map fun o => (o.1.val, o.2.tm), by
      rintro o ho
      cases h : r.val with
      | error _ => rw [h] at ho; cases ho
      | ok o => rw [h] at ho; cases ho; exact ⟨o.1.valid, o.2.valid⟩, by
      rintro M o ho
      cases h : r.val with
      | error _ => rw [h] at ho; cases ho
      | ok o => rw [h] at ho; cases ho; exact (encode_ok e (gs.ok M) .nil _ (.refl _) o h () trivial).along id fun _ _ => trivial⟩⟩
  | .site .., _ => .pure ⟨(), trivial, fun _ => trivial⟩

theorem GlobalsOk.push {M : SolverModel} {n : Nat} {gs : GlobalsIn L T.toSignatures n t} (hg : GlobalsOk (T := T) M gs) (s : Signature)
    (hs : T.signatures[n]? = some s) {c : (entryCoded L s).Code} (hv : (entryCoded L s).Valid t c)
    (hc : EntryOk (T := T) M t s (T.code.definition n s hs) c) :
    GlobalsOk (T := T) (n := n + 1) M ⟨gs.val.push s hs c, GlobalCodes.valid_push gs.valid hv⟩ := by
  intro m a g hn r e
  rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn' | hp
  · refine hg m a g hn' r ?_
    rw [← e]
    have e' : (gs.val.push s hs c).entry g.found hn = gs.val.entry g.found hn' :=
      GlobalCodes.entry_of _ _ _ ((Vector.getElem_push_lt hn').trans (gs.val.entry_spec g.found hn'))
    unfold globalCode
    split <;> rename_i h1 <;> split <;> rename_i h2 <;> cases h1.symm.trans (e'.symm.trans h2) <;> rfl
  · subst hp
    obtain rfl : s = .global g.name a := Option.some.inj (hs.symm.trans g.found.getElem?_place)
    have e' : (gs.val.push _ hs c).entry g.found hn = c := GlobalCodes.entry_of _ _ _ Vector.getElem_push_eq
    unfold globalCode at e
    split at e <;> rename_i o h1
    · cases e
      rw [Program.look, Program.fits]
      exact hc _ (e'.symm.trans h1)
    · cases e

def _root_.Tazuna.Ir.Program.globalCodes (T : Program) (L : Layout) : (n : Nat) → n ≤ T.size → {t : TermTable} →
    Build t (EncodedGlobals L T n)
  | 0, _, _ => .pure ⟨⟨.nil, nofun⟩, fun _ _ _ _ hn => nomatch hn⟩
  | n + 1, h, _ => (T.globalCodes L n (Nat.le_of_succ_le h)).bind fun _ gs =>
    have hs : T.signatures[n]? = some T.signatures[n] := Array.getElem?_eq_getElem h
    (entryCode gs _ (T.code.definition n _ hs)).bind fun h1 c =>
    .pure ⟨⟨gs.codes.val.push _ hs c.1, GlobalCodes.valid_push (gs.codes.lift h1).valid c.2.1⟩, fun M =>
        ((gs.ok M).lift h1).push _ hs c.2.1 (c.2.2 M)⟩

/-- What `gs` is in `X`: the codes of the program's own globals, built in a table that `X` keeps. A layout's handlers all read one table. -/
def IsGlobalTable (L : Layout) (T : Program) (X : TermTable) (gs : GlobalCodes L T.toSignatures T.size) : Prop :=
  ∃ t0 : TermTable, (T.globalCodes L T.size (Nat.le_refl _) (t := t0)).tab.Le X ∧
    gs = (T.globalCodes L T.size (Nat.le_refl _) (t := t0)).val.codes.val

instance : Stays (IsGlobalTable L T) := ⟨fun ⟨t0, h, e⟩ hle => ⟨t0, h.trans hle, e⟩⟩

abbrev GlobalTable (L : Layout) (T : Program) (t : TermTable) := In (IsGlobalTable L T) t

def _root_.Tazuna.Ir.Program.globalTable (T : Program) (L : Layout) : Build t (GlobalTable L T) :=
  let r := T.globalCodes L T.size (Nat.le_refl _)
  ⟨r.tab, r.le, ⟨r.val.codes.val, t, .refl _, rfl⟩⟩

def GlobalTable.codes (gs : GlobalTable L T t) : GlobalsIn L T.toSignatures T.size t :=
  ⟨gs.val, by obtain ⟨_, hle, e⟩ := gs.valid; rw [e]; exact Stays.le (In.valid _) hle⟩

theorem GlobalTable.ok (gs : GlobalTable L T t) (M : SolverModel) : GlobalsOk (T := T) M gs.codes := by
  obtain ⟨val, t0, hle, rfl⟩ := gs
  exact ((T.globalCodes L T.size (Nat.le_refl _) (t := t0)).val.ok M).lift hle

end Tazuna.Smt
