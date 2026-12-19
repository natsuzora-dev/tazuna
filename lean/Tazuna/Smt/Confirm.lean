import Tazuna.Smt.Sent

namespace Tazuna.Smt

/-- `k` strings in increasing order strictly between `lo` and `hi` (none: no bound); none where fewer exist. Between
`s` and `s ++ "\u{0}"` there is none, so the order of strings is not dense; `fuel` bounds the recursion, which drops a
character of `hi` each time. With no `hi` one step is enough, so the strings after every literal never depend on it. -/
def between : Nat → Option (List Char) → Option (List Char) → Nat → Option (List (List Char))
  | _, _, _, 0 => some []
  | _, some lo, none, k => some ((List.range k).map fun j => lo ++ List.replicate (j + 1) 'z')
  | 0, _, _, _ => none
  | fuel + 1, none, hi, k + 1 =>
    if hi == some [] then none else (between fuel (some []) hi k).map ([] :: ·)
  | fuel + 1, some lo, some hi, k =>
    if lo.isPrefixOf hi then
      match hi.drop lo.length with
      | [] => none
      | r :: rs =>
        if 0 < r.toNat then some ((List.range k).map fun j => lo ++ Char.ofNat (r.toNat - 1) :: List.replicate j 'z')
        else if rs.isEmpty then none
        else (between fuel (some []) (some rs) k).map (·.map fun x => lo ++ '\x00' :: x)
    else if lo < hi then some ((List.range k).map fun j => lo ++ List.replicate (j + 1) 'z')
    else none

#guard between 1 none none 3 = some [[], ['z'], ['z', 'z']]

/-- A string for each code, in the codes' order, each literal's code its literal: the codes between two literals'
codes get strings between the literals where there are enough, the others strings after every string given. -/
def strictStrings (litCodes : List (Int × String)) (codes : List Int) : List (Int × String) := Id.run do
  let lits := litCodes.map fun (n, s) => (n, s.toList)
  let all := ((codes ++ lits.map (·.1)).toArray.qsort (· < ·)).toList.eraseDups
  let mut out : List (Int × List Char) := lits
  let mut left : List Int := []
  let mut lo : Option (List Char) := none
  let mut run : List Int := []
  for n in all do
    match lits.lookup n with
    | some s =>
      match between (s.length + 1) lo (some s) run.length with
      | some ss => out := out ++ run.zip ss
      | none => left := left ++ run
      lo := some s
      run := []
    | none => run := run ++ [n]
  match between 1 lo none run.length with
  | some ss => out := out ++ run.zip ss
  | none => left := left ++ run
  let top := out.foldl (fun m (_, s) => if m < s then s else m) []
  out := out ++ left.zipIdx.map fun (n, j) => (n, top ++ List.replicate (j + 1) 'z')
  return out.map fun (n, s) => (n, String.ofList s)

/-- A builder of one term, valid in each table it is built from. -/
abbrev ValidB (s : SmtSort) := {b : B (Tm s) // ∀ st, Made st (b st) fun T r => r.Valid T}

section
variable (dts : List Datatype)

mutual
/-- The constant at sort `s` whose value is `w`, the string of code `n` being `str n`; none where `w` is not of
sort `s`. -/
def fixTerm (str : Int → Option Str) : (s : SmtSort) → Val → Option (ValidB s)
  | .str, .int n => (str n).map fun x => ⟨B.str x, fun _ => (B.str_made x).mono fun _ _ _ h => h.1⟩
  | .int, .int n => some ⟨B.int n, fun _ => (B.int_made n).mono fun _ _ _ h => h.1⟩
  | .bool, .bool b => some ⟨B.lit b, fun _ => (B.lit_made b).mono fun _ _ _ h => h.1⟩
  | .dt d, .ctor e k ws => do
    let fs ← fieldsOf dts e k
    guard (fs.length = ws.length)
    if h : e = d then
      let args ← fixTerms str fs ws
      pure ⟨(args.1 >>= B.ctor e k) >>= fun x => pure (x.cast (by rw [h])), fun st =>
        Made.bind' (Made.bind' (args.2 st) fun as st1 _ has => (B.ctor_made (has st1 (.refl _))).mono
          fun _ _ _ h => h.1) fun x _ _ hx => Made.pure' fun T hT => Tm.Valid.cast _ (hx T hT)⟩
    else none
  | _, _ => none
/-- The constants at sorts `fs` whose values are `ws`, as `fixTerm` gives each. -/
def fixTerms (str : Int → Option Str) : List SmtSort → List Val →
    Option {b : B (List (Σ s, Tm s)) // ∀ st, Made st (b st) fun T r => T.AllValid r}
  | f :: fs, w :: ws => do
    let a ← fixTerm str f w
    let as ← fixTerms str fs ws
    pure ⟨do pure (⟨f, ← a.1⟩ :: (← as.1)), fun st =>
      Made.bind' (a.2 st) fun x st1 _ hx => Made.bind' (as.2 st1) fun xs st2 h2 hxs =>
        Made.pure' fun T hT y hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hx T (h2.trans hT)
          · exact hxs T hT y hy⟩
  | _, _ => some ⟨pure [], fun _ => Made.pure' fun _ _ _ h => by cases h⟩
end

mutual
/-- Assertions that fix `t`, of sort `s`, to the value `w` where it is not a string, field by field. -/
def looseFix : (s : SmtSort) → Tm s → Val → B (List (Tm .bool))
  | .int, t, .int n => do pure [← B.eq t (← B.int n)]
  | .bool, t, .bool b => do pure [← B.eq t (← B.lit b)]
  | .dt d, t, .ctor e k ws => if e = d then match fieldsOf dts d k with
      | some fs => do pure ((← B.is d k t) :: (← looseFixes d k t 0 fs ws))
      | none => pure []
    else pure []
  | _, _, _ => pure []
def looseFixes (d k : Nat) (t : Tm (.dt d)) : Nat → List SmtSort → List Val → B (List (Tm .bool))
  | j, f :: fs, w :: ws => do pure ((← looseFix f (← B.sel d k j t) w) ++ (← looseFixes d k t (j + 1) fs ws))
  | _, _, _ => pure []
end

mutual
theorem looseFix_made : (s : SmtSort) → (t : Tm s) → (w : Val) → ∀ {st : TermTable}, t.Valid st →
    Made st (looseFix dts s t w st) fun T r => ∀ x ∈ r, x.Valid T
  | .int, t, .int n, st, ht => by
    simp only [looseFix]
    exact Made.bind' (B.int_made n) fun i st1 h1 hi => Made.bind' (B.eq_made (ht.le h1) (hi st1 (.refl _)).1)
      fun e st2 h2 he => Made.pure' fun T hT x hx => by
        rw [List.mem_singleton.1 hx]; exact (he T hT).1
  | .bool, t, .bool b, st, ht => by
    simp only [looseFix]
    exact Made.bind' (B.lit_made b) fun i st1 h1 hi => Made.bind' (B.eq_made (ht.le h1) (hi st1 (.refl _)).1)
      fun e st2 h2 he => Made.pure' fun T hT x hx => by
        rw [List.mem_singleton.1 hx]; exact (he T hT).1
  | .dt d, t, .ctor e k ws, st, ht => by
    simp only [looseFix]
    split
    · cases fieldsOf dts d k with
      | some fs =>
        exact Made.bind' (B.is_made ht) fun i st1 h1 hi =>
          Made.bind' (looseFixes_made d k t 0 fs ws (ht.le h1)) fun xs st2 h2 hxs => Made.pure' fun T hT x hx => by
            rcases List.mem_cons.1 hx with rfl | hx
            · exact (hi T (h2.trans hT)).1
            · exact hxs T hT x hx
      | none => exact Made.pure' fun _ _ _ h => by cases h
    · exact Made.pure' fun _ _ _ h => by cases h
  | .int, _, .bool _, _, _ | .int, _, .str _, _, _ | .int, _, .ctor .., _, _
  | .bool, _, .int _, _, _ | .bool, _, .str _, _, _ | .bool, _, .ctor .., _, _
  | .str, _, _, _, _ | .dt _, _, .int _, _, _ | .dt _, _, .bool _, _, _ | .dt _, _, .str _, _, _ => by
    simp only [looseFix]; exact Made.pure' fun _ _ _ h => by cases h
theorem looseFixes_made (d k : Nat) (t : Tm (.dt d)) : (j : Nat) → (fs : List SmtSort) → (ws : List Val) →
    ∀ {st : TermTable}, t.Valid st → Made st (looseFixes dts d k t j fs ws st) fun T r => ∀ x ∈ r, x.Valid T
  | j, f :: fs, w :: ws, st, ht => by
    simp only [looseFixes]
    exact Made.bind' (B.sel_made (s := f) (j := j) ht) fun x st1 h1 hx =>
      Made.bind' (looseFix_made f x w (hx st1 (.refl _)).1) fun as st2 h2 has =>
        Made.bind' (looseFixes_made d k t (j + 1) fs ws (ht.le (h1.trans h2))) fun bs st3 h3 hbs =>
          Made.pure' fun T hT y hy => by
            rcases List.mem_append.1 hy with hy | hy
            · exact has T (h3.trans hT) y hy
            · exact hbs T hT y hy
  | _, [], _, _, _ | _, _ :: _, [], _, _ => by
    simp only [looseFixes]; exact Made.pure' fun _ _ _ h => by cases h
end

def strCodes : SmtSort → Val → List Int
  | .str, .int n => [n]
  | .dt _, .ctor e k ws => match fieldsOf dts e k with
    | some fs => (fs.zip ws).attach.flatMap fun ⟨(f, w), _⟩ => strCodes f w
    | none => []
  | _, _ => []
decreasing_by
  have := List.of_mem_zip ‹_›
  have := List.sizeOf_lt_of_mem this.2
  simp_wf; omega

/-- The fixings to confirm the variant's model `vs` by, in the order to try: strict, where every value fits, then
loose. `vars` are the exact script's variables and `lits` its literals, whose variables the variant adds after
them. -/
def confirmations (vars : List SmtSort) (lits : List String) (vs : List (Nat × Val)) : List Fixing :=
  let base := vars.length
  let inputs := vars.zipIdx.filterMap fun (s, n) => (vs.lookup n).map (n, s, ·)
  let litCodes := lits.zipIdx.filterMap fun (x, i) => match vs.lookup (base + i) with
    | some (.int n) => some (n, x)
    | _ => none
  let codes := inputs.flatMap fun (_, s, w) => strCodes dts s w
  let named := strictStrings litCodes codes
  let strict := inputs.mapM fun (n, s, w) =>
    (fixTerm dts (fun c => (named.lookup c).bind Str.of?) s w).map fun b => (⟨s, n, b⟩ : Σ s, Nat × ValidB s)
  let loose : Fixing := ⟨do pure (← B.mapL (fun (n, s, w) => do looseFix dts s (← B.var s n) w) inputs).flatten,
    fun st => Made.bind' (B.mapL_made (P := fun _ T r => ∀ x ∈ r, x.Valid T) (.refl st) inputs
      fun (n, s, w) _ st' _ => Made.bind' (B.var_made s n) fun x st1 _ hx => looseFix_made dts s x w (hx st1 (.refl _)).1)
      fun ls _ _ hls => Made.pure' fun T hT x hx => by
        obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 hx
        obtain ⟨p, -, hp⟩ := Ir.Forall2.mem_right (hls T hT) hl
        exact hp x hx⟩
  let strictFix (xs : List (Σ s, Nat × ValidB s)) : Fixing :=
    ⟨B.mapL (fun ⟨s, n, b⟩ => do B.eq (← B.var s n) (← b.1)) xs,
      fun st => (B.mapL_made (P := fun _ T r => r.Valid T) (.refl st) xs fun ⟨s, n, b⟩ _ st' _ =>
        Made.bind' (B.var_made s n) fun x st1 h1 hx => Made.bind' (b.2 st1) fun y st2 h2 hy =>
          (B.eq_made ((hx st1 (.refl _)).1.le h2) (hy st2 (.refl _))).mono fun _ _ _ h => h.1).mono
        fun T r _ h x hx => by obtain ⟨_, _, hp⟩ := Ir.Forall2.mem_right h hx; exact hp⟩
  (if inputs.length = vars.length && litCodes.length = lits.length then (strict.map strictFix).toList else []) ++ [loose]

end

end Tazuna.Smt
