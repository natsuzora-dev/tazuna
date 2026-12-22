import Tazuna.Smt.Encode.PrimCode
import Tazuna.Smt.Encode.Picks

/-! A built-in's code stands for it, exactly where the call fits. -/

namespace Tazuna.Smt

open Tazuna.Ir GrownE G
variable {T : TypeTable} {M : SolverModel} {L : Layout} {t : TermTable}

/-- What the term of an argument's code stands for in every later table. -/
theorem Rel.term {a : Ty} {v : a.den T} {c : CodeIn L a t} (h : Rel M L t a v c.val) (ha : a.termCoded = true := by rfl)
    {X : TermTable} (hX : t.Le X) : RelV L a v (X.den M (c.term ha).id) := (rel_term ha v hX).1 (h.le hX)

/-- As `Rel.term`, in the code's own table. -/
theorem Rel.here {a : Ty} {v : a.den T} {c : CodeIn L a t} (h : Rel M L t a v c.val) (ha : a.termCoded = true := by rfl) :
    RelV L a v (t.den M (c.term ha).id) := h.term ha (.refl t)

section
variable {X : TermTable}
theorem Rel.int {v : Ty.int.den T} {c : CodeIn L .int t} (h : Rel M L t .int v c.val) (hX : t.Le X) :
    X.den M (c.term rfl).id = .int v := (RelWith_int L).1 (h.term rfl hX)
theorem Rel.str {v : Ty.str.den T} {c : CodeIn L .str t} (h : Rel M L t .str v c.val) (hX : t.Le X) :
    X.den M (c.term rfl).id = .str v := (RelWith_str L).1 (h.term rfl hX)
theorem Rel.span {v : Ty.span.den T} {c : CodeIn L .span t} (h : Rel M L t .span v c.val) (hX : t.Le X) :
    X.den M (c.term rfl).id = .int v := (RelWith_span L).1 (h.term rfl hX)
theorem Rel.point {k} {v : (Ty.point k).den T} {c : CodeIn L (.point k) t} (h : Rel M L t (.point k) v c.val) (hX : t.Le X) :
    X.den M (c.term rfl).id = .int v := (RelWith_point L).1 (h.term rfl hX)
theorem Rel.bool {v : Ty.bool.den T} {c : CodeIn L .bool t} (h : Rel M L t .bool v c.val) (hX : t.Le X) :
    X.den M (c.term rfl).id = .bool (Ty.toBool v) := (relV_bool _ _).1 (h.term rfl hX)
end

/-- A built-in that builds one term and always fits. -/
theorem rel_one {ps : List Ty} {r : Ty} {hr : r.termCoded = true} {f : (Ty.fn ps r).den T} {φ : Fitting T (.fn ps r)}
    (hφ : ∀ a φs, (φ a φs).1) {run : {u : TermTable} → CodesIn L ps u → GrownE u (CondIn L r)}
    (h : ∀ {u} (xs : CodesIn L ps u) (a : Ty.dens T ps), Rels M L u ps a xs.val →
      KeepsOk (run xs) fun X o => X.Holds M o.2.tm ∧ Rel M L X r (f a) o.1.val) {X : TermTable} :
    Rel M L X (.fn ps r) f (closed run (t := t)).val ∧ FRel M L X (.fn ps r) f φ (closed run (t := t)).val :=
  rel_closed (Ty.notFn_of_termCoded hr) (fun xs a ha => (h xs a ha).mono fun _ _ _ h => .always (hφ a) h)

/-- What a build of two terms means where they are known. -/
theorem at_keeps {s s1 s2 : SmtSort} {x : Grown t (TmIn · s)} {a : TmIn t s1} {b : TmIn t s2} {v w : Val} (op : Val → Val → Val)
    (hx : x.Keeps fun X c => ∀ M, X.den M c.id = op (X.den M a.id) (X.den M b.id)) (ha : ∀ X, t.Le X → X.den M a.id = v)
    (hb : ∀ X, t.Le X → X.den M b.id = w) : x.Keeps fun X c => X.den M c.id = op v w :=
  fun X hX => by
    refine (hx X hX M).trans ?_
    rw [ha X (x.le.trans hX), hb X (x.le.trans hX)]

/-- A built-in's code stands for it, exactly where the call fits. -/
def PrimOk (T : TypeTable) (M : SolverModel) (L : Layout) (p : Prim) : Prop :=
  ∀ (pl : PrimAt p) (args : List Ty) (hp : p.ok T args = true) {t : TermTable} {s : CodeIn L (p.ty.inst args) t},
    primCode L p pl.lit args hp = .ok s → ∀ {X : TermTable},
      Rel M L X (p.ty.inst args) (p.den T pl args hp) s.val ∧ FRel M L X (p.ty.inst args) (p.den T pl args hp) (p.fits L.count args hp) s.val

theorem length_ok : PrimOk T M L .length := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, _) ⟨hx, _⟩ => one_keeps ((at_keeps (M := M) (fun a _ => .int a.toStr.1.length) (len_keeps _) (fun X hX => (Rel.str (c := xs.hd) hx hX))
    (fun X hX => (Rel.str (c := xs.hd) hx hX))).mono fun _ _ h => (RelWith_int L).2 h)

theorem dateFromEpochDay_ok : PrimOk T M L .dateFromEpochDay := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, _) ⟨hx, _⟩ => one_keeps fun X hX => (RelWith_point L).2 ((Rel.int (c := xs.hd) hx hX))

theorem durationMilliseconds_ok : PrimOk T M L .durationMilliseconds := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, _) ⟨hx, _⟩ => one_keeps fun X hX => (RelWith_span L).2 ((Rel.int (c := xs.hd) hx hX))

theorem dateAddDays_ok : PrimOk T M L .dateAddDays := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, y, _) ⟨hx, hy, _⟩ => one_keeps ((at_keeps (M := M) (fun a b => .int (a.toInt + b.toInt)) (add_keeps _ _) (fun X hX => (Rel.point (c := xs.hd) hx hX))
    (fun X hX => (Rel.int (c := xs.tl.hd) hy hX))).mono fun _ _ h => (RelWith_point L).2 h)

theorem durationAdd_ok : PrimOk T M L .durationAdd := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, y, _) ⟨hx, hy, _⟩ => one_keeps ((at_keeps (M := M) (fun a b => .int (a.toInt + b.toInt)) (add_keeps _ _) (fun X hX => (Rel.span (c := xs.hd) hx hX))
    (fun X hX => (Rel.span (c := xs.tl.hd) hy hX))).mono fun _ _ h => (RelWith_span L).2 h)

theorem instantAdd_ok : PrimOk T M L .instantAdd := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, y, _) ⟨hx, hy, _⟩ => one_keeps ((at_keeps (M := M) (fun a b => .int (a.toInt + b.toInt)) (add_keeps _ _) (fun X hX => (Rel.point (c := xs.hd) hx hX))
    (fun X hX => (Rel.span (c := xs.tl.hd) hy hX))).mono fun _ _ h => (RelWith_point L).2 h)

theorem dateDaysBetween_ok : PrimOk T M L .dateDaysBetween := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, y, _) ⟨hx, hy, _⟩ => one_keeps ((at_keeps (M := M) (fun a b => .int (a.toInt - b.toInt)) (sub_keeps _ _) (fun X hX => (Rel.point (c := xs.tl.hd) hy hX))
    (fun X hX => (Rel.point (c := xs.hd) hx hX))).mono fun _ _ h => (RelWith_int L).2 h)

theorem instantDiff_ok : PrimOk T M L .instantDiff := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, y, _) ⟨hx, hy, _⟩ => one_keeps ((at_keeps (M := M) (fun a b => .int (a.toInt - b.toInt)) (sub_keeps _ _) (fun X hX => (Rel.point (c := xs.tl.hd) hy hX))
    (fun X hX => (Rel.point (c := xs.hd) hx hX))).mono fun _ _ h => (RelWith_span L).2 h)

theorem instantIsBefore_ok : PrimOk T M L .instantIsBefore := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, y, _) ⟨hx, hy, _⟩ => one_keeps ((at_keeps (M := M) (fun a b => .bool (decide (a.toInt < b.toInt))) (lt_keeps _ _) (fun X hX => (Rel.point (c := xs.hd) hx hX))
    (fun X hX => (Rel.point (c := xs.tl.hd) hy hX))).mono fun _ _ h => (relV_bool _ _).2 h)

theorem instantIsAfter_ok : PrimOk T M L .instantIsAfter := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, y, _) ⟨hx, hy, _⟩ => one_keeps ((at_keeps (M := M) (fun a b => .bool (decide (a.toInt < b.toInt))) (lt_keeps _ _) (fun X hX => (Rel.point (c := xs.tl.hd) hy hX))
    (fun X hX => (Rel.point (c := xs.hd) hx hX))).mono fun _ _ h => (relV_bool _ _).2 h)

theorem durationSeconds_ok : PrimOk T M L .durationSeconds := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, _) ⟨hx, _⟩ => one_keeps ((scaleT_keeps _ _).mono fun X hX h => (RelWith_span L).2 <|
    (h M).trans (congrArg (fun v : Val => Val.int (v.toInt * _)) ((Rel.int (c := xs.hd) hx ((Grown.le _).trans hX)))))

theorem durationMinutes_ok : PrimOk T M L .durationMinutes := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, _) ⟨hx, _⟩ => one_keeps ((scaleT_keeps _ _).mono fun X hX h => (RelWith_span L).2 <|
    (h M).trans (congrArg (fun v : Val => Val.int (v.toInt * _)) ((Rel.int (c := xs.hd) hx ((Grown.le _).trans hX)))))

theorem durationHours_ok : PrimOk T M L .durationHours := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, _) ⟨hx, _⟩ => one_keeps ((scaleT_keeps _ _).mono fun X hX h => (RelWith_span L).2 <|
    (h M).trans (congrArg (fun v : Val => Val.int (v.toInt * _)) ((Rel.int (c := xs.hd) hx ((Grown.le _).trans hX)))))

theorem fresh_ok : PrimOk T M L .fresh := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine (fun xs (x, y, _) ⟨hx, hy, _⟩ => .bind (variant_keeps (M := M)) fun h1 v hv =>
    one_keeps fun X hX => ?_)
  obtain ⟨F, e⟩ := hv X hX
  have hx' := (Rel.le (a := .dsl .fresh []) (h1.trans hX) hx).2
  simp only [RelDsl.val] at hx'
  refine (RelWith_id L).2 ⟨F.d, F.n, F.h, e.trans ?_⟩
  exact (congrArg (fun a => Val.ctor F.d 0 [a, _]) hx').trans
    (congrArg (fun b => Val.ctor F.d 0 [_, b]) (Rel.str (c := xs.tl.hd) hy (h1.trans hX)))

theorem outsideId_ok : PrimOk T M L .outsideId := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine (fun xs (x, _) ⟨hx, _⟩ => .bind (variant_keeps (M := M)) fun h1 v hv =>
    one_keeps fun X hX => ?_)
  obtain ⟨F, e⟩ := hv X hX
  exact (RelWith_id L).2 ⟨F.d, F.n, F.h, e.trans (congrArg (fun a => Val.ctor F.d 1 [a]) (Rel.str (c := xs.hd) hx (by le_chain)))⟩

end Tazuna.Smt
