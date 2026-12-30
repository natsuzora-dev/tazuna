import Next.Ask.BuiltIns

/-! **Asking says what running does.** One induction over the terms, with `bi_rel` for the
built-ins and `Rel.merge` for what is not settled. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

variable {I : Interp}

mutual

/-- **`eval_sound`: the shape a term is asked to stands for the value it runs to**, in every
reading, at every place, whatever shapes stand for the values of its context. -/
theorem eval_sound (hd : Declared I.sig) : ∀ {ctx : List Ty} {t : Ty} (x : Term ctx t) {w : World}
    {e : Env Run ctx} {s : Env Shape ctx}, EnvHas e → EnvRel I w e s →
    Rel I t w (run x e) (ask x w.d s)
  | _, _, .var x, _, _, _, _, h => by
      simp only [run, ask, eval]; exact h.lookup x
  | _, _, .int n, _, _, _, _, _ => by
      simp only [run, ask, eval]; exact rel_num (.inl rfl) (den_int n)
  | _, _, .bool x, _, _, _, _, _ => by simp only [run, ask, eval]; exact rel_tf (den_bool x)
  | _, _, .str x, _, _, _, _, _ => by simp only [run, ask, eval]; exact rel_txt (den_txt x)
  | _, _, .bi b args fs, w, _, _, hv, h => by
      simp only [run, ask, eval]
      exact bi_rel hd b (args_has args hv) (args_sound hd args hv h) (lams_has fs hv)
        (lams_sound hd fs hv h)
  | _, _, .con k hk args, w, _, _, hv, h => by
      simp only [run, ask, eval]
      exact rel_con hk (relFields_ofEnv (args_sound hd args hv h))
  | _, _, .case scr bs, w, e, s, hv, h => by
      have hs := run_has scr hv
      have hr := eval_sound hd scr hv h
      have ht := run_has (.case scr bs) hv
      simp only [run, ask, eval] at hr ht ⊢
      obtain ⟨k, xs, hx, hc⟩ := has_data hs
      obtain ⟨fs, hk⟩ := at?_of_lt (hasCtors_lt hc)
      rw [hx] at hr
      rw [hx, run_case hk] at ht ⊢
      exact rel_case ht hc hk hr fun ys hys =>
        arm_sound hd bs hv h hk (has_fill ((hasCtors_at hk).1 hc)) hys
  | _, _, .ite c a b, w, e, s, hv, h => by
      have hc := (eval_sound hd c hv h).tf (run_has c hv)
      have ha := eval_sound hd a hv h
      have hb := eval_sound hd b hv h
      have ht := run_has (.ite c a b) hv
      simp only [run, ask, eval, Domain.ite] at hc ha hb ht ⊢
      generalize Val.toBool (eval c () e) = r at hc ht ⊢
      by_cases h₁ : Exp.isLit true (eval c w.d s).toExp = true
      · cases hc.lit h₁
        rw [ite_eq_left h₁]; exact ha
      rw [ite_eq_right h₁]
      by_cases h₂ : Exp.isLit false (eval c w.d s).toExp = true
      · cases hc.lit h₂
        rw [ite_eq_left h₂]; exact hb
      rw [ite_eq_right h₂]
      exact Rel.merge ht hc (fun h => by rw [h]; exact ha) (fun h => by rw [h]; exact hb)
  | _, _, .let_ x b, w, _, _, hv, h => by
      simp only [run, ask, eval]
      exact eval_sound hd b ⟨run_has x hv, hv⟩ ⟨eval_sound hd x hv h, h⟩

theorem args_sound (hd : Declared I.sig) : ∀ {ctx ts : List Ty} (xs : Terms ctx ts) {w : World}
    {e : Env Run ctx} {s : Env Shape ctx}, EnvHas e → EnvRel I w e s →
    EnvRel I w (evalArgs xs () e) (evalArgs xs w.d s)
  | _, _, .nil, _, _, _, _, _ => trivial
  | _, _, .cons x xs, _, _, _, hv, h => by
      rw [evalArgs, evalArgs]; exact ⟨eval_sound hd x hv h, args_sound hd xs hv h⟩

theorem arm_sound (hd : Declared I.sig) : ∀ {ctx : List Ty} {cs : Ctors} {t : Ty}
    (bs : Branches ctx cs t) {w : World} {e : Env Run ctx} {s : Env Shape ctx}, EnvHas e →
    EnvRel I w e s → ∀ {k : Nat} {fs : Fields} (hk : cs.at? k = some fs) {xs : Env Run fs.tys}
    {ys : Env Shape fs.tys}, EnvHas xs → EnvRel I w xs ys →
    Rel I t w (evalArm bs () e k hk xs) (evalArm bs w.d s k hk ys)
  | _, _, _, .cons b _, _, _, _, hv, h, 0, _, rfl, _, _, hx, hy => by
      rw [evalArm, evalArm, Env.appendFields_eq, Env.appendFields_eq]
      exact eval_sound hd b (hx.append hv) (hy.append h)
  | _, _, _, .cons _ bs, _, _, _, hv, h, _ + 1, _, hk, _, _, hx, hy => by
      rw [evalArm, evalArm]; exact arm_sound hd bs hv h hk hx hy

theorem lams_sound (hd : Declared I.sig) : ∀ {ctx : List Ty} {as : List Arg} (fs : Lams ctx as)
    {w : World} {e : Env Run ctx} {s : Env Shape ctx}, EnvHas e → EnvRel I w e s →
    FunsRel I w (evalLams fs e) (evalLams fs s)
  | _, _, .nil, _, _, _, _, _ => trivial
  | _, _, .cons f fs, _, _, _, hv, h => by
      rw [evalLams, evalLams]
      exact ⟨fun _ _ _ hw hx hy => eval_sound hd f (hx.append hv) (hy.append (h.mono hw)),
        lams_sound hd fs hv h⟩

end

end Tazuna.Ask
