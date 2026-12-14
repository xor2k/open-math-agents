import OMAStatements.S_mo_72587

open OMA.S_mo_72587 Real
open scoped ContDiff

noncomputable section
namespace Dressing

def op (p q : Plane) : Plane := (p.1 + q.1, p.2 + exp p.1 * q.2)

def group : PlaneLieGroup where
  mul := op
  inv p := (-p.1, -exp (-p.1) * p.2)
  one := (0, 0)
  assoc p q r := by ext <;> simp [op, exp_add] <;> ring
  one_mul p := by simp [op]
  mul_one p := by simp [op]
  inv_mul p := by ext <;> simp [op]
  mul_inv p := by
    ext <;> simp [op, exp_neg, exp_ne_zero]
  smooth_mul := by unfold op; fun_prop
  smooth_inv := by fun_prop

abbrev X := ContinuousLinearMap.fst ℝ ℝ ℝ
abbrev Y := ContinuousLinearMap.snd ℝ ℝ ℝ

lemma left (p q : Plane) :
    fderiv ℝ (group.mul p) q = X.prod (exp p.1 • Y) := by
  have hx : HasFDerivAt (@Prod.fst ℝ ℝ) X q := hasFDerivAt_fst
  have hy : HasFDerivAt (@Prod.snd ℝ ℝ) Y q := hasFDerivAt_snd
  exact ((hx.const_add p.1).prodMk ((hy.const_mul (exp p.1)).const_add p.2)).fderiv

lemma right (p q : Plane) :
    determinant (fderiv ℝ (fun r => group.mul r q) p) = 1 := by
  have hx : HasFDerivAt (@Prod.fst ℝ ℝ) X p := hasFDerivAt_fst
  have hy : HasFDerivAt (@Prod.snd ℝ ℝ) Y p := hasFDerivAt_snd
  change determinant (fderiv ℝ (fun r : Plane =>
    (r.1 + q.1, (@Prod.snd ℝ ℝ + fun y : Plane => exp y.1 * q.2) r)) p) = 1
  rw [((hx.add_const q.1).prodMk (hy.add (hx.exp.mul_const q.2))).fderiv]
  simp [determinant, X, Y, e₁, e₂]

def biv : MultiplicativeBivector group where
  coeff p := exp p.1 - 1
  smooth_coeff := by fun_prop
  multiplicative p q := by
    rw [left, right]
    simp [group, op, determinant, X, Y, e₁, e₂, exp_add]
    ring

def form : OneForm := fun p => exp (-p.1) • Y

lemma invariant : SmoothLeftInvariant group form := by
  refine ⟨?_, ?_, ?_⟩
  · simp [form, Y, e₁]
    fun_prop
  · simp [form, Y, e₂]
    fun_prop
  · intro p q v
    rw [left]
    simp [form, group, op, Y, exp_add, exp_neg]
    field_simp

lemma constant {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (x y : ℝ) :
    f x = f y :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) x y

lemma incomplete : ¬ Complete (fun p => sharp (biv.coeff p) (form p)) := by
  intro h
  obtain ⟨c, hc, hd⟩ := h (-1, 0)
  let f := fun t => (exp (c t).1 - 1) * exp t
  have hf : ∀ t, HasDerivAt f 0 t := by
    intro t
    have dx : HasDerivAt (fun s => (c s).1)
        (-(exp (c t).1 - 1) * exp (-(c t).1)) t := by
      simpa [X, Function.comp_def, sharp, biv, form, Y, e₂] using
        (X.hasFDerivAt.comp_hasDerivAt t (hd t))
    have d := (dx.exp.sub_const 1).mul (Real.hasDerivAt_exp t)
    have hz : exp (c t).1 * (-(exp (c t).1 - 1) * exp (-(c t).1)) * exp t +
        (exp (c t).1 - 1) * exp t = 0 := by
      rw [exp_neg]
      field_simp
      ring
    rw [hz] at d
    exact d
  have eq := constant hf (-1) 0
  simp [f, hc, exp_neg] at eq
  have hp := exp_pos (c (-1)).1
  have ht := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
  field_simp at eq
  linarith

lemma nonham : ¬ Hamiltonian biv (fun p => sharp (biv.coeff p) (form p)) := by
  rintro ⟨H, hs, he⟩
  have dh := hs.differentiable (by simp)
  have parts (x y : ℝ) (hx : 0 < x) :
      fderiv ℝ H (x,y) e₁ = 0 ∧ fderiv ℝ H (x,y) e₂ = exp (-x) := by
    have hn : exp x - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr hx))
    have h := he (x,y)
    simp [sharp, biv, form, Y, e₁, e₂] at h
    exact ⟨h.2.resolve_left hn, h.1.resolve_right (by intro hz; apply hn; linarith)⟩
  have hor (y t : ℝ) : HasDerivAt (fun s => H (exp s, y)) 0 t := by
    have dc : HasDerivAt (fun s => (exp s, y)) (exp t • e₁) t := by
      simpa [e₁] using (Real.hasDerivAt_exp t).prodMk (hasDerivAt_const t y)
    have d := (dh (exp t,y)).hasFDerivAt.comp_hasDerivAt t dc
    rw [map_smul, (parts _ _ (exp_pos t)).1, smul_zero] at d
    exact d
  have vert (t : ℝ) : HasDerivAt (fun y => H (exp t,y)) (exp (-(exp t))) 0 := by
    have dc : HasDerivAt (fun y : ℝ => (exp t,y)) e₂ 0 :=
      (hasDerivAt_const (0 : ℝ) (exp t)).prodMk (hasDerivAt_id' 0)
    rw [← (parts _ 0 (exp_pos t)).2]
    exact (dh (exp t,0)).hasFDerivAt.comp_hasDerivAt 0 dc
  have eq : (fun y => H (exp 0,y)) = (fun y => H (exp 1,y)) :=
    funext fun y => constant (hor y) 0 1
  have d := vert 0
  rw [eq] at d
  have h := d.unique (vert 1)
  simp at h
  exact (ne_of_lt (Real.one_lt_exp_iff.mpr (show (0 : ℝ) < 1 by norm_num))) h

end Dressing

theorem OMA.solution : type_of% @OMA.S_mo_72587.main :=
  ⟨Dressing.group, Dressing.biv, Dressing.form, Dressing.invariant,
    Dressing.incomplete, Dressing.nonham⟩
