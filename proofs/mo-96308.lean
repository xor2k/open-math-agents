import OMAStatements.S_mo_96308

namespace OMA.P_mo_96308

open Filter Polynomial Real Set
open scoped Matrix Topology

noncomputable section

/-- Polynomially weighted sine and cosine with a flat envelope at zero. -/
private def damped (p q : ℝ[X]) (t : ℝ) : ℝ :=
  (p.eval t⁻¹ * expNegInvGlue t) * sin t⁻¹ +
    (q.eval t⁻¹ * expNegInvGlue t) * cos t⁻¹

private lemma tendsto_damped_zero (p q : ℝ[X]) :
    Tendsto (damped p q) (𝓝 0) (𝓝 0) := by
  have bounded_mul (r : ℝ[X]) (u : ℝ → ℝ) (hu : ∀ t, |u t| ≤ 1) :
      Tendsto (fun t ↦ (r.eval t⁻¹ * expNegInvGlue t) * u t) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t ↦ ‖r.eval t⁻¹ * expNegInvGlue t‖) ?_
      (by simpa using (expNegInvGlue.tendsto_polynomial_inv_mul_zero r).norm)
    intro t
    rw [norm_mul, Real.norm_eq_abs (u t)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hu t)
  unfold damped
  simpa only [add_zero] using (bounded_mul p _ (fun t ↦ abs_sin_le_one _)).add
    (bounded_mul q _ (fun t ↦ abs_cos_le_one _))

private lemma hasDerivAt_damped (p q : ℝ[X]) (t : ℝ) :
    HasDerivAt (damped p q)
      (damped (X ^ 2 * (p - p.derivative + q)) (X ^ 2 * (q - q.derivative - p)) t) t := by
  by_cases ht : t = 0
  · subst t
    simp only [damped, expNegInvGlue.zero, mul_zero, zero_mul, add_zero] at ⊢
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_damped_zero (p * X) (q * X)).mono_left inf_le_left).congr fun t ↦ ?_
    simp only [damped, eval_mul, eval_X, expNegInvGlue.zero, mul_zero, zero_mul,
      add_zero, slope_def_field, sub_zero, div_eq_mul_inv]
    ring
  · have hs := (hasDerivAt_inv ht).sin
    have hc := (hasDerivAt_inv ht).cos
    have hp := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p t
    have hq := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul q t
    refine ((hp.mul hs).add (hq.mul hc)).congr_deriv ?_
    simp only [damped, eval_mul, eval_pow, eval_X, eval_add, eval_sub, inv_pow]
    ring

private lemma contDiff_damped (m : ℕ) (p q : ℝ[X]) : ContDiff ℝ m (damped p q) := by
  induction m generalizing p q with
  | zero =>
    have hd : Differentiable ℝ (damped p q) := fun t ↦
      (hasDerivAt_damped p q t).differentiableAt
    exact contDiff_zero.mpr hd.continuous
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_damped p q t).differentiableAt,
      by simp, ?_⟩
    rw [show deriv (damped p q) = _ from funext fun t ↦ (hasDerivAt_damped p q t).deriv]
    exact ih _ _

private def f : ℝ → ℝ := damped 1 0
private def g (t : ℝ) : ℝ := expNegInvGlue t ^ 2
private def q (t : ℝ) : ℝ := f t ^ 2 + g t ^ 2
private def s (t : ℝ) : ℝ := Real.sqrt (1 + q t)

private lemma contDiff_f (m : ℕ) : ContDiff ℝ m f := contDiff_damped m 1 0

private lemma contDiff_g (m : ℕ) : ContDiff ℝ m g :=
  expNegInvGlue.contDiff.pow 2

private lemma pos_s (t : ℝ) : 0 < s t := by
  apply Real.sqrt_pos.2
  unfold q
  positivity

private lemma sq_s (t : ℝ) : s t ^ 2 = 1 + q t := by
  apply Real.sq_sqrt
  unfold q
  positivity

private lemma contDiff_s (m : ℕ) : ContDiff ℝ m s := by
  have hq : ContDiff ℝ m q := ((contDiff_f m).pow 2).add ((contDiff_g m).pow 2)
  exact (contDiff_const.add hq).sqrt (fun t ↦ by unfold q; positivity)

private def sphereMatrix (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ) + b * Complex.I, c * Complex.I;
      c * Complex.I, (a : ℂ) - b * Complex.I]

/-- Normalize the identity plus `I` times the Hermitian matrix with entries `f, g, g, -f`. -/
private def family (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  sphereMatrix (1 / s t) (f t / s t) (g t / s t)

private lemma contDiff_family (m : ℕ) (i j : Fin 2) :
    ContDiff ℝ m (fun t ↦ family t i j) := by
  have ha : ContDiff ℝ m (fun t ↦ ((1 / s t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.div (contDiff_s m) (fun t ↦ (pos_s t).ne'))
  have hb : ContDiff ℝ m (fun t ↦ ((f t / s t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((contDiff_f m).div (contDiff_s m) (fun t ↦ (pos_s t).ne'))
  have hc : ContDiff ℝ m (fun t ↦ ((g t / s t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((contDiff_g m).div (contDiff_s m) (fun t ↦ (pos_s t).ne'))
  fin_cases i <;> fin_cases j <;> dsimp [family, sphereMatrix] <;> fun_prop

private lemma sphereMatrix_unitary (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    sphereMatrix a b c ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [sphereMatrix, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;> nlinarith

private lemma family_unitary (t : ℝ) : family t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply sphereMatrix_unitary
  have hs := (pos_s t).ne'
  field_simp
  rw [sq_s]
  unfold q
  ring

private lemma im_sq_of_root (a b c : ℝ) (z : ℂ)
    (hz : (sphereMatrix a b c).charpoly.eval z = 0) : z.im ^ 2 = b ^ 2 + c ^ 2 := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_two] at hz
  simp [sphereMatrix, Matrix.scalar_apply] at hz
  have hRe := congrArg Complex.re hz
  have hIm := congrArg Complex.im hz
  simp [Complex.mul_re, Complex.mul_im] at hRe hIm
  have hprod : (z.re - a) * z.im = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hre | him
  · rw [sub_eq_zero.mp hre] at hRe
    nlinarith
  · rw [him] at hRe ⊢
    nlinarith [sq_nonneg (z.re - a), sq_nonneg b, sq_nonneg c]

private lemma at_crossing {t : ℝ} (hsin : sin t⁻¹ = 0) (hcos : cos t⁻¹ = 1) :
    f t = 0 ∧ deriv f t ^ 2 = g t * (t⁻¹) ^ 4 := by
  constructor
  · simp [f, damped, hsin]
  · rw [show deriv f t = _ from (hasDerivAt_damped 1 0 t).deriv]
    simp [damped, g, hsin, hcos]
    ring

private lemma exists_crossing {δ M : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioo 0 δ, sin t⁻¹ = 0 ∧ cos t⁻¹ = 1 ∧ M < (t⁻¹) ^ 4 := by
  let L := max δ⁻¹ (max M 1)
  have hp : 0 < 2 * π := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (L / (2 * π))
  have hy : L < (n : ℝ) * (2 * π) := (div_lt_iff₀ hp).mp hn
  have hy₁ : 1 < (n : ℝ) * (2 * π) :=
    ((le_max_right M 1).trans (le_max_right δ⁻¹ _)).trans_lt hy
  have hy₀ : 0 < (n : ℝ) * (2 * π) := zero_lt_one.trans hy₁
  refine ⟨((n : ℝ) * (2 * π))⁻¹, ⟨inv_pos.mpr hy₀, ?_⟩, ?_⟩
  · exact (inv_lt_comm₀ hy₀ hδ).mpr ((le_max_left δ⁻¹ _).trans_lt hy)
  · rw [inv_inv]
    refine ⟨?_, cos_nat_mul_two_pi n, ?_⟩
    · simpa only [zero_add, sin_zero] using sin_add_nat_mul_two_pi 0 n
    · exact ((le_max_left M 1).trans (le_max_right δ⁻¹ _)).trans_lt <|
        hy.trans_le (le_self_pow₀ hy₁.le (by decide : 4 ≠ 0))

private lemma iteratedDeriv_two_square {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u t) :
    iteratedDeriv 2 (fun x ↦ u x ^ 2) t =
      2 * (deriv u t ^ 2 + u t * iteratedDeriv 2 u t) := by
  simp only [pow_two]
  rw [iteratedDeriv_fun_mul hu hu]
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one]
  ring

/-- At a zero of `f`, the first two derivatives of the square identity force a curvature bound. -/
private lemma second_deriv_at_crossing {u : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hu : ContDiffAt ℝ 2 u t)
    (he : (fun x ↦ u x ^ 2) =ᶠ[𝓝 t] (fun x ↦ f x ^ 2 + g x ^ 2))
    (hsin : sin t⁻¹ = 0) (hcos : cos t⁻¹ = 1) :
    (t⁻¹) ^ 4 ≤ |iteratedDeriv 2 u t| + |iteratedDeriv 2 g t| := by
  obtain ⟨hf₀, hf₁⟩ := at_crossing hsin hcos
  have hg₀ : 0 < g t := pow_pos (expNegInvGlue.pos_of_pos ht) _
  have hf := (contDiff_f 2).contDiffAt (x := t)
  have hg := (contDiff_g 2).contDiffAt (x := t)
  have h₀ := he.eq_of_nhds
  rw [hf₀, zero_pow (by decide : 2 ≠ 0), zero_add] at h₀
  have h₁ := he.deriv_eq
  rw [deriv_fun_add (hf.pow 2 |>.differentiableAt (by decide))
      (hg.pow 2 |>.differentiableAt (by decide)),
    deriv_fun_pow (hu.differentiableAt (by decide)),
    deriv_fun_pow (hf.differentiableAt (by decide)),
    deriv_fun_pow (hg.differentiableAt (by decide))] at h₁
  simp [hf₀] at h₁
  have h₂ := he.iteratedDeriv_eq 2
  rw [iteratedDeriv_fun_add (hf.pow 2) (hg.pow 2),
    iteratedDeriv_two_square hu, iteratedDeriv_two_square hf,
    iteratedDeriv_two_square hg, hf₀, hf₁] at h₂
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₀ with heq | heq
  · have hd : deriv u t = deriv g t := by
      rw [heq] at h₁
      apply mul_left_cancel₀ hg₀.ne'
      linear_combination h₁ / 2
    have hh : (t⁻¹) ^ 4 = iteratedDeriv 2 u t - iteratedDeriv 2 g t := by
      rw [heq, hd] at h₂
      apply mul_left_cancel₀ hg₀.ne'
      linear_combination -h₂ / 2
    rw [hh]
    linarith [le_abs_self (iteratedDeriv 2 u t), neg_le_abs (iteratedDeriv 2 g t)]
  · have hd : deriv u t = -deriv g t := by
      rw [heq] at h₁
      apply mul_left_cancel₀ hg₀.ne'
      linear_combination -h₁ / 2
    have hh : (t⁻¹) ^ 4 = -iteratedDeriv 2 u t - iteratedDeriv 2 g t := by
      rw [heq, hd] at h₂
      apply mul_left_cancel₀ hg₀.ne'
      linear_combination -h₂ / 2
    rw [hh]
    linarith [neg_le_abs (iteratedDeriv 2 u t), neg_le_abs (iteratedDeriv 2 g t)]

private lemma no_smooth_square_root {ε : ℝ} (hε : 0 < ε) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Ioo (-ε) ε))
    (he : ∀ t ∈ Ioo (-ε) ε, u t ^ 2 = q t) : False := by
  have hg : ContDiffOn ℝ 2 g (Ioo (-ε) ε) := (contDiff_g 2).contDiffOn
  have nhds0 : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩
  have continuous_second {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Ioo (-ε) ε)) :
      ContinuousAt (iteratedDeriv 2 v) 0 := by
    have hd : ContDiffOn ℝ 1 (deriv v) (Ioo (-ε) ε) :=
      hv.deriv_of_isOpen isOpen_Ioo (by norm_num)
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt nhds0
  let B (t : ℝ) := |iteratedDeriv 2 u t| + |iteratedDeriv 2 g t|
  have hB : ContinuousAt B 0 := (continuous_second hu).abs.add (continuous_second hg).abs
  have hev : ∀ᶠ t in 𝓝 0, B t < B 0 + 1 :=
    hB.tendsto (gt_mem_nhds (lt_add_one (B 0)))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hev.and nhds0)
  obtain ⟨t, ht, hsin, hcos, hlarge⟩ := exists_crossing (M := B 0 + 1) hδ
  have hmem : t ∈ Metric.ball 0 δ := by
    simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2
  have ⟨hbound, hin⟩ := hball hmem
  have hnear : Ioo (-ε) ε ∈ 𝓝 t := isOpen_Ioo.mem_nhds hin
  have heq : (fun x ↦ u x ^ 2) =ᶠ[𝓝 t] (fun x ↦ f x ^ 2 + g x ^ 2) :=
    mem_of_superset hnear (fun x hx ↦ he x hx)
  exact (not_lt_of_ge (second_deriv_at_crossing ht.1 (hu.contDiffAt hnear) heq hsin hcos))
    (hbound.trans hlarge)

private lemma sin_sq_of_charpoly {θ : Fin 2 → ℝ → ℝ} {t : ℝ}
    (h : (family t).charpoly =
      ∏ i, (X - C (Complex.exp (Complex.I * (θ i t : ℂ))))) :
    (s t * sin (θ 0 t)) ^ 2 = q t := by
  let z := Complex.exp (Complex.I * (θ 0 t : ℂ))
  have hr : (family t).charpoly.eval z = 0 := by
    rw [h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) (by simp [z])
  have hi := im_sq_of_root (1 / s t) (f t / s t) (g t / s t) z hr
  have him : z.im = sin (θ 0 t) := by
    simp [z, Complex.exp_im, Complex.mul_re, Complex.mul_im]
  rw [him] at hi
  unfold q
  field_simp [(pos_s t).ne'] at hi
  linear_combination hi

end

end OMA.P_mo_96308

open OMA.P_mo_96308 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96308.main) := by
  intro h
  obtain ⟨ε, hε, θ, hθ, hpoly⟩ := h 2 family contDiff_family family_unitary 0
  apply no_smooth_square_root hε (u := fun t ↦ s t * Real.sin (θ 0 t))
  · have hθ₀ := hθ 0 2
    rw [zero_sub, zero_add] at hθ₀
    exact (contDiff_s 2).contDiffOn.mul hθ₀.sin
  · intro t ht
    apply sin_sq_of_charpoly
    exact hpoly t (by simpa only [zero_sub, zero_add] using ht)
