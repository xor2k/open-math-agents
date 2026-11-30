import OMAStatements.S_mo_481881
import Mathlib



/-!
The theorem is reduced to two analytic lemmas, both proved below:
* re_nonpos: every eigenvalue has real part ≤ 0. Energy identity: multiply the equation by
  conj f and integrate over [0,1/2] and [1/2,1] (f is C¹, f' is C¹ on each half), integrate by
  parts with the Neumann conditions: λ ∫|f|² = -ε² ∫|f'|² + i ∫ V |f|², so
  Re λ ∫|f|² = -ε² ∫|f'|² ≤ 0, and ∫|f|² > 0 since f is continuous and nonzero somewhere.
* exists_eigen_near: for every η > 0 and all small ε > 0 there is an eigenvalue with real
  part ≥ -η. Route: on [0,1/2] f = cosh(a x), on [1/2,1] f = c cosh(b (1-x)) with
  a² = (λ - i)/ε², b² = (λ + i)/ε²; C¹ matching at 1/2 is a tanh(a/2) = -b tanh(b/2).
  A root with Re λ ≥ -25 ε² comes from the maximum modulus principle applied to 1/H for the
  matching function H on a unit disc of perturbations a = iπ + δ.
The assembly (sSup squeezed between -η and 0) is proved below.
-/

namespace OMA.P_mo_481881

open OMA.S_mo_481881

open Complex

lemma hs_half (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) (p q : ℝ) (hpq : p ≤ q) (c : ℂ)
    (hode : ∀ x ∈ Set.Ioo p q, HasDerivAt (deriv f) (c * f x) x) :
    (starRingEnd ℂ) (f q) * deriv f q - (starRingEnd ℂ) (f p) * deriv f p =
      ((∫ x in p..q, ‖deriv f x‖ ^ 2 : ℝ) : ℂ) + c * ((∫ x in p..q, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  have hfc : Continuous f := hf.continuous
  have hdc : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have key : ∫ x in p..q, ((starRingEnd ℂ) (deriv f x) * deriv f x +
      (starRingEnd ℂ) (f x) * (c * f x)) =
      (starRingEnd ℂ) (f q) * deriv f q - (starRingEnd ℂ) (f p) * deriv f p := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
    · exact ((Complex.continuous_conj.comp hfc).mul hdc).continuousOn
    · intro x hx
      have h1 : HasDerivAt (fun y => (starRingEnd ℂ) (f y)) ((starRingEnd ℂ) (deriv f x)) x :=
        (hdiff x).hasDerivAt.star
      exact h1.mul (hode x hx)
    · apply Continuous.intervalIntegrable
      exact ((Complex.continuous_conj.comp hdc).mul hdc).add
        ((Complex.continuous_conj.comp hfc).mul (continuous_const.mul hfc))
  rw [← key]
  have e1 : ∀ x, (starRingEnd ℂ) (deriv f x) * deriv f x +
      (starRingEnd ℂ) (f x) * (c * f x) =
      ((‖deriv f x‖ ^ 2 : ℝ) : ℂ) + c * ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.conj_mul']
    ring
  simp_rw [e1]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  · exact (Complex.continuous_ofReal.comp (hdc.norm.pow 2)).intervalIntegrable _ _
  · exact (continuous_const.mul (Complex.continuous_ofReal.comp (hfc.norm.pow 2))).intervalIntegrable _ _

lemma hs_eigen_of_match (ε : ℝ) (hε : 0 < ε) (a b : ℂ)
    (hb : b ^ 2 = a ^ 2 + 2 * I / (ε : ℂ) ^ 2)
    (hm : b * cosh (a / 2) * (1 - exp (-b)) + a * sinh (a / 2) * (1 + exp (-b)) = 0)
    (hE : 1 + exp (-b) ≠ 0) :
    IsEigen ε (I + (ε : ℂ) ^ 2 * a ^ 2) := by
  set E := exp (-b) with hEdef
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  let FL : ℂ → ℂ := fun z => (1 + E) * cosh (a * z)
  let FL' : ℂ → ℂ := fun z => (1 + E) * (a * sinh (a * z))
  let FR : ℂ → ℂ := fun z => cosh (a / 2) * (exp (-b * (z - 1 / 2)) + exp (b * (z - 3 / 2)))
  let FR' : ℂ → ℂ := fun z =>
    cosh (a / 2) * (-b * exp (-b * (z - 1 / 2)) + b * exp (b * (z - 3 / 2)))
  have dFL : ∀ z, HasDerivAt FL (FL' z) z := by
    intro z
    have h := (((hasDerivAt_id' z).const_mul a).ccosh).const_mul (1 + E)
    refine h.congr_deriv ?_
    simp only [FL']; ring
  have dFL' : ∀ z, HasDerivAt FL' (a ^ 2 * FL z) z := by
    intro z
    have h := ((((hasDerivAt_id' z).const_mul a).csinh).const_mul a).const_mul (1 + E)
    refine h.congr_deriv ?_
    simp only [FL]; ring
  have dFR : ∀ z, HasDerivAt FR (FR' z) z := by
    intro z
    have h1 := (((hasDerivAt_id' z).sub_const (1 / 2 : ℂ)).const_mul (-b)).cexp
    have h2 := (((hasDerivAt_id' z).sub_const (3 / 2 : ℂ)).const_mul b).cexp
    have h := (h1.add h2).const_mul (cosh (a / 2))
    refine h.congr_deriv ?_
    simp only [FR']; ring
  have dFR' : ∀ z, HasDerivAt FR' (b ^ 2 * FR z) z := by
    intro z
    have h1 := ((((hasDerivAt_id' z).sub_const (1 / 2 : ℂ)).const_mul (-b)).cexp).const_mul (-b)
    have h2 := ((((hasDerivAt_id' z).sub_const (3 / 2 : ℂ)).const_mul b).cexp).const_mul b
    have h := (h1.add h2).const_mul (cosh (a / 2))
    refine h.congr_deriv ?_
    simp only [FR]; ring
  have hval : FL (1 / 2 : ℝ) = FR (1 / 2 : ℝ) := by
    simp only [FL, FR]
    push_cast
    have e1 : -b * ((1 : ℂ) / 2 - 1 / 2) = 0 := by ring
    have e2 : b * ((1 : ℂ) / 2 - 3 / 2) = -b := by ring
    have e3 : a * ((1 : ℂ) / 2) = a / 2 := by ring
    rw [e1, e2, exp_zero, e3, ← hEdef]
    ring
  have hder : FL' (1 / 2 : ℝ) = FR' (1 / 2 : ℝ) := by
    simp only [FL', FR']
    push_cast
    have e1 : -b * ((1 : ℂ) / 2 - 1 / 2) = 0 := by ring
    have e2 : b * ((1 : ℂ) / 2 - 3 / 2) = -b := by ring
    have e3 : a * ((1 : ℂ) / 2) = a / 2 := by ring
    rw [e1, e2, exp_zero, e3, ← hEdef]
    linear_combination hm
  let f : ℝ → ℂ := fun x => if x ≤ 1 / 2 then FL x else FR x
  let k : ℝ → ℂ := fun x => if x ≤ 1 / 2 then FL' x else FR' x
  have hfk : ∀ x, HasDerivAt f (k x) x := by
    intro x
    rcases lt_trichotomy x (1 / 2) with hx | hx | hx
    · have hk : k x = FL' x := if_pos hx.le
      rw [hk]
      apply ((dFL x).comp_ofReal).congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds hx] with y hy
      exact if_pos hy.le
    · subst hx
      have hk : k (1 / 2) = FL' (1 / 2 : ℝ) := if_pos le_rfl
      rw [hk]
      have h1 : HasDerivWithinAt f (FL' (1 / 2 : ℝ)) (Set.Iic (1 / 2)) (1 / 2) := by
        apply ((dFL _).comp_ofReal).hasDerivWithinAt.congr
        · intro y hy; exact if_pos hy
        · exact if_pos le_rfl
      have h2 : HasDerivWithinAt f (FL' (1 / 2 : ℝ)) (Set.Ici (1 / 2)) (1 / 2) := by
        rw [hder]
        apply ((dFR _).comp_ofReal).hasDerivWithinAt.congr
        · intro y hy
          rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with h | h
          · subst h; simp only [f, if_pos le_rfl]; exact hval
          · exact if_neg (not_le.mpr h)
        · simp only [f, if_pos le_rfl]; exact hval
      have := h1.union h2
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
      exact this
    · have hk : k x = FR' x := if_neg (not_le.mpr hx)
      rw [hk]
      apply ((dFR x).comp_ofReal).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact if_neg (not_le.mpr hy)
  have hdf : deriv f = k := funext fun x => (hfk x).deriv
  have hkc : Continuous k := by
    apply Continuous.if_le
    · exact (continuous_iff_continuousAt.mpr fun z => (dFL' z).continuousAt).comp
        Complex.continuous_ofReal
    · exact (continuous_iff_continuousAt.mpr fun z => (dFR' z).continuousAt).comp
        Complex.continuous_ofReal
    · exact continuous_id
    · exact continuous_const
    · intro x hx; rw [hx]; exact hder
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_one_iff_deriv, hdf]
    exact ⟨fun x => (hfk x).differentiableAt, hkc⟩
  · intro x hx hx2
    rw [hdf]
    rcases lt_or_gt_of_ne hx2 with h | h
    · have hV : V x = 1 := by unfold V; rw [if_pos h]
      have hfx : f x = FL x := if_pos h.le
      rw [hV, hfx]
      have := ((dFL' x).comp_ofReal).congr_of_eventuallyEq
        (show k =ᶠ[nhds x] fun y : ℝ => FL' y by
          filter_upwards [eventually_lt_nhds h] with y hy
          exact if_pos hy.le)
      refine this.congr_deriv ?_
      rw [eq_div_iff (pow_ne_zero 2 hε0)]
      push_cast
      ring
    · have hV : V x = -1 := by unfold V; rw [if_neg (not_lt.mpr h.le)]
      have hfx : f x = FR x := if_neg (not_le.mpr h)
      rw [hV, hfx]
      have := ((dFR' x).comp_ofReal).congr_of_eventuallyEq
        (show k =ᶠ[nhds x] fun y : ℝ => FR' y by
          filter_upwards [eventually_gt_nhds h] with y hy
          exact if_neg (not_le.mpr hy))
      refine this.congr_deriv ?_
      rw [eq_div_iff (pow_ne_zero 2 hε0), hb]
      push_cast
      field_simp
      ring
  · rw [hdf]
    show (if (0 : ℝ) ≤ 1 / 2 then FL' (0 : ℝ) else FR' (0 : ℝ)) = 0
    rw [if_pos (by norm_num)]
    simp [FL']
  · rw [hdf]
    show (if (1 : ℝ) ≤ 1 / 2 then FL' (1 : ℝ) else FR' (1 : ℝ)) = 0
    rw [if_neg (by norm_num)]
    simp only [FR']
    push_cast
    have e1 : -b * ((1 : ℂ) - 1 / 2) = b * (1 - 3 / 2) := by ring
    rw [e1]
    ring
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    show (if (0 : ℝ) ≤ 1 / 2 then FL (0 : ℝ) else FR (0 : ℝ)) ≠ 0
    rw [if_pos (by norm_num)]
    simpa [FL] using hE

noncomputable def hs_beta (ε : ℝ) : ℂ := ((1 / ε : ℝ) : ℂ) * (1 + I)
noncomputable def hs_a (δ : ℂ) : ℂ := I * (Real.pi : ℂ) + δ
noncomputable def hs_w (ε : ℝ) (δ : ℂ) : ℂ := hs_a δ ^ 2 / hs_beta ε ^ 2
noncomputable def hs_r (ε : ℝ) (δ : ℂ) : ℂ := (1 + hs_w ε δ) ^ ((2 : ℂ)⁻¹)
noncomputable def hs_b (ε : ℝ) (δ : ℂ) : ℂ := hs_beta ε * hs_r ε δ
noncomputable def hs_H (ε : ℝ) (δ : ℂ) : ℂ :=
  hs_b ε δ * cosh (hs_a δ / 2) * (1 - exp (-hs_b ε δ)) +
    hs_a δ * sinh (hs_a δ / 2) * (1 + exp (-hs_b ε δ))

lemma hs_sqrt (w : ℂ) : ((1 + w) ^ ((2 : ℂ)⁻¹)) ^ 2 = 1 + w ∧
    ‖(1 + w) ^ ((2 : ℂ)⁻¹) - 1‖ ≤ ‖w‖ := by
  set r := (1 + w) ^ ((2 : ℂ)⁻¹) with hr
  have h2 : r ^ 2 = 1 + w := by
    rw [hr]; exact_mod_cast Complex.cpow_nat_inv_pow (1 + w) (n := 2) two_ne_zero
  refine ⟨h2, ?_⟩
  have hre : 0 ≤ r.re := by rw [hr, Complex.cpow_inv_two_re]; exact Real.sqrt_nonneg _
  have hn : 1 ≤ ‖r + 1‖ := by
    have := Complex.re_le_norm (r + 1)
    simp only [add_re, one_re] at this
    linarith
  have hprod : ‖r - 1‖ * ‖r + 1‖ = ‖w‖ := by
    rw [← norm_mul]; congr 1; linear_combination h2
  nlinarith [norm_nonneg (r - 1)]

lemma hs_beta_sq (ε : ℝ) (hε : 0 < ε) : hs_beta ε ^ 2 = 2 * I / (ε : ℂ) ^ 2 := by
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  unfold hs_beta
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma hs_b_sq (ε : ℝ) (hε : 0 < ε) (δ : ℂ) :
    hs_b ε δ ^ 2 = hs_a δ ^ 2 + 2 * I / (ε : ℂ) ^ 2 := by
  have hb2 := hs_beta_sq ε hε
  have hne : hs_beta ε ^ 2 ≠ 0 := by
    rw [hb2]
    have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    simp [hε0, I_ne_zero]
  unfold hs_b hs_r
  rw [mul_pow, (hs_sqrt (hs_w ε δ)).1, hs_w, mul_add, mul_one, mul_div_cancel₀ _ hne, hb2]
  ring

lemma hs_bnd (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (δ : ℂ) (hδ : ‖δ‖ ≤ 1) :
    ‖hs_a δ‖ ≤ 5 ∧ ‖hs_w ε δ‖ ≤ 1 / 1000 ∧ 100 ≤ (hs_b ε δ).re ∧
      ‖exp (-hs_b ε δ)‖ ≤ 1 / 100 := by
  have ha : ‖hs_a δ‖ ≤ 5 := by
    unfold hs_a
    calc ‖I * (Real.pi : ℂ) + δ‖ ≤ ‖I * (Real.pi : ℂ)‖ + ‖δ‖ := norm_add_le _ _
      _ = Real.pi + ‖δ‖ := by simp [abs_of_pos Real.pi_pos]
      _ ≤ 5 := by linarith [Real.pi_le_four]
  have hw : ‖hs_w ε δ‖ ≤ 1 / 1000 := by
    unfold hs_w
    rw [hs_beta_sq ε hε, norm_div, norm_pow, norm_div, norm_mul, norm_pow]
    simp only [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
      Complex.norm_ofNat, mul_one]
    rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num)]
    have h5 : ‖hs_a δ‖ ^ 2 ≤ 25 := by nlinarith [norm_nonneg (hs_a δ)]
    have he2 : ε ^ 2 ≤ 1 / 40000 := by nlinarith
    nlinarith [sq_nonneg ε, norm_nonneg (hs_a δ)]
  have hr := (hs_sqrt (hs_w ε δ)).2
  have hbeta_re : (hs_beta ε).re = 1 / ε := by simp [hs_beta]
  have hbeta_n : ‖hs_beta ε‖ ≤ 2 / ε := by
    unfold hs_beta
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : ‖(1 : ℂ) + I‖ ≤ 2 := by
      calc ‖(1 : ℂ) + I‖ ≤ ‖(1 : ℂ)‖ + ‖I‖ := norm_add_le _ _
        _ = 2 := by simp; norm_num
    calc 1 / ε * ‖(1 : ℂ) + I‖ ≤ 1 / ε * 2 := by gcongr
      _ = 2 / ε := by ring
  have hbre : 100 ≤ (hs_b ε δ).re := by
    have hsplit : hs_b ε δ = hs_beta ε + hs_beta ε * (hs_r ε δ - 1) := by
      unfold hs_b; ring
    have h1 := Complex.re_le_norm (-(hs_beta ε * (hs_r ε δ - 1)))
    rw [norm_neg, norm_mul] at h1
    have h2 : ‖hs_beta ε‖ * ‖hs_r ε δ - 1‖ ≤ 2 / ε * (1 / 1000) := by
      apply mul_le_mul hbeta_n (hr.trans hw) (norm_nonneg _) (by positivity)
    have h3 : (hs_b ε δ).re = 1 / ε + (hs_beta ε * (hs_r ε δ - 1)).re := by
      rw [hsplit, add_re, hbeta_re]
    rw [neg_re] at h1
    have h4 : 200 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have h5 : 2 / ε * (1 / 1000) = (1 / ε) / 500 := by ring
    rw [h5] at h2
    linarith
  refine ⟨ha, hw, hbre, ?_⟩
  rw [Complex.norm_exp, neg_re]
  have h1 : Real.exp (-(hs_b ε δ).re) ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith)
  have h2 : 101 ≤ Real.exp 100 := by
    have := Real.add_one_le_exp (100 : ℝ); linarith
  have h3 : Real.exp (-100) ≤ 1 / 100 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  linarith

lemma hs_small (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) : ‖sinh z - z‖ ≤ ‖z‖ ^ 2 ∧ ‖cosh z‖ ≤ 2 := by
  have h1 := Complex.norm_exp_sub_one_sub_id_le (x := z) (by linarith)
  have h2 := Complex.norm_exp_sub_one_sub_id_le (x := -z) (by rw [norm_neg]; linarith)
  rw [norm_neg] at h2
  constructor
  · have e : sinh z - z = ((exp z - 1 - z) - (exp (-z) - 1 - -z)) / 2 := by
      have := Complex.two_sinh (x := z)
      linear_combination this / 2
    rw [e, norm_div]
    have := norm_sub_le (exp z - 1 - z) (exp (-z) - 1 - -z)
    simp only [Complex.norm_ofNat]
    linarith
  · have e : cosh z = ((exp z - 1 - z) + (exp (-z) - 1 - -z) + 2) / 2 := by
      have := Complex.two_cosh (x := z)
      linear_combination this / 2
    rw [e, norm_div]
    have := norm_add₃_le (a := exp z - 1 - z) (b := exp (-z) - 1 - -z) (c := (2 : ℂ))
    simp only [Complex.norm_ofNat] at this ⊢
    have : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
    linarith

lemma hs_cosh_a (δ : ℂ) : cosh (hs_a δ / 2) = I * sinh (δ / 2) := by
  have e : hs_a δ / 2 = ((Real.pi : ℂ) / 2) * I + δ / 2 := by unfold hs_a; ring
  rw [e, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two]
  ring

lemma hs_sinh_a (δ : ℂ) : sinh (hs_a δ / 2) = I * cosh (δ / 2) := by
  have e : hs_a δ / 2 = ((Real.pi : ℂ) / 2) * I + δ / 2 := by unfold hs_a; ring
  rw [e, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two]
  ring

lemma hs_H_diff (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (δ : ℂ) (hδ : ‖δ‖ ≤ 1) :
    DifferentiableAt ℂ (hs_H ε) δ := by
  have hwb := (hs_bnd ε hε hε1 δ hδ).2.1
  have ha : Differentiable ℂ hs_a := by unfold hs_a; fun_prop
  have hw : DifferentiableAt ℂ (fun d => 1 + hs_w ε d) δ := by
    unfold hs_w; fun_prop
  have hslit : 1 + hs_w ε δ ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    left
    have := Complex.re_le_norm (-(hs_w ε δ))
    rw [norm_neg, neg_re] at this
    rw [add_re, one_re]
    linarith
  have hr : DifferentiableAt ℂ (hs_r ε) δ := hw.cpow_const hslit
  have hb : DifferentiableAt ℂ (hs_b ε) δ := by
    show DifferentiableAt ℂ (fun d => hs_beta ε * hs_r ε d) δ
    exact (differentiableAt_const _).mul hr
  have ha' : DifferentiableAt ℂ hs_a δ := ha δ
  unfold hs_H
  fun_prop

lemma hs_H_sphere (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (δ : ℂ) (hδ : ‖δ‖ = 1) :
    14 ≤ ‖hs_H ε δ‖ := by
  obtain ⟨ha, -, hbre, hE⟩ := hs_bnd ε hε hε1 δ hδ.le
  have hz : ‖δ / 2‖ = 1 / 2 := by rw [norm_div, hδ]; simp
  obtain ⟨hs, hc⟩ := hs_small (δ / 2) hz.le
  have hS : 1 / 4 ≤ ‖sinh (δ / 2)‖ := by
    have := norm_sub_norm_le (δ / 2) (δ / 2 - sinh (δ / 2))
    rw [sub_sub_cancel, norm_sub_rev, hz] at this
    rw [hz] at hs
    linarith
  have hb : 100 ≤ ‖hs_b ε δ‖ := hbre.trans (Complex.re_le_norm _)
  set E := exp (-hs_b ε δ)
  have h1E : 99 / 100 ≤ ‖1 - E‖ := by
    have := norm_sub_norm_le (1 : ℂ) E
    rw [norm_one] at this
    linarith
  have h1E' : ‖1 + E‖ ≤ 101 / 100 := by
    have := norm_add_le (1 : ℂ) E
    rw [norm_one] at this
    linarith
  unfold hs_H
  rw [hs_cosh_a, hs_sinh_a]
  set X := hs_b ε δ * (I * sinh (δ / 2)) * (1 - E)
  set Y := hs_a δ * (I * cosh (δ / 2)) * (1 + E)
  have hX : 100 * (1 / 4) * (99 / 100) ≤ ‖X‖ := by
    simp only [X, norm_mul, Complex.norm_I, one_mul]
    apply mul_le_mul (mul_le_mul hb hS (by norm_num) (by positivity)) h1E (by norm_num)
      (by positivity)
  have hY : ‖Y‖ ≤ 5 * 2 * (101 / 100) := by
    simp only [Y, norm_mul, Complex.norm_I, one_mul]
    apply mul_le_mul (mul_le_mul ha hc (norm_nonneg _) (by norm_num)) h1E' (norm_nonneg _)
      (by norm_num)
  have := norm_sub_norm_le X (-Y)
  rw [sub_neg_eq_add, norm_neg] at this
  linarith

lemma hs_H_zero (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) : ‖hs_H ε 0‖ ≤ 6 := by
  obtain ⟨ha, -, -, hE⟩ := hs_bnd ε hε hε1 0 (by simp)
  unfold hs_H
  rw [hs_cosh_a, hs_sinh_a]
  simp only [zero_div, Complex.sinh_zero, Complex.cosh_zero, mul_zero, zero_mul, zero_add,
    mul_one, norm_mul, Complex.norm_I]
  have h1E' : ‖1 + exp (-hs_b ε 0)‖ ≤ 101 / 100 := by
    have := norm_add_le (1 : ℂ) (exp (-hs_b ε 0))
    rw [norm_one] at this
    linarith
  calc ‖hs_a 0‖ * ‖1 + exp (-hs_b ε 0)‖ ≤ 5 * (101 / 100) :=
        mul_le_mul ha h1E' (norm_nonneg _) (by norm_num)
    _ ≤ 6 := by norm_num

lemma hs_root (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) :
    ∃ δ : ℂ, ‖δ‖ ≤ 1 ∧ hs_H ε δ = 0 := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  have hd : DifferentiableOn ℂ (fun d => (hs_H ε d)⁻¹) (closure (Metric.ball (0 : ℂ) 1)) := by
    rw [closure_ball _ one_ne_zero]
    intro d hd
    rw [mem_closedBall_zero_iff] at hd
    exact ((hs_H_diff ε hε hε1 d hd).inv (hne d hd)).differentiableWithinAt
  have key := Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
    Metric.isBounded_ball hd.diffContOnCl (C := 1 / 14) (by
      intro z hz
      rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
      have := hs_H_sphere ε hε hε1 z hz
      rw [norm_inv]
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith) (z := 0) (by rw [closure_ball _ one_ne_zero]; simp)
  have h0 := hs_H_zero ε hε hε1
  have hpos : 0 < ‖hs_H ε 0‖ := norm_pos_iff.mpr (hne 0 (by simp))
  rw [norm_inv, inv_le_comm₀ hpos (by norm_num)] at key
  linarith

/-- Energy identity: real parts are nonpositive. -/
lemma re_nonpos (ε : ℝ) (hε : 0 < ε) (lam : ℂ) (h : IsEigen ε lam) : lam.re ≤ 0 := by
  obtain ⟨f, hf, hode, h0, h1, x0, hx0, hfx0⟩ := h
  have hfc : Continuous f := hf.continuous
  have A := hs_half f hf 0 (1 / 2) (by norm_num) ((lam - Complex.I) / (ε : ℂ) ^ 2) (by
    intro x hx
    have hV : V x = 1 := by unfold V; rw [if_pos hx.2]
    have := hode x ⟨hx.1, by linarith [hx.2]⟩ (ne_of_lt hx.2)
    rw [hV] at this
    convert this using 1
    push_cast; ring)
  have B := hs_half f hf (1 / 2) 1 (by norm_num) ((lam + Complex.I) / (ε : ℂ) ^ 2) (by
    intro x hx
    have hV : V x = -1 := by unfold V; rw [if_neg (not_lt.mpr hx.1.le)]
    have := hode x ⟨by linarith [hx.1], hx.2⟩ (ne_of_gt hx.1)
    rw [hV] at this
    convert this using 1
    push_cast; ring)
  rw [h0, h1] at *
  set P1 := ∫ x in (0:ℝ)..(1 / 2), ‖deriv f x‖ ^ 2
  set P2 := ∫ x in (1 / 2 : ℝ)..1, ‖deriv f x‖ ^ 2
  set Q1 := ∫ x in (0:ℝ)..(1 / 2), ‖f x‖ ^ 2
  set Q2 := ∫ x in (1 / 2 : ℝ)..1, ‖f x‖ ^ 2
  have hsum : (0 : ℂ) = (P1 : ℂ) + (P2 : ℂ) + (lam / (ε : ℂ) ^ 2) * ((Q1 + Q2 : ℝ) : ℂ) +
      Complex.I / (ε : ℂ) ^ 2 * ((Q2 - Q1 : ℝ) : ℂ) := by
    have := congrArg₂ (· + ·) A B
    simp only [mul_zero, sub_zero, zero_sub] at this
    push_cast
    linear_combination this
  have hre := congrArg Complex.re hsum
  have hε2 : (ε : ℂ) ^ 2 = ((ε ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hε2] at hre
  simp only [Complex.add_re, Complex.zero_re, Complex.ofReal_re, Complex.div_ofReal_re,
    Complex.mul_re, Complex.div_ofReal_im, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre
  have hP1 : 0 ≤ P1 := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hP2 : 0 ≤ P2 := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hQ : 0 < Q1 + Q2 := by
    simp only [Q1, Q2]
    rw [intervalIntegral.integral_add_adjacent_intervals]
    · apply intervalIntegral.integral_pos (by norm_num) (hfc.norm.pow 2).continuousOn
        (fun _ _ => sq_nonneg _)
      exact ⟨x0, hx0, pow_pos (norm_pos_iff.mpr hfx0) 2⟩
    · exact (hfc.norm.pow 2).intervalIntegrable _ _
    · exact (hfc.norm.pow 2).intervalIntegrable _ _
  have hε2p : 0 < ε ^ 2 := by positivity
  by_contra hcon
  have hc : 0 < lam.re := lt_of_not_ge hcon
  have : 0 < lam.re / ε ^ 2 * (Q1 + Q2) := mul_pos (div_pos hc hε2p) hQ
  simp only [mul_zero, sub_zero, zero_div, zero_mul, add_zero] at hre
  linarith

/-- An eigenvalue close to the imaginary axis. -/
lemma exists_eigen_near (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∃ lam : ℂ, IsEigen ε lam ∧ -η ≤ lam.re := by
  have hc : (0 : ℝ) < min (1 / 200) (η / 25) := lt_min (by norm_num) (by linarith)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds] with ε hε hεc
  have hε0 : 0 < ε := hε
  have hε1 : ε ≤ 1 / 200 := (hεc.trans_le (min_le_left _ _)).le
  have hε2 : ε ≤ η / 25 := (hεc.trans_le (min_le_right _ _)).le
  obtain ⟨δ, hδ, hH⟩ := hs_root ε hε0 hε1
  obtain ⟨ha, -, -, hE⟩ := hs_bnd ε hε0 hε1 δ hδ
  refine ⟨I + (ε : ℂ) ^ 2 * hs_a δ ^ 2, ?_, ?_⟩
  · apply hs_eigen_of_match ε hε0 (hs_a δ) (hs_b ε δ) (hs_b_sq ε hε0 δ) hH
    intro h
    have : exp (-hs_b ε δ) = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hE
    norm_num at hE
  · have hre : (I + (ε : ℂ) ^ 2 * hs_a δ ^ 2).re = ε ^ 2 * (hs_a δ ^ 2).re := by
      rw [Complex.add_re, Complex.I_re, zero_add, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    rw [hre]
    have h1 := Complex.abs_re_le_norm (hs_a δ ^ 2)
    rw [norm_pow] at h1
    have h2 : -(25 : ℝ) ≤ (hs_a δ ^ 2).re := by
      have := neg_abs_le (hs_a δ ^ 2).re
      nlinarith [norm_nonneg (hs_a δ)]
    have h3 : ε ^ 2 ≤ ε := by nlinarith
    nlinarith

end OMA.P_mo_481881

open OMA.P_mo_481881 OMA.S_mo_481881 in
theorem OMA.solution : type_of% @OMA.S_mo_481881.main := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hpos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos, exists_eigen_near (η / 2) (half_pos hη)] with ε hε ⟨lam, hl, hre⟩
  have hbdd : BddAbove ((fun lam : ℂ => lam.re) '' {lam | IsEigen ε lam}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    exact re_nonpos ε hε m hm
  have hne : ((fun lam : ℂ => lam.re) '' {lam | IsEigen ε lam}).Nonempty := ⟨_, lam, hl, rfl⟩
  have h1 : Lsup ε ≤ 0 := by
    apply csSup_le hne
    rintro _ ⟨m, hm, rfl⟩
    exact re_nonpos ε hε m hm
  have h2 : lam.re ≤ Lsup ε := le_csSup hbdd ⟨lam, hl, rfl⟩
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith
