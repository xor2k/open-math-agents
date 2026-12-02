import OMAStatements.S_mo_394715

/-!
# Failure of power decay for the three-dimensional truncated resolvent

The kernel in MathOverflow question 394715 has modulus tending to
`1 / (4 * π * |x - y|)` off the diagonal along `z = t + i` as `t → ∞`.
The Fourier multiplier yields a lower bound directly. Cube exponentials
with two integer coordinates and frequencies on a sphere of radius `2 * N`
give `N ^ 2` orthonormal tests. At energy `4 * π ^ 2 * (2 * N) ^ 2`
and imaginary part `4 * π ^ 2 * N`, each image has norm at least `c / N`.
-/

open MeasureTheory Complex Set Filter FourierTransform OMA.S_mo_394715
open scoped FourierTransform InnerProductSpace ENNReal Topology ContDiff

noncomputable section

namespace OMA.P_mo_394715

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev H := Lp (α := E) ℂ 2
private abbrev Q : Set E := unitCube (0 : Fin 3 → ℤ)
private abbrev J : Set ℝ := Icc 0 1

private lemma mem_cube (x : E) : x ∈ Q ↔ ∀ i, x i ∈ J := by
  simp [unitCube, Set.mem_Icc]

private lemma measurable_cube : MeasurableSet Q := by
  have heq : Q = ⋂ i : Fin 3, (fun x : E => x i) ⁻¹' J := by
    ext x
    simp [mem_cube]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable measurableSet_Icc

private lemma volume_cube : volume Q = 1 := by
  have heq : Q = WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin 3 => J) := by
    ext x
    change x ∈ Q ↔ WithLp.ofLp x ∈ Set.pi univ (fun _ : Fin 3 => J)
    rw [mem_cube, Set.mem_pi]
    simp
  rw [heq, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    ((MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet)]
  change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  simp [Real.volume_Icc]

private def phase (t : ℝ) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * I) * (t : ℂ))

private lemma continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

@[simp] private lemma phase_zero : phase 0 = 1 := by simp [phase]

private lemma phase_add (t s : ℝ) : phase (t + s) = phase t * phase s := by
  simp [phase, mul_add, Complex.exp_add]

@[simp] private lemma norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma conj_phase (t : ℝ) : (starRingEnd ℂ) (phase t) = phase (-t) := by
  rw [phase, phase, ← Complex.exp_conj]
  simp [mul_assoc, mul_neg, neg_mul, map_ofNat]

private lemma phase_sum (a : Fin 3 → ℝ) : phase (∑ i, a i) = ∏ i, phase (a i) := by
  simp [phase, Finset.mul_sum, Complex.exp_sum]

private def modeFn (k : E) : E → ℂ :=
  Q.indicator (fun x => phase ⟪x, k⟫_ℝ)

private lemma memLp_modeFn (p : ℝ≥0∞) (k : E) : MemLp (modeFn k) p volume := by
  have hc : Continuous (fun x : E => ⟪x, k⟫_ℝ) := by fun_prop
  refine (memLp_indicator_const p measurable_cube (1 : ℝ) (Or.inr (by simp [volume_cube]))).mono'
    ((continuous_phase.comp hc).aestronglyMeasurable.indicator measurable_cube) ?_
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ Q <;> simp [modeFn, hx]

private def mode (k : E) : H := (memLp_modeFn 2 k).toLp (modeFn k)

private lemma mode_ae (k : E) : (mode k : E → ℂ) =ᵐ[volume] modeFn k :=
  (memLp_modeFn 2 k).coeFn_toLp

private lemma inner_coords (x k : E) : ⟪x, k⟫_ℝ = ∑ i, k i * x i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

private lemma integral_cube_phase (k : E) :
    (∫ x in Q, phase ⟪x, k⟫_ℝ) = ∏ i, ∫ t in J, phase (k i * t) := by
  let f : Fin 3 → ℝ → ℂ := fun i => J.indicator (fun t => phase (k i * t))
  rw [← integral_indicator measurable_cube]
  have heq : modeFn k = fun x => ∏ i, f i (x i) := by
    funext x
    by_cases hx : x ∈ Q
    · simp [modeFn, hx, f, inner_coords, phase_sum, (mem_cube x).mp hx]
    · have hnot : ∃ i, x i ∉ J := by simpa [mem_cube, not_forall] using hx
      obtain ⟨i, hi⟩ := hnot
      simp only [modeFn, indicator_of_notMem hx]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi])
  change (∫ x, modeFn k x) = _
  rw [heq]
  calc
    (∫ x : E, ∏ i, f i (x i)) =
        ∫ x : Fin 3 → ℝ, ∏ i, f i (x i) :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
        (fun x => ∏ i, f i (x i))
    _ = ∏ i, ∫ t, f i t := integral_fintype_prod_volume_eq_prod f
    _ = _ := by simp [f, integral_indicator measurableSet_Icc]

private lemma integral_phase_int (a : ℤ) (ha : a ≠ 0) :
    (∫ t in J, phase ((a : ℝ) * t)) = 0 := by
  let c : ℂ := (a : ℂ) * (2 * (Real.pi : ℂ) * I)
  have hc : c ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast ha)
      (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  have heq (t : ℝ) : phase ((a : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    simp only [phase, c, ofReal_mul, ofReal_intCast]
    congr 1
    ring
  simp_rw [heq]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex hc]
  simp [c, Complex.exp_int_mul_two_pi_mul_I]

private lemma inner_mode (k l : E) :
    ⟪mode k, mode l⟫_ℂ = ∫ x in Q, phase ⟪x, l - k⟫_ℝ := by
  rw [L2.inner_def, ← integral_indicator measurable_cube]
  apply integral_congr_ae
  filter_upwards [mode_ae k, mode_ae l] with x hk hl
  by_cases hx : x ∈ Q
  · rw [hk, hl]
    simp only [modeFn, indicator_of_mem hx, RCLike.inner_apply, conj_phase, ← phase_add,
      inner_add_right, inner_neg_right, sub_eq_add_neg]
  · simp [hk, hl, modeFn, hx]

private def shellFrequency {N : ℕ} (a : Fin N × Fin N) : E :=
  WithLp.toLp 2 ![(a.1.val : ℝ), (a.2.val : ℝ),
    Real.sqrt ((2 * (N : ℝ)) ^ 2 - (a.1.val : ℝ) ^ 2 - (a.2.val : ℝ) ^ 2)]

private lemma norm_shellFrequency {N : ℕ} (a : Fin N × Fin N) :
    ‖shellFrequency a‖ = 2 * (N : ℝ) := by
  have ha : (a.1.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast a.1.isLt.le
  have hb : (a.2.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast a.2.isLt.le
  have hs : 0 ≤ (2 * (N : ℝ)) ^ 2 - (a.1.val : ℝ) ^ 2 - (a.2.val : ℝ) ^ 2 := by
    have h₁ := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ (N : ℝ) + a.1.val by positivity)
    have h₂ := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ (N : ℝ) + a.2.val by positivity)
    nlinarith
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  change Real.sqrt (‖(a.1.val : ℝ)‖ ^ 2 + ‖(a.2.val : ℝ)‖ ^ 2 +
    ‖Real.sqrt ((2 * (N : ℝ)) ^ 2 - (a.1.val : ℝ) ^ 2 - (a.2.val : ℝ) ^ 2)‖ ^ 2) = _
  simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs]
  have heq : (a.1.val : ℝ) ^ 2 + (a.2.val : ℝ) ^ 2 +
      ((2 * (N : ℝ)) ^ 2 - (a.1.val : ℝ) ^ 2 - (a.2.val : ℝ) ^ 2) =
      (2 * (N : ℝ)) ^ 2 := by ring
  rw [heq, Real.sqrt_sq (by positivity)]

private lemma orthonormal_shell (N : ℕ) :
    Orthonormal ℂ (fun a : Fin N × Fin N => mode (shellFrequency a)) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  rw [inner_mode]
  by_cases hab : a = b
  · subst b
    simp [integral_const, measureReal_def, volume_cube]
  · rw [if_neg hab, integral_cube_phase]
    have hz (i : Fin 3) (r : ℤ) (hr : r ≠ 0)
        (heq : (shellFrequency b - shellFrequency a) i = (r : ℝ)) :
        ∏ j, (∫ t in J, phase ((shellFrequency b - shellFrequency a) j * t)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [heq, integral_phase_int r hr]
    by_cases h₁ : a.1 = b.1
    · have h₂ : (b.2.val : ℤ) ≠ (a.2.val : ℤ) := by
        intro heq
        have hval : b.2.val = a.2.val := by exact_mod_cast heq
        exact hab (Prod.ext h₁ (Fin.ext hval.symm))
      refine hz 1 ((b.2.val : ℤ) - a.2.val) (sub_ne_zero.mpr h₂) ?_
      simp [shellFrequency]
    · have h₂ : (b.1.val : ℤ) ≠ (a.1.val : ℤ) := by
        intro heq
        have hval : b.1.val = a.1.val := by exact_mod_cast heq
        exact h₁ (Fin.ext hval.symm)
      refine hz 0 ((b.1.val : ℤ) - a.1.val) (sub_ne_zero.mpr h₂) ?_
      simp [shellFrequency]

private lemma integrable_modeFn (k : E) : Integrable (modeFn k) :=
  memLp_one_iff_integrable.mp (memLp_modeFn 1 k)

private lemma continuous_fourierIntegral {f : E → ℂ} (hf : Integrable f) : Continuous (𝓕 f) := by
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

/-- The Plancherel transform agrees almost everywhere with the Fourier integral of each mode. -/
private lemma fourier_mode_ae (k : E) :
    ((𝓕 (mode k) : H) : E → ℂ) =ᵐ[volume] 𝓕 (modeFn k) := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (mode k) : H)).locallyIntegrable (by norm_num))
    (continuous_fourierIntegral (integrable_modeFn k)).locallyIntegrable
  intro g hg hs
  have hc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  let G : SchwartzMap E ℂ := hs'.toSchwartzMap hc
  have hdist :
      Lp.toTemperedDistribution (𝓕 (mode k) : H) G =
        (∫ x, (𝓕 G) x • modeFn k x) := by
    rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [mode_ae k] with x hx
    rw [hx]
  have hswap :
      (∫ x, G x • 𝓕 (modeFn k) x) = ∫ x, (𝓕 G) x • modeFn k x := by
    simpa [SchwartzMap.fourier_coe, Real.fourier_eq, VectorFourier.fourierIntegral,
      LinearMap.flip_apply] using
      (VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ E) Real.continuous_fourierChar (innerSL ℝ).continuous₂
        G.integrable (integrable_modeFn k)).symm
  rw [Lp.toTemperedDistribution_apply, ← hswap] at hdist
  change (∫ x, (g x : ℂ) • ((𝓕 (mode k) : H) : E → ℂ) x) =
    (∫ x, (g x : ℂ) • 𝓕 (modeFn k) x) at hdist
  simpa only [smul_eq_mul, Complex.real_smul] using hdist

private lemma fourier_modeFn_eq_integral (k w : E) :
    𝓕 (modeFn k) w = ∫ x in Q, phase ⟪x, k - w⟫_ℝ := by
  rw [Real.fourier_eq', ← integral_indicator measurable_cube]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have hphase : Complex.exp (↑(-2 * Real.pi * ⟪x, w⟫_ℝ) * I) = phase (-⟪x, w⟫_ℝ) := by
    simp only [phase, ofReal_mul, ofReal_neg, ofReal_ofNat]
    congr 1
    ring
  change Complex.exp (↑(-2 * Real.pi * ⟪x, w⟫_ℝ) * I) • modeFn k x =
    Q.indicator (fun y => phase ⟪y, k - w⟫_ℝ) x
  by_cases hx : x ∈ Q
  · simp only [hphase, smul_eq_mul, modeFn, indicator_of_mem hx, ← phase_add,
      inner_sub_right]
    congr 1
    ring
  · simp [modeFn, hx]

private lemma fourier_modeFn_shift (k w : E) :
    𝓕 (modeFn k) w = 𝓕 (modeFn 0) (w - k) := by
  rw [fourier_modeFn_eq_integral, fourier_modeFn_eq_integral, zero_sub, neg_sub]

private lemma fourier_modeFn_zero : 𝓕 (modeFn 0) (0 : E) = 1 := by
  rw [fourier_modeFn_eq_integral]
  simp [integral_const, measureReal_def, volume_cube]

private lemma exists_fourier_ball :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ x ∈ Metric.ball (0 : E) r, (1 / 2 : ℝ) ≤ ‖𝓕 (modeFn 0) x‖ := by
  have hcont := (continuous_fourierIntegral (integrable_modeFn 0)).norm
  have hgt : (1 / 2 : ℝ) < ‖𝓕 (modeFn 0) (0 : E)‖ := by norm_num [fourier_modeFn_zero]
  have hevent : ∀ᶠ x in 𝓝 (0 : E), (1 / 2 : ℝ) < ‖𝓕 (modeFn 0) x‖ :=
    hcont.continuousAt.eventually (Ioi_mem_nhds hgt)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hevent
  exact ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _, fun x hx =>
    (hball x (Metric.ball_subset_ball (min_le_left _ _) hx)).le⟩

private def spectralScale : ℝ := 4 * Real.pi ^ 2

private lemma spectralScale_pos : 0 < spectralScale := by
  unfold spectralScale
  positivity

private def spectralParameter (N : ℕ) : ℂ :=
  ⟨spectralScale * (2 * (N : ℝ)) ^ 2, spectralScale * (N : ℝ)⟩

private def denom (z : ℂ) (ξ : E) : ℂ :=
  ((spectralScale * ‖ξ‖ ^ 2 : ℝ) : ℂ) - z

private lemma symbol_eq (z : ℂ) (ξ : E) : resolventSymbol z ξ = (denom z ξ)⁻¹ := rfl

@[simp] private lemma denom_im (z : ℂ) (ξ : E) : (denom z ξ).im = -z.im := by
  simp only [denom, sub_im, ofReal_im, zero_sub]

@[simp] private lemma denom_re (z : ℂ) (ξ : E) :
    (denom z ξ).re = spectralScale * ‖ξ‖ ^ 2 - z.re := by
  simp only [denom, sub_re, ofReal_re]

private lemma denom_ne_zero {z : ℂ} (hz : 0 < z.im) (ξ : E) : denom z ξ ≠ 0 := by
  intro h
  have heq := congrArg Complex.im h
  simp at heq
  exact hz.ne' heq

private lemma symbol_im_nonneg {z : ℂ} (hz : 0 < z.im) (ξ : E) :
    0 ≤ (resolventSymbol z ξ).im := by
  rw [symbol_eq, inv_im, denom_im, neg_neg]
  exact div_nonneg hz.le (normSq_nonneg _)

private lemma mulResolvent_ae {z : ℂ} (hz : 0 < z.im) (f : H) :
    (mulResolvent z f : E → ℂ) =ᵐ[volume] fun ξ => resolventSymbol z ξ * f ξ := by
  have hcont : Continuous (denom z) := by unfold denom; fun_prop
  have hsym : Continuous (resolventSymbol z : E → ℂ) := by
    change Continuous (fun ξ : E => (denom z ξ)⁻¹)
    exact hcont.inv₀ (denom_ne_zero hz)
  have h : MemLp (fun ξ => resolventSymbol z ξ * f ξ) 2 volume := by
    refine ((Lp.memLp f).const_mul ((z.im⁻¹ : ℝ) : ℂ)).mono
      (hsym.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun ξ => ?_
    have hden : z.im ≤ ‖denom z ξ‖ := by
      simpa [abs_of_pos hz] using (abs_im_le_norm (denom z ξ))
    have hsym_le : ‖resolventSymbol z ξ‖ ≤ z.im⁻¹ := by
      rw [symbol_eq, norm_inv]
      exact (inv_le_inv₀ (hz.trans_le hden) hz).2 hden
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hz.le)]
    exact mul_le_mul_of_nonneg_right hsym_le (norm_nonneg _)
  rw [mulResolvent, dif_pos h]
  exact h.coeFn_toLp

private lemma mulCube_ae (g : H) :
    (mulCube 0 g : E → ℂ) =ᵐ[volume] Q.indicator g := by
  have h : MemLp (Q.indicator g) 2 volume := MemLp.indicator measurable_cube (Lp.memLp g)
  rw [mulCube, dif_pos h]
  exact h.coeFn_toLp

private lemma mulCube_mode (k : E) : mulCube 0 (mode k) = mode k := by
  apply Lp.ext
  filter_upwards [mulCube_ae (mode k), mode_ae k] with x hx hmode
  by_cases h : x ∈ Q <;> simp [hx, hmode, h, modeFn]

private lemma inner_mulCube (k : E) (g : H) :
    ⟪mode k, mulCube 0 g⟫_ℂ = ⟪mode k, g⟫_ℂ := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mode_ae k, mulCube_ae g] with x hk hg
  by_cases h : x ∈ Q
  · rw [hg, indicator_of_mem h]
  · simp [hk, hg, modeFn, h]

private lemma inner_truncated (z : ℂ) (k : E) :
    ⟪mode k, truncatedResolvent 0 0 z (mode k)⟫_ℂ =
      ⟪𝓕 (mode k), mulResolvent z (𝓕 (mode k))⟫_ℂ := by
  rw [truncatedResolvent, mulCube_mode, inner_mulCube, ← Lp.inner_fourier_eq,
    fourier_fourierInv_eq]

private lemma quadratic_form {z : ℂ} (hz : 0 < z.im) (k : E) :
    let f : E → ℝ := fun ξ => (resolventSymbol z ξ).im * ‖𝓕 (modeFn k) ξ‖ ^ 2
    Integrable f ∧ (∫ ξ, f ξ) =
      (⟪mode k, truncatedResolvent 0 0 z (mode k)⟫_ℂ).im := by
  dsimp only
  let F : H := 𝓕 (mode k)
  let G : H := mulResolvent z F
  have heq : (fun ξ : E => (⟪F ξ, G ξ⟫_ℂ).im) =ᵐ[volume]
      (fun ξ => (resolventSymbol z ξ).im * ‖𝓕 (modeFn k) ξ‖ ^ 2) := by
    filter_upwards [mulResolvent_ae hz F, fourier_mode_ae k] with ξ hG hF
    change F ξ = 𝓕 (modeFn k) ξ at hF
    change G ξ = resolventSymbol z ξ * F ξ at hG
    rw [RCLike.inner_apply, hG, mul_assoc, mul_conj, mul_im, ofReal_im, ofReal_re,
      mul_zero, zero_add, normSq_eq_norm_sq, hF]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) F G).im.congr heq, ?_⟩
  rw [inner_truncated, L2.inner_def]
  change (∫ ξ, (resolventSymbol z ξ).im * ‖𝓕 (modeFn k) ξ‖ ^ 2) =
    (∫ ξ, ⟪F ξ, G ξ⟫_ℂ).im
  rw [← integral_congr_ae heq]
  exact integral_im (L2.integrable_inner (𝕜 := ℂ) F G)

private lemma parameter_im_pos {N : ℕ} (hN : 0 < N) : 0 < (spectralParameter N).im := by
  exact mul_pos spectralScale_pos (by exact_mod_cast hN)

private lemma symbol_im_shell {N : ℕ} (hN : 0 < N) (k ξ : E)
    (hk : ‖k‖ = 2 * (N : ℝ)) (hξ : ‖ξ - k‖ ≤ 1) :
    (26 * (spectralScale * (N : ℝ)))⁻¹ ≤ (resolventSymbol (spectralParameter N) ξ).im := by
  have hn : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdiff : |‖ξ‖ - 2 * (N : ℝ)| ≤ 1 := by
    have h₁ := (norm_sub_norm_le ξ k).trans hξ
    have h₂ := norm_sub_norm_le k ξ
    rw [norm_sub_rev k ξ] at h₂
    rw [hk] at h₁ h₂
    exact abs_le.mpr ⟨by linarith, h₁⟩
  have hsum : |‖ξ‖ + 2 * (N : ℝ)| ≤ 5 * (N : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    linarith [(abs_le.mp hdiff).2]
  have hsq : |‖ξ‖ ^ 2 - (2 * (N : ℝ)) ^ 2| ≤ 5 * (N : ℝ) := by
    calc
      _ = |(‖ξ‖ - 2 * (N : ℝ)) * (‖ξ‖ + 2 * (N : ℝ))| := by congr 1; ring
      _ = |‖ξ‖ - 2 * (N : ℝ)| * |‖ξ‖ + 2 * (N : ℝ)| := abs_mul _ _
      _ ≤ 1 * (5 * (N : ℝ)) := mul_le_mul hdiff hsum (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  let b : ℝ := spectralScale * (N : ℝ)
  have hb : 0 < b := parameter_im_pos hN
  have hre : |(denom (spectralParameter N) ξ).re| ≤ 5 * b := by
    rw [denom_re]
    change |spectralScale * ‖ξ‖ ^ 2 - spectralScale * (2 * (N : ℝ)) ^ 2| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos spectralScale_pos]
    calc
      _ ≤ spectralScale * (5 * (N : ℝ)) := mul_le_mul_of_nonneg_left hsq spectralScale_pos.le
      _ = _ := by dsimp [b]; ring
  have hnorm : normSq (denom (spectralParameter N) ξ) ≤ 26 * b ^ 2 := by
    rw [normSq_apply, denom_im]
    change (denom (spectralParameter N) ξ).re * (denom (spectralParameter N) ξ).re +
      (-b) * (-b) ≤ _
    have h₁ := (abs_le.mp hre).1
    have h₂ := (abs_le.mp hre).2
    have h := mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤
      5 * b + (denom (spectralParameter N) ξ).re by linarith)
    nlinarith
  rw [symbol_eq, inv_im, denom_im, neg_neg]
  change (26 * b)⁻¹ ≤ b / normSq (denom (spectralParameter N) ξ)
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity)
    (normSq_pos.mpr (denom_ne_zero (parameter_im_pos hN) ξ))]
  nlinarith only [hnorm]

private lemma volume_ball_translate (k : E) (r : ℝ) :
    volume (Metric.ball k r) = volume (Metric.ball (0 : E) r) := by
  have hpre : (fun x : E => k + x) ⁻¹' Metric.ball k r = Metric.ball 0 r := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  rw [← hpre, (measurePreserving_add_left (volume : Measure E) k).measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet]

private lemma lower_bound_mode {r : ℝ} (hr : r ≤ 1)
    (hball : ∀ x ∈ Metric.ball (0 : E) r, (1 / 2 : ℝ) ≤ ‖𝓕 (modeFn 0) x‖)
    {N : ℕ} (hN : 0 < N) (a : Fin N × Fin N) :
    (volume.real (Metric.ball (0 : E) r) / (104 * spectralScale)) / (N : ℝ) ≤
      ‖truncatedResolvent 0 0 (spectralParameter N) (mode (shellFrequency a))‖ := by
  let k := shellFrequency a
  let z := spectralParameter N
  let f : E → ℝ := fun ξ => (resolventSymbol z ξ).im * ‖𝓕 (modeFn k) ξ‖ ^ 2
  let c : ℝ := (26 * (spectralScale * (N : ℝ)))⁻¹ * (1 / 2 : ℝ) ^ 2
  have hz : 0 < z.im := parameter_im_pos hN
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨hf, hform⟩ := quadratic_form hz k
  change Integrable f at hf
  change (∫ ξ, f ξ) = _ at hform
  have hconst : (∫ ξ in Metric.ball k r, c) =
      (volume.real (Metric.ball (0 : E) r) / (104 * spectralScale)) / (N : ℝ) := by
    rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, measureReal_def,
      volume_ball_translate, ← measureReal_def]
    dsimp [c]
    field_simp [spectralScale_pos.ne', hN'.ne']
    ring
  rw [← hconst]
  calc
    (∫ ξ in Metric.ball k r, c) ≤ ∫ ξ in Metric.ball k r, f ξ := by
      apply setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hf.integrableOn
        Metric.isOpen_ball.measurableSet
      intro ξ hξ
      have hdist : ‖ξ - k‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hξ
      have hzero : ξ - k ∈ Metric.ball (0 : E) r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hdist
      have hW := symbol_im_shell hN k ξ (norm_shellFrequency a) (hdist.le.trans hr)
      have hF : (1 / 2 : ℝ) ≤ ‖𝓕 (modeFn k) ξ‖ := by
        rw [fourier_modeFn_shift]
        exact hball _ hzero
      exact mul_le_mul hW (pow_le_pow_left₀ (by norm_num) hF 2) (by positivity)
        (symbol_im_nonneg hz ξ)
    _ ≤ ∫ ξ, f ξ := setIntegral_le_integral hf
      (Filter.Eventually.of_forall fun ξ => mul_nonneg (symbol_im_nonneg hz ξ) (sq_nonneg _))
    _ = (⟪mode k, truncatedResolvent 0 0 z (mode k)⟫_ℂ).im := hform
    _ ≤ ‖⟪mode k, truncatedResolvent 0 0 z (mode k)⟫_ℂ‖ := Complex.im_le_norm _
    _ ≤ ‖truncatedResolvent 0 0 z (mode k)‖ := by
      have hnorm : ‖mode k‖ = 1 := (orthonormal_shell N).norm_eq_one a
      simpa only [hnorm, one_mul] using
        (norm_inner_le_norm (𝕜 := ℂ) (mode k) (truncatedResolvent 0 0 z (mode k)))

private lemma uniform_lower_bound :
    ∃ B > (0 : ℝ), ∀ N : ℕ, 0 < N →
      B ^ 2 ≤ ∑ a : Fin N × Fin N,
        ‖truncatedResolvent 0 0 (spectralParameter N) (mode (shellFrequency a))‖ ^ 2 := by
  obtain ⟨r, hr, hr₁, hball⟩ := exists_fourier_ball
  let B : ℝ := volume.real (Metric.ball (0 : E) r) / (104 * spectralScale)
  have hvol : 0 < volume.real (Metric.ball (0 : E) r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) hr).ne' measure_ball_lt_top.ne
  have hB : 0 < B := div_pos hvol (mul_pos (by norm_num) spectralScale_pos)
  refine ⟨B, hB, fun N hN => ?_⟩
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  calc
    B ^ 2 = ∑ _a : Fin N × Fin N, (B / (N : ℝ)) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      field_simp [hN'.ne']
    _ ≤ _ := Finset.sum_le_sum fun a _ =>
      pow_le_pow_left₀ (div_nonneg hB.le hN'.le) (lower_bound_mode hr₁ hball hN a) 2

end OMA.P_mo_394715

open OMA.P_mo_394715 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394715.main) := by
  intro h
  obtain ⟨C, -, α, hα, hHS⟩ := h 3 (by decide) (by decide) 0 0
  obtain ⟨B, hB, hB_bound⟩ := uniform_lower_bound
  have hnorm : Tendsto (fun N : ℕ => ‖spectralParameter N‖) atTop atTop := by
    apply tendsto_atTop_mono (fun N => Complex.im_le_norm (spectralParameter N))
    exact tendsto_natCast_atTop_atTop.const_mul_atTop spectralScale_pos
  have hlim : Tendsto (fun N : ℕ => (C * ‖spectralParameter N‖ ^ (-α)) ^ 2) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop hα).comp hnorm).const_mul C).pow 2
  have hle : ∀ᶠ N : ℕ in atTop, B ^ 2 ≤ (C * ‖spectralParameter N‖ ^ (-α)) ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hz : ¬ (0 ≤ (spectralParameter N).re ∧ (spectralParameter N).im = 0) :=
      fun hp => (parameter_im_pos hN).ne' hp.2
    exact (hB_bound N hN).trans
      (hHS (spectralParameter N) hz (Fin N × Fin N) _ (orthonormal_shell N))
  exact (not_le_of_gt (sq_pos_of_pos hB)) (ge_of_tendsto hlim hle)
