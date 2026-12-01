import OMAStatements.S_mo_154533

open Complex Filter MeasureTheory Topology

private theorem norm_gamma_le_gamma_re {z : ℂ} (hz : 0 < z.re) :
    ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, GammaIntegral, Real.Gamma_eq_integral hz]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    norm_cpow_eq_rpow_re_of_pos ht]
  simp

private noncomputable def contour (y : ℝ) : ℂ := ↑(-(1 / 2) : ℝ) + (y : ℂ) * I

private theorem continuous_contour : Continuous contour :=
  continuous_const.add (continuous_ofReal.mul continuous_const)

private theorem gamma_contour_bound (y : ℝ) :
    ‖Gamma (contour y)‖ ≤ (4 * Real.Gamma (3 / 2)) * (1 + y ^ 2)⁻¹ := by
  let z := contour y
  have hre : z.re = -(1 / 2) := by simp [z, contour]
  have him : z.im = y := by simp [z, contour]
  have hz : z ≠ 0 := by
    intro h
    rw [h, zero_re] at hre
    norm_num at hre
  have hz₁ : z + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hre] at this
    norm_num at this
  have hnorm : ‖z + 1‖ = ‖z‖ := by
    have hsq : ‖z + 1‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm]
      simp [Complex.normSq_apply, hre, him]
      ring
    nlinarith [norm_nonneg (z + 1), norm_nonneg z]
  have hsq : ‖z‖ ^ 2 = 1 / 4 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hbound := norm_gamma_le_gamma_re (z := z + 1 + 1) (by simp [hre]; norm_num)
  rw [Complex.Gamma_add_one _ hz₁, Complex.Gamma_add_one _ hz,
    norm_mul, norm_mul, hnorm, ← mul_assoc, ← pow_two, hsq] at hbound
  have hgamma : (z + 1 + 1).re = 3 / 2 := by simp [hre]; norm_num
  rw [hgamma] at hbound
  change ‖Gamma z‖ ≤ _
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).2
  nlinarith [norm_nonneg (Gamma z), sq_nonneg y]

private theorem continuous_gamma_contour : Continuous (fun y => Gamma (contour y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply (continuousAt_Gamma _ ?_).comp continuous_contour.continuousAt
  intro m hm
  have h := congrArg Complex.re hm
  simp [contour] at h
  cases m with
  | zero => norm_num at h
  | succ n => push_cast at h; linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The constant function on the contour of real part `-1/2` gives a vanishing limit. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154533.main) := by
  intro hmain
  have hgrowth (s : ℂ) : ‖(1 : ℂ)‖ < 2 * Real.exp (Real.pi / 2 * |s.im|) := by
    rw [norm_one]
    have h := Real.one_le_exp (show 0 ≤ Real.pi / 2 * |s.im| by positivity)
    linarith
  have hclaim := hmain (fun _ => 1) Set.univ (-(3 / 4)) (-(1 / 4)) 2
    isOpen_univ isConnected_univ (differentiableOn_const 1) (Set.mem_univ _)
    (Set.subset_univ _) (by norm_num) (fun s _ _ => hgrowth s)
    (-(1 / 2)) (by norm_num) (by norm_num)
  let k := (1 / (2 * Real.pi) : ℂ)
  let g (x : ℝ) := k * ∫ y : ℝ, Gamma (contour y) * (x : ℂ) ^ (-contour y)
  have hOne : Tendsto g (𝓝[>] 0) (𝓝 1) := by
    simpa [g, k, contour] using hclaim
  let bound (y : ℝ) := (4 * Real.Gamma (3 / 2)) * (1 + y ^ 2)⁻¹
  have hbound_integrable : Integrable bound := integrable_inv_one_add_sq.const_mul _
  have hbound (x : ℝ) (hx : 0 < x) : ‖g x‖ ≤ ‖k‖ * (∫ y, bound y) * Real.sqrt x := by
    let f (y : ℝ) := Gamma (contour y) * (x : ℂ) ^ (-contour y)
    have hcontinuous : Continuous f := by
      have : NeZero (x : ℂ) := ⟨ofReal_ne_zero.mpr hx.ne'⟩
      exact continuous_gamma_contour.mul ((continuous_const_cpow _).comp continuous_contour.neg)
    have hmajor (y : ℝ) : ‖f y‖ ≤ bound y * Real.sqrt x := by
      have hnorm : ‖(x : ℂ) ^ (-contour y)‖ = Real.sqrt x := by
        rw [norm_cpow_eq_rpow_re_of_pos hx, Real.sqrt_eq_rpow]
        simp [contour]
      change ‖Gamma (contour y) * (x : ℂ) ^ (-contour y)‖ ≤ _
      rw [norm_mul, hnorm]
      exact mul_le_mul_of_nonneg_right (gamma_contour_bound y) (Real.sqrt_nonneg x)
    have hmajor_integrable := hbound_integrable.mul_const (Real.sqrt x)
    have hf : Integrable f :=
      hmajor_integrable.mono' hcontinuous.aestronglyMeasurable (Eventually.of_forall hmajor)
    change ‖k * (∫ y, f y)‖ ≤ _
    rw [norm_mul, mul_assoc, ← integral_mul_const]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm f).trans
      (integral_mono hf.norm hmajor_integrable hmajor)) (norm_nonneg k)
  have hZero : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun x => ‖k‖ * (∫ y, bound y) * Real.sqrt x)
      (Eventually.of_forall fun x => norm_nonneg (g x)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact hbound x hx
    · simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds |>.const_mul (‖k‖ * (∫ y, bound y))
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact one_ne_zero (tendsto_nhds_unique hOne hZero)
