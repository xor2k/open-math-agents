import OMAStatements.S_arxiv_2609_18613

open OMA.S_arxiv_2609_18613

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_18613.main := by
  intro β₁ β₂ hβ₁ hβ₂
  let δ := min (β₁ - 1) (β₂ - β₁)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hβ₁) (sub_pos.mpr hβ₂)
  have hthreshold : 1 ≤ (30 : ℝ) ^ δ⁻¹ :=
    Real.one_le_rpow (by norm_num) (inv_nonneg.mpr hδ.le)
  refine ⟨(30 : ℝ) ^ δ⁻¹, hthreshold, ?_⟩
  intro N hN a ha
  have hN₁ : 1 ≤ N := hthreshold.trans hN
  have hNpos : 0 < N := zero_lt_one.trans_le hN₁
  have hNδ : 30 ≤ N ^ δ :=
    (Real.rpow_inv_le_iff_of_pos (by norm_num) hNpos.le hδ).mp hN
  let x := N ^ (β₁ - 1)
  let y := N ^ (β₂ - 1)
  have hx : 30 ≤ x :=
    hNδ.trans (Real.rpow_le_rpow_of_exponent_le hN₁ (min_le_left _ _))
  have hz : 30 ≤ N ^ (β₂ - β₁) :=
    hNδ.trans (Real.rpow_le_rpow_of_exponent_le hN₁ (min_le_right _ _))
  have hxy : 30 * x ≤ y := calc
    30 * x ≤ N ^ (β₂ - β₁) * x := mul_le_mul_of_nonneg_right hz (by positivity)
    _ = y := by
      dsimp [x, y]
      rw [← Real.rpow_add hNpos]
      ring_nf
  have hy : 30 ≤ y := le_trans (by linarith only [hx]) hxy

  let c := β₁ * a ^ (β₁ - 1) * (β₂ * a ^ (β₂ - 1))
  have hc : 0 ≤ c := by
    have hβ₁pos : 0 < β₁ := zero_lt_one.trans hβ₁
    have hβ₂pos : 0 < β₂ := hβ₁pos.trans hβ₂
    positivity
  -- The rows are scaled copies of the Vandermonde rows at 1, x, and y.
  have hdet : (linearization β₁ β₂ a (N * a) (N * N * a)).det =
      c * ((x - 1) * (y - 1) * (y - x)) := by
    simp [linearization, Matrix.det_fin_three, c, x, y, Real.mul_rpow,
      hNpos.le, ha.le, mul_nonneg hNpos.le hNpos.le]
    ring
  have hdiag : β₁ * β₂ * (N * a) ^ (β₁ - 1) * (N * N * a) ^ (β₂ - 1) =
      c * (x * y * y) := by
    simp [c, x, y, Real.mul_rpow, hNpos.le, ha.le, mul_nonneg hNpos.le hNpos.le]
    ring

  have hx' : (29 / 30 : ℝ) * x ≤ x - 1 := by linarith only [hx]
  have hy' : (29 / 30 : ℝ) * y ≤ y - 1 := by linarith only [hy]
  have hxy' : (29 / 30 : ℝ) * y ≤ y - x := by linarith only [hxy]
  have hx₀ : 0 ≤ (29 / 30 : ℝ) * x := by positivity
  have hy₀ : 0 ≤ (29 / 30 : ℝ) * y := by positivity
  have hprod :
      ((29 / 30 : ℝ) * x) * ((29 / 30 : ℝ) * y) * ((29 / 30 : ℝ) * y) ≤
        (x - 1) * (y - 1) * (y - x) :=
    mul_le_mul (mul_le_mul hx' hy' hy₀ (hx₀.trans hx')) hxy' hy₀
      (mul_nonneg (hx₀.trans hx') (hy₀.trans hy'))
  rw [hdiag, hdet]
  calc
    (9 / 10 : ℝ) * (c * (x * y * y)) ≤ (29 / 30 : ℝ)^3 * (c * (x * y * y)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = c * (((29 / 30 : ℝ) * x) * ((29 / 30 : ℝ) * y) * ((29 / 30 : ℝ) * y)) := by
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod hc
