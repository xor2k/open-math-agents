import OMAStatements.S_mo_186083

open MeasureTheory Set OMA.S_mo_186083

-- adapted from `box_int` in proofs/mo-158654.lean
private theorem integral_const_Icc (a b c : ℝ) :
    (∫ _ in Icc a b, c) = max 0 (b - a) * c := by
  rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal',
    smul_eq_mul, max_comm]

theorem OMA.solution : type_of% @OMA.S_mo_186083.main := by
  intro φ hφ hnonneg hsupp hnorm
  have hcφ := hφ.continuous
  have hinterval : (-1 : ℝ) ≤ 1 := by norm_num
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (K := Icc (-1 : ℝ) 1) hcφ.continuousOn
  have hM₀ : 0 ≤ M := (hnonneg 0).trans
    (hM (mem_image_of_mem φ (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num [mem_Icc])))
  have hM_bound (y : ℝ) : φ y ≤ M := by
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · exact hM (mem_image_of_mem φ hy)
    · simpa [hsupp y hy] using hM₀
  obtain ⟨r, hr, hsmall⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 by norm_num) (4 * (M + 1))
  have hr_one : r ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4 * (M + 1) by linarith) hr.le
    linarith

  -- The narrow peak is taller than the plateau, but its convolution is uniformly smaller.
  let tent : ℝ → ℝ := fun z => max 0 (2 - 2 * (|z| / r))
  let plateau : ℝ → ℝ := fun z => min 1 (max 0 (3 - |z - 6|))
  let f : ℝ → ℝ := fun z => max (tent z) (plateau z)
  have hctent : Continuous tent := by unfold tent; fun_prop
  have hcf : Continuous f := by unfold f plateau; fun_prop
  have htent_le (z : ℝ) : tent z ≤ 2 := by
    exact max_le (by norm_num) (by linarith [div_nonneg (abs_nonneg z) hr.le])
  have htent_zero (z : ℝ) (hz : r ≤ |z|) : tent z = 0 := by
    have h : 1 ≤ |z| / r := (le_div_iff₀ hr).2 (by simpa using hz)
    exact max_eq_left (by linarith)
  have hplateau_zero (z : ℝ) (hz : z ≤ 3) : plateau z = 0 := by
    have h : 3 - |z - 6| ≤ 0 := by linarith [neg_le_abs (z - 6)]
    simp [plateau, max_eq_left h]
  have hplateau_one (z : ℝ) (hz : z ∈ Icc (4 : ℝ) 8) : plateau z = 1 := by
    apply min_eq_left
    have h : |z - 6| ≤ 2 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact (by linarith : 1 ≤ 3 - |z - 6|).trans (le_max_right _ _)
  have hf0 : f 0 = 2 := by
    change max (tent 0) (plateau 0) = 2
    rw [hplateau_zero 0 (by norm_num)]
    norm_num [tent]

  have ht_bound (x : ℝ) : mollify φ tent x ≤ 1 := by
    let g : ℝ → ℝ := fun y => φ y * tent (x - y)
    have hg : Continuous g := hcφ.mul (hctent.comp (continuous_const.sub continuous_id))
    have hkernel (y : ℝ) (hy : y ∉ Icc (-1 : ℝ) 1) : g y = 0 := by
      simp [g, hsupp y hy]
    have hpeak (y : ℝ) (hy : y ∉ Icc (x - r) (x + r)) : g y = 0 := by
      have h : r ≤ |x - y| := by
        by_contra! hh
        have ⟨hl, hu⟩ := abs_lt.mp hh
        exact hy ⟨by linarith, by linarith⟩
      simp [g, htent_zero _ h]
    calc
      mollify φ tent x = ∫ y in Icc (-1 : ℝ) 1, g y := by
        rw [integral_Icc_eq_integral_Ioc]
        exact intervalIntegral.integral_of_le hinterval
      _ = ∫ y, g y := setIntegral_eq_integral_of_forall_compl_eq_zero hkernel
      _ = ∫ y in Icc (x - r) (x + r), g y :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hpeak).symm
      _ ≤ ∫ _ in Icc (x - r) (x + r), 2 * M := by
        refine setIntegral_mono_on hg.integrableOn_Icc continuous_const.integrableOn_Icc
          measurableSet_Icc fun y _ => ?_
        exact (mul_le_mul_of_nonneg_left (htent_le _) (hnonneg y)).trans
          (by simpa [mul_comm] using mul_le_mul_of_nonneg_right (hM_bound y) (by norm_num : (0 : ℝ) ≤ 2))
      _ ≤ 1 := by
        rw [integral_const_Icc, max_eq_right (by linarith : 0 ≤ x + r - (x - r))]
        nlinarith

  have hbound (x : ℝ) : mollify φ f x ≤ 1 := by
    by_cases hx : x ≤ 2
    · calc
        mollify φ f x = mollify φ tent x := by
          unfold mollify
          refine intervalIntegral.integral_congr fun y hy => ?_
          rw [uIcc_of_le hinterval] at hy
          have hz : x - y ≤ 3 := by linarith [hy.1]
          change φ y * max (tent (x - y)) (plateau (x - y)) = φ y * tent (x - y)
          rw [hplateau_zero _ hz, max_eq_left (le_max_left _ _)]
        _ ≤ 1 := ht_bound x
    · rw [← hnorm]
      unfold mollify
      refine intervalIntegral.integral_mono_on hinterval
        ((hcφ.mul (hcf.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _)
        (hcφ.intervalIntegrable _ _) fun y hy => ?_
      have hz : r ≤ |x - y| := by linarith [hy.2, le_abs_self (x - y)]
      change φ y * max (tent (x - y)) (plateau (x - y)) ≤ φ y
      rw [htent_zero _ hz]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (max_le zero_le_one (min_le_left _ _)) (hnonneg y)

  have htop (x : ℝ) (hx : x ∈ Icc (5 : ℝ) 7) : mollify φ f x = 1 := by
    unfold mollify
    refine (intervalIntegral.integral_congr fun y hy => ?_).trans hnorm
    rw [uIcc_of_le hinterval] at hy
    have hz : x - y ∈ Icc (4 : ℝ) 8 :=
      ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have hfar : r ≤ |x - y| := by linarith [hz.1, le_abs_self (x - y)]
    change φ y * max (tent (x - y)) (plateau (x - y)) = φ y
    rw [htent_zero _ hfar, hplateau_one _ hz, max_eq_right zero_le_one, mul_one]

  refine ⟨f, hcf, fun z => (le_max_left _ _).trans (le_max_left _ _), ?_,
    5, 7, by norm_num, ?_, ?_⟩
  · intro z hz
    rw [hf0]
    have hp : 0 < |z| / r := div_pos (abs_pos.mpr hz) hr
    exact max_lt (max_lt (by norm_num) (by linarith))
      ((min_le_left _ _).trans_lt (by norm_num))
  · intro x
    rw [htop 5 (by norm_num)]
    exact hbound x
  · intro x
    rw [htop 7 (by norm_num)]
    exact hbound x
