import OMAStatements.S_mo_501476
import Mathlib

open OMA.S_mo_501476 Real Set MeasureTheory

private theorem gamma_three_halves : Gamma (3 / 2 : ℝ) = √π / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Gamma_one_half_eq]
  ring

private theorem gamma_two : Gamma 2 = 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Gamma_add_one one_ne_zero, Gamma_one, mul_one]

private theorem A_two : A 2 = π / 4 := by
  unfold A
  norm_num [gamma_three_halves, gamma_two, ← sqrt_eq_rpow, sq_sqrt pi_nonneg]
  nlinarith [sq_sqrt pi_nonneg]

private theorem Cn_two : Cn 2 = π := by
  norm_num [Cn, gamma_two]

private theorem scale_two (m : ℝ) :
    A 2 ^ (-(1 / 2 : ℝ)) * m ^ (1 / 2 : ℝ) = 2 * m ^ (1 / 2 : ℝ) / √π := by
  rw [A_two, rpow_neg (by positivity), ← sqrt_eq_rpow, sqrt_div pi_nonneg]
  have h4 : √(4 : ℝ) = 2 := by
    convert sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num) using 1
    norm_num
  rw [h4]
  ring

private noncomputable def planeCoords : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem planeCoords_preserving : MeasurePreserving planeCoords :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private theorem first_coord (x : EuclideanSpace ℝ (Fin 2)) : x1 x = x 0 := by
  simp [x1]

private theorem norm_sq_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private def disk (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ‖x‖ ^ 2 < x1 x * L}

private theorem S_two (m : ℝ) (hm : 0 < m) :
    S 2 m = disk (2 * m ^ (1 / 2 : ℝ) / √π) := by
  set L := 2 * m ^ (1 / 2 : ℝ) / √π
  have hL : 0 < L := by dsimp [L]; positivity
  ext x
  simp only [S, disk, mem_ofPred_eq, Nat.cast_ofNat,
    show (1 / (2 : ℝ) - 1) = -(1 / 2) by norm_num,
    show (1 - 1 / (2 : ℝ)) = 1 / 2 by norm_num, mul_assoc, scale_two]
  change (‖x‖ ^ 2 < x1 x * L ∧ 0 ≤ x1 x ∧ x1 x ≤ L) ↔ ‖x‖ ^ 2 < x1 x * L
  refine ⟨And.left, fun hx => ⟨hx, ?_, ?_⟩⟩
  · exact nonneg_of_mul_nonneg_left (le_trans (sq_nonneg ‖x‖) hx.le) hL
  · have hb : (x1 x) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [first_coord, norm_sq_two]
      linarith [sq_nonneg (x 1)]
    by_contra! h
    have hpos : 0 < x1 x := hL.trans h
    nlinarith [mul_pos (sub_pos.mpr h) hpos]

private def angles : Set ℝ := Ioo (-(π / 2)) (π / 2)

private def polarDisk (L : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < L * cos p.2 ∧ p.2 ∈ angles}

private theorem measurableSet_polarDisk (L : ℝ) : MeasurableSet (polarDisk L) := by
  apply MeasurableSet.inter
  · exact measurableSet_lt measurable_const measurable_fst
  · exact (measurableSet_lt measurable_fst
      (measurable_const.mul (continuous_cos.measurable.comp measurable_snd))).inter
      (measurable_snd measurableSet_Ioo)

private theorem polarDisk_subset_target (L : ℝ) : polarDisk L ⊆ polarCoord.target := by
  rintro ⟨r, θ⟩ ⟨hr, -, hθ⟩
  change -(π / 2) < θ ∧ θ < π / 2 at hθ
  exact ⟨hr, by constructor <;> linarith [pi_pos, hθ.1, hθ.2]⟩

private theorem cos_pos_iff_mem_angles {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) :
    0 < cos θ ↔ θ ∈ angles := by
  refine ⟨fun h => ⟨?_, ?_⟩, cos_pos_of_mem_Ioo⟩
  · by_contra! h'
    have hnon := cos_nonpos_of_pi_div_two_le_of_le
      (x := -θ) (by linarith) (by linarith [hθ.1, pi_pos])
    rw [cos_neg] at hnon
    exact h.not_ge hnon
  · by_contra! h'
    exact h.not_ge (cos_nonpos_of_pi_div_two_le_of_le h' (by linarith [hθ.2, pi_pos]))

private theorem integrable_polarDisk (L : ℝ) (hL : 0 < L) :
    Integrable ((polarDisk L).indicator (fun p => cos p.2)) := by
  let K := Icc (0 : ℝ) L ×ˢ Icc (-(π / 2)) (π / 2)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : polarDisk L ⊆ K := by
    rintro ⟨r, θ⟩ ⟨hr, hrθ, hθ⟩
    exact ⟨⟨hr.le, hrθ.le.trans (mul_le_of_le_one_right hL.le (cos_le_one θ))⟩,
      Ioo_subset_Icc_self hθ⟩
  have hcont : Continuous (fun p : ℝ × ℝ => cos p.2) := by fun_prop
  exact IntegrableOn.integrable_indicator
    ((hcont.continuousOn.integrableOn_compact (μ := volume) hK).mono_set hsub)
    (measurableSet_polarDisk L)

private theorem integral_polarDisk (L : ℝ) (hL : 0 < L) :
    (∫ p, (polarDisk L).indicator (fun p => cos p.2) p) = L * π / 2 := by
  change (∫ p, (polarDisk L).indicator (fun p => cos p.2) p ∂(volume.prod volume)) = _
  rw [integral_prod_symm _ (integrable_polarDisk L hL)]
  have hslices (θ : ℝ) :
      (∫ r, (polarDisk L).indicator (fun p => cos p.2) (r, θ)) =
        angles.indicator (fun θ => L * cos θ ^ 2) θ := by
    by_cases hθ : θ ∈ angles
    · have hcos : 0 < cos θ := cos_pos_of_mem_Ioo hθ
      have hslice (r : ℝ) :
          (polarDisk L).indicator (fun p => cos p.2) (r, θ) =
            (Ioo 0 (L * cos θ)).indicator (fun _ => cos θ) r := by
        simp [polarDisk, hθ, indicator, mem_Ioo]
      simp_rw [hslice]
      rw [integral_indicator measurableSet_Ioo, setIntegral_const,
        volume_real_Ioo_of_le (mul_pos hL hcos).le, indicator_of_mem hθ]
      simp [smul_eq_mul, pow_two, mul_assoc]
    · have hslice (r : ℝ) : (r, θ) ∉ polarDisk L := fun h => hθ h.2.2
      simp [indicator_of_notMem, hslice, hθ]
  simp_rw [hslices]
  rw [integral_indicator (show MeasurableSet angles from measurableSet_Ioo)]
  unfold angles
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    intervalIntegral.integral_const_mul, integral_cos_sq]
  simp only [cos_neg, cos_pi_div_two, zero_mul, sub_self, zero_add]
  ring

private theorem integral_disk (L : ℝ) (hL : 0 < L) :
    (∫ x, (disk L).indicator (fun y => x1 y / ‖y‖ ^ 2) x) = L * π / 2 := by
  rw [← planeCoords_preserving.symm.integral_comp planeCoords.symm.measurableEmbedding,
    ← integral_comp_polarCoord_symm]
  calc
    _ = ∫ p in polarCoord.target, (polarDisk L).indicator (fun p => cos p.2) p := by
      apply setIntegral_congr_fun polarCoord.open_target.measurableSet
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      change 0 < r at hr
      let x := planeCoords.symm (polarCoord.symm (r, θ))
      have hx : x1 x = r * cos θ := by rw [first_coord]; rfl
      have hn : ‖x‖ ^ 2 = r ^ 2 := by
        rw [norm_sq_two]
        change (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2
        linear_combination r ^ 2 * cos_sq_add_sin_sq θ
      have hmem : x ∈ disk L ↔ (r, θ) ∈ polarDisk L := by
        change ‖x‖ ^ 2 < x1 x * L ↔ 0 < r ∧ r < L * cos θ ∧ θ ∈ angles
        rw [hx, hn]
        have hrad : r ^ 2 < r * cos θ * L ↔ r < L * cos θ := by
          rw [pow_two, show r * cos θ * L = r * (L * cos θ) by ring, mul_lt_mul_iff_right₀ hr]
        rw [hrad]
        exact ⟨fun h => ⟨hr, h, (cos_pos_iff_mem_angles hθ).1
          (pos_of_mul_pos_right (hr.trans h) hL.le)⟩, fun h => h.2.1⟩
      change r • (disk L).indicator (fun y => x1 y / ‖y‖ ^ 2) x =
        (polarDisk L).indicator (fun p => cos p.2) (r, θ)
      by_cases h : x ∈ disk L
      · rw [indicator_of_mem h, indicator_of_mem (hmem.1 h), hx, hn, smul_eq_mul]
        field_simp [hr.ne']
      · rw [indicator_of_notMem h, indicator_of_notMem (hmem.not.1 h), smul_zero]
    _ = ∫ p, (polarDisk L).indicator (fun p => cos p.2) p := by
      rw [← integral_indicator polarCoord.open_target.measurableSet,
        indicator_indicator, inter_eq_right.mpr (polarDisk_subset_target L)]
    _ = L * π / 2 := integral_polarDisk L hL

private theorem grad_two (m : ℝ) (hm : 0 < m) :
    gradAtZero 2 m = m ^ (1 / 2 : ℝ) / (2 * √π) := by
  rw [gradAtZero, Cn_two, S_two m hm, integral_disk _ (by positivity)]
  norm_num
  field_simp [pi_ne_zero, (sqrt_pos.2 pi_pos).ne']

private theorem Q_two : Q 2 = π ^ (3 / 2 : ℝ) / 2 := by
  unfold Q
  norm_num [gamma_three_halves, gamma_two, Gamma_one]
  have hGamma : (√π / 2) ^ (1 / 2 : ℝ) = π ^ (1 / 4 : ℝ) / √2 := by
    rw [← sqrt_eq_rpow, sqrt_div (sqrt_nonneg π), sqrt_eq_rpow, sqrt_eq_rpow,
      ← rpow_mul pi_nonneg]
    norm_num
  have hπ : π ^ (5 / 4 : ℝ) * π ^ (1 / 4 : ℝ) = π ^ (3 / 2 : ℝ) := by
    rw [← rpow_add pi_pos]
    norm_num
  have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) * √2 = 4 := by
    rw [sqrt_eq_rpow, ← rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  calc
    _ = 2 * (π ^ (5 / 4 : ℝ) * π ^ (1 / 4 : ℝ)) / ((2 : ℝ) ^ (3 / 2 : ℝ) * √2) := by
      rw [hGamma]
      ring
    _ = _ := by rw [hπ, h2]; ring

theorem OMA.solution : type_of% @OMA.S_mo_501476.main := by
  refine ⟨grad_two, ?_⟩
  intro h
  have hbad := h 2 le_rfl 1 zero_lt_one
  rw [grad_two 1 zero_lt_one, Q_two] at hbad
  simp only [one_rpow, mul_one] at hbad
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add pi_pos, rpow_one,
    ← sqrt_eq_rpow] at hbad
  field_simp [(sqrt_pos.2 pi_pos).ne'] at hbad
  nlinarith [sq_sqrt pi_nonneg, pi_gt_three]
