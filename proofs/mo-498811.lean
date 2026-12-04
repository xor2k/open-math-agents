import OMAStatements.S_mo_498811
open OMA.S_mo_498811
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_498811.main := by
  intro N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hc : Continuous (wave N) := by
    unfold wave
    fun_prop
  have hr (t : ℝ) : wave N t ∈ Ico (0 : ℝ) 1 := by
    unfold wave
    constructor
    · linarith [Real.neg_one_le_cos ((2 * Real.pi * N) * t)]
    · linarith [Real.cos_le_one ((2 * Real.pi * N) * t)]
  have hm : occupation N (Ico 0 1) = 1 := by
    unfold occupation
    rw [Measure.map_apply hc.measurable measurableSet_Ico]
    have hpre : wave N ⁻¹' Ico (0 : ℝ) 1 = univ := eq_univ_of_forall hr
    rw [hpre, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
    norm_num
  let c : ℝ := 2 * Real.pi * N
  have hcn : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hn
  have hd (t : ℝ) :
      HasDerivAt (fun x : ℝ => x / 2 + Real.sin (c * x) / (4 * c)) (wave N t) t := by
    have hl := (hasDerivAt_id t).const_mul c
    have hs := (Real.hasDerivAt_sin (c * t)).comp t hl
    have h := ((hasDerivAt_id t).div_const 2).add (hs.div_const (4 * c))
    have he : wave N t =
        1 / 2 + Real.cos (c * t) * (c * 1) / (4 * c) := by
      change 1 / 2 + Real.cos (c * t) / 4 = _
      field_simp
    rw [he]
    exact h
  have hi : (∫ t in (0 : ℝ)..1, wave N t) = 1 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable 0 1)]
    have hs : Real.sin c = 0 := by
      have he : c = (N : ℝ) * (2 * Real.pi) := by dsimp [c]; ring
      have hcos : Real.cos c = 1 := by rw [he, Real.cos_nat_mul_two_pi]
      have hsq := Real.sin_sq_add_cos_sq c
      rw [hcos] at hsq
      nlinarith
    simp [hs]
  have ho : (∫ x, x ∂occupation N) = 1 / 2 := by
    calc
      (∫ x, x ∂occupation N) = ∫ t in Ioc (0 : ℝ) 1, wave N t :=
        integral_map hc.measurable.aemeasurable continuous_id.aestronglyMeasurable
      _ = 1 / 2 := by simpa only [intervalIntegral.integral_of_le zero_le_one] using hi
  have hv : valueRule N = 1 / 2 := by simp [valueRule, hm]
  have hsample (k : ℕ) : wave N ((k : ℝ) / N) = 3 / 4 := by
    unfold wave
    have he : (2 * Real.pi * (N : ℝ)) * ((k : ℝ) / N) = (k : ℝ) * (2 * Real.pi) := by
      field_simp
      <;> ring
    rw [he, Real.cos_nat_mul_two_pi]
    norm_num
  have ht : timeRule N = 3 / 4 := by
    simp [timeRule, hsample, nsmul_eq_mul]
    field_simp
  refine ⟨hc, hr, hm, hi, ho, hv, ht, ?_, ?_⟩
  · rw [hv, hi, sub_self, abs_zero]
  · rw [ht, hi]
    norm_num
