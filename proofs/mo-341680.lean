import OMAStatements.S_mo_341680
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open OMA.S_mo_341680

theorem OMA.solution : type_of% @OMA.S_mo_341680.main := by

  intro n a b t
  have h2 : gapCDF (n + 1) a b t =
        ∑ ij : Fin (a + 1) × Fin (b + 1),
          (((a + 1 : ℕ) : ℝ≥0∞) * ((b + 1 : ℕ) : ℝ≥0∞))⁻¹ *
            (if gap ij.1 ij.2 ≤ t then gapCDF n ij.1 ij.2 t else 0) := by
    unfold gapCDF
    rw [maxGapLaw, PMF.toMeasure_bind_apply _ _ _ measurableSet_Iic]
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) measurableSet_Iic]
    have hu : (PMF.uniformOfFintype (Fin (a + 1) × Fin (b + 1))) ij =
        (((a + 1 : ℕ) : ℝ≥0∞) * ((b + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
      simp [PMF.uniformOfFintype_apply, Fintype.card_prod]
    rw [hu]
    congr 1
    by_cases h : gap ij.1 ij.2 ≤ t
    · rw [if_pos h]; congr 1; ext r; simp [h]
    · rw [if_neg h]; have : (max (gap ij.1 ij.2)) ⁻¹' Set.Iic t = ∅ := by
        ext r; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]; intro hh; exact h ((le_max_left _ _).trans hh)
      rw [this]; simp

  have h1 : gapCDF 0 a b t = 1 := by simp [gapCDF, maxGapLaw]
  have h3 : ∀ z : ℝ, (maxGapLaw (n + 1) a b).toMeasure {r | extendedLog r ≤ (z : EReal)} =
          gapCDF (n + 1) a b ⌊Real.exp z⌋₊ := by
    intro z
    have : {r | extendedLog r ≤ (z : EReal)} = Set.Iic ⌊Real.exp z⌋₊ := by
      ext r
      simp only [Set.mem_setOf_eq, Set.mem_Iic, extendedLog]
      split_ifs with h
      · simp [h]
      · have hr : (0:ℝ) < r := by positivity
        rw [EReal.coe_le_coe_iff, Real.log_le_iff_le_exp hr, Nat.le_floor_iff (Real.exp_pos z).le]
    rw [this]; rfl
  have supp : ∀ n a b r, r ∈ (maxGapLaw n a b).support → r ≤ max a b := by
    intro n
    induction n with
    | zero => intro a b r hr; simp [maxGapLaw] at hr; subst hr; exact Nat.zero_le _
    | succ n ih =>
      intro a b r hr
      rw [maxGapLaw, PMF.mem_support_bind_iff] at hr
      obtain ⟨ij, _, hr⟩ := hr
      rw [PMF.mem_support_map_iff] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      have h1 := ih _ _ _ hr'
      have hi : (ij.1 : ℕ) ≤ a := by have := ij.1.isLt; omega
      have hj : (ij.2 : ℕ) ≤ b := by have := ij.2.isLt; omega
      simp only [gap, max_le_iff]
      omega
  have pos0 : ∀ n a b, 0 < maxGapLaw n a b 0 := by
    intro n
    induction n with
    | zero => intro a b; simp [maxGapLaw]
    | succ n ih =>
      intro a b
      rw [maxGapLaw, PMF.bind_apply]
      refine lt_of_lt_of_le ?_ (ENNReal.le_tsum ((0 : Fin (a+1)), (0 : Fin (b+1))))
      refine (ENNReal.mul_pos (by simp [PMF.uniformOfFintype_apply, ENNReal.mul_eq_top]) ?_).bot_lt.trans_le' le_rfl
      rw [PMF.map_apply]
      refine (lt_of_lt_of_le ?_ (ENNReal.le_tsum 0)).ne'
      have := ih ((0 : Fin (a+1)) : ℕ) ((0 : Fin (b+1)) : ℕ)
      simpa [gap] using this
  have hz : 0 < (maxGapLaw (n + 1) a b).toMeasure {0} := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact pos0 _ _ _
  refine ⟨h1, h2, h3, ?_⟩
  intro μ pos neg
  have hneg : neg = ⊤ := by
    have h0 : (-extendedLog 0).toENNReal = ⊤ := by simp [extendedLog]
    have := ENNReal.le_tsum (f := fun r => (-extendedLog r).toENNReal * μ {r}) 0
    rw [← lintegral_countable' ] at this
    simp only [h0] at this
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at this
    rw [ENNReal.top_mul (pos0 _ _ _).ne'] at this
    exact top_le_iff.mp this
  have hpos : pos < ⊤ := by
    have hs : ∀ r ∉ Finset.range (max a b + 1), μ {r} = 0 := by
      intro r hr
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      by_contra hne
      have := supp _ _ _ r ((PMF.mem_support_iff _ _).2 hne)
      simp at hr; omega
    have : pos = ∑ r ∈ Finset.range (max a b + 1), (extendedLog r).toENNReal * μ {r} := by
      show ∫⁻ r, (extendedLog r).toENNReal ∂μ = _
      rw [lintegral_countable']
      refine tsum_eq_sum fun r hr => ?_
      rw [hs r hr, mul_zero]
    rw [this]
    refine ENNReal.sum_lt_top.2 fun r _ => ENNReal.mul_lt_top ?_ ?_
    · unfold extendedLog; split_ifs <;> simp
    · exact measure_lt_top _ _
  refine ⟨hpos, ?_⟩
  rw [hneg]
  simp [EReal.sub_top]
