import OMAStatements.S_mo_184542

open scoped BigOperators ENNReal
open MeasureTheory OMA.S_mo_184542

private theorem deficit_bounds (n : ℕ) (p : Fin (n + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : (∑ i, p i) = 1) :
    0 ≤ entropyDeficit p ∧ entropyDeficit p ≤ purityDeficit p := by
  let d : ℝ := (n : ℝ) + 1
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hlog : entropyDeficit p = ∑ i, p i * Real.log (d * p i) := by
    calc
      entropyDeficit p = (∑ i, p i) * Real.log d + ∑ i, p i * Real.log (p i) := by
        rw [hsum, one_mul]
        rfl
      _ = ∑ i, (p i * Real.log d + p i * Real.log (p i)) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : p i = 0
        · simp [hi]
        · rw [Real.log_mul hd.ne' hi, mul_add]
  constructor
  · have hlower : (∑ i, (d * p i - 1)) ≤
        ∑ i, d * (p i * Real.log (d * p i)) :=
      Finset.sum_le_sum fun i _ => by
        simpa only [mul_assoc] using Real.self_sub_one_le_mul_log (mul_nonneg hd.le (hp i))
    have hzero : (∑ i, (d * p i - 1)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
      simp [d]
    rw [hzero, ← Finset.mul_sum, ← hlog] at hlower
    exact (mul_nonneg_iff_of_pos_left hd).mp hlower
  · calc
      entropyDeficit p = ∑ i, p i * Real.log (d * p i) := hlog
      _ ≤ ∑ i, p i * (d * p i - 1) := by
        apply Finset.sum_le_sum
        intro i _
        rcases (hp i).eq_or_lt with hi | hi
        · simp [← hi]
        · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (mul_pos hd hi)) hi.le
      _ = ∑ i, (d * (p i)^2 - p i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = purityDeficit p := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
        rfl

theorem OMA.solution : type_of% @OMA.S_mo_184542.main := by
  refine ⟨deficit_bounds, ?_, ?_⟩
  · intro Ω _ μ _ n p E β hpMeas hp hsum hE hE₀ hE₁ hβ
    let Z : ℝ≥0∞ := ∫⁻ x, gibbsWeight E β x ∂μ
    have hw : Measurable (gibbsWeight E β) := by
      unfold gibbsWeight
      fun_prop
    have hw_lower (x : Ω) : ENNReal.ofReal (Real.exp (-β)) ≤ gibbsWeight E β x := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      simpa only [mul_one] using mul_le_mul_of_nonpos_left (hE₁ x) (neg_nonpos.mpr hβ)
    have hw_upper (x : Ω) : gibbsWeight E β x ≤ 1 := by
      rw [gibbsWeight, ← ENNReal.ofReal_one, ← Real.exp_zero]
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (hE₀ x)))
    have hZ_lower : ENNReal.ofReal (Real.exp (-β)) ≤ Z := by
      simpa only [lintegral_const, measure_univ, mul_one] using
        (lintegral_mono (μ := μ) hw_lower)
    have hZ_upper : Z ≤ 1 := by
      simpa only [lintegral_const, measure_univ, mul_one] using
        (lintegral_mono (μ := μ) hw_upper)
    have hZ_ne_zero : Z ≠ 0 :=
      ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hZ_lower).ne'
    have hZ_ne_top : Z ≠ ∞ := (hZ_upper.trans_lt ENNReal.one_lt_top).ne
    constructor
    · change μ.withDensity (fun x => Z⁻¹ * gibbsWeight E β x) Set.univ = 1
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_const_mul _ hw]
      exact ENNReal.inv_mul_cancel hZ_ne_zero hZ_ne_top
    · have hZ_inv : Z⁻¹ ≤ ENNReal.ofReal (Real.exp β) := by
        calc
          Z⁻¹ ≤ (ENNReal.ofReal (Real.exp (-β)))⁻¹ := ENNReal.inv_le_inv.mpr hZ_lower
          _ = _ := by rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg]
      have hdom : gibbsTilt μ E β ≤ ENNReal.ofReal (Real.exp β) • μ := by
        rw [← withDensity_const, gibbsTilt]
        apply withDensity_mono
        exact ae_of_all μ fun x => (mul_le_mul_right (hw_upper x) Z⁻¹).trans
          (by simpa only [mul_one] using hZ_inv)
      let f (x : Ω) : ℝ≥0∞ := ENNReal.ofReal (purityDeficit (p x))
      have hf : Measurable f := by
        unfold f purityDeficit
        fun_prop
      intro t
      have hsubset : {x | t ≤ ENNReal.ofReal (entropyDeficit (p x))} ⊆ {x | t ≤ f x} :=
        fun x hx => le_trans hx (ENNReal.ofReal_le_ofReal (deficit_bounds n (p x) (hp x) (hsum x)).2)
      calc
        _ ≤ t * gibbsTilt μ E β {x | t ≤ f x} := mul_le_mul_right (measure_mono hsubset) _
        _ ≤ t * (ENNReal.ofReal (Real.exp β) * μ {x | t ≤ f x}) :=
          mul_le_mul_right (Measure.le_iff'.mp hdom _) _
        _ = ENNReal.ofReal (Real.exp β) * (t * μ {x | t ≤ f x}) := mul_left_comm _ _ _
        _ ≤ _ := mul_le_mul_right (mul_meas_ge_le_lintegral (μ := μ) hf t) _
  · intro β hβ
    apply Real.binEntropy_lt_log_two.mpr
    have hexp : 1 < Real.exp β := (Real.one_lt_exp_iff).mpr hβ
    have hden : 0 < 1 + Real.exp β := by positivity
    apply ne_of_lt
    apply (div_lt_iff₀ hden).mpr
    linarith
