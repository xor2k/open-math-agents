import OMAStatements.S_mo_409727

/-
Source: https://mathoverflow.net/questions/409727
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)
-/

open OMA.S_mo_409727

theorem OMA.solution : type_of% @OMA.S_mo_409727.main := by
  intro A hA X hX
  have hM1 : ∀ x : ℝ, 0 < x → |M x| ≤ x := by
    intro x hx
    have h0 : |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.moebius n : ℤ)| ≤ (⌊x⌋₊ : ℤ) := by
      calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.moebius n|
          ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |ArithmeticFunction.moebius n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℤ) :=
            Finset.sum_le_sum fun n _ => ArithmeticFunction.abs_moebius_le_one
        _ = (⌊x⌋₊ : ℤ) := by simp
    have h2 : |M x| ≤ ((⌊x⌋₊ : ℤ) : ℝ) := by
      unfold M
      rw [← Int.cast_abs]
      exact_mod_cast h0
    calc |M x| ≤ ((⌊x⌋₊ : ℤ) : ℝ) := h2
      _ ≤ x := by simpa using Nat.floor_le hx.le
  have hbound : ∀ x : ℝ, 0 < x → (M x / x) ^ 2 ≤ 1 := by
    intro x hx
    have h1 := abs_le.mp (hM1 x hx)
    rw [div_pow, div_le_one (by positivity)]
    exact sq_le_sq' h1.1 h1.2
  have hM : Measurable M :=
    (measurable_from_nat (f := fun k : ℕ =>
      ((∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.moebius n : ℤ) : ℝ))).comp Nat.measurable_floor
  have hmeas : Measurable (fun x : ℝ => (M x / x) ^ 2) := (hM.div measurable_id).pow_const 2
  have hint : ∀ a b : ℝ, 0 < a → a ≤ b →
      IntervalIntegrable (fun x : ℝ => (M x / x) ^ 2) MeasureTheory.volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine MeasureTheory.Measure.integrableOn_of_bounded (M := 1) (by simp)
      hmeas.aestronglyMeasurable ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hbound x (lt_trans ha hx.1)
  have hX0 : 0 < X := by linarith
  have hle : X ≤ 2 * X := by linarith
  have hintM : IntervalIntegrable (fun x : ℝ => (M x) ^ 2) MeasureTheory.volume X (2 * X) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    refine MeasureTheory.Measure.integrableOn_of_bounded (M := (2 * X) ^ 2) (by simp)
      (hM.pow_const 2).aestronglyMeasurable ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := abs_le.mp (hM1 x (lt_trans hX0 hx.1))
    exact sq_le_sq' (by linarith [hx.2]) (by linarith [hx.2])
  have step1 : ∫ x in X..(2 * X), (M x) ^ 2 ≤ ∫ x in X..(2 * X), 4 * X ^ 2 * (M x / x) ^ 2 := by
    apply intervalIntegral.integral_mono_on hle hintM ((hint X (2 * X) hX0 hle).const_mul _)
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hX0 hx.1
    have e : (M x) ^ 2 = x ^ 2 * (M x / x) ^ 2 := by field_simp
    rw [e]
    have hx2 : x ^ 2 ≤ 4 * X ^ 2 := by nlinarith [hx.1, hx.2]
    exact mul_le_mul_of_nonneg_right hx2 (sq_nonneg _)
  have step2 : ∫ x in X..(2 * X), (M x / x) ^ 2 ≤ ∫ x in (1 : ℝ)..(2 * X), (M x / x) ^ 2 :=
    intervalIntegral.integral_mono_interval hX hle le_rfl
      (Filter.Eventually.of_forall fun x => sq_nonneg _) (hint 1 (2 * X) one_pos (by linarith))
  have step3 := hA (2 * X) (by linarith)
  rw [intervalIntegral.integral_const_mul] at step1
  calc ∫ x in X..(2 * X), (M x) ^ 2
      ≤ 4 * X ^ 2 * ∫ x in X..(2 * X), (M x / x) ^ 2 := step1
    _ ≤ 4 * X ^ 2 * (A * Real.log (2 * X)) :=
        mul_le_mul_of_nonneg_left (step2.trans step3) (by positivity)
    _ = 4 * A * X ^ 2 * Real.log (2 * X) := by ring
