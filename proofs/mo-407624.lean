import OMAStatements.S_mo_407624
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_407624.main := by
  intro x T ψ c C₁ C₂ θ φ Z hT hTx hc _ hC hθ mθ hφ mφ hz herr hsum
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hx := ht.trans_le hTx
  have hl := Real.log_nonneg (hT.trans hTx)
  let E := -c * θ (2 * T + 1) * Real.log x / φ (2 * T + 1)
  have bound (ρ : ℂ) (hρ : ρ ∈ Z) : ‖(x : ℂ) ^ ρ‖ ≤ x * Real.exp E := by
    obtain ⟨hi, hr⟩ := hz ρ hρ
    have hu : 0 ≤ 2 * |ρ.im| + 1 := by positivity
    have huv : 2 * |ρ.im| + 1 ≤ 2 * T + 1 := by linarith
    have hre : ρ.re ≤ 1 - c * θ (2 * T + 1) / φ (2 * T + 1) :=
      hr.trans (sub_le_sub_left (div_le_div₀ (mul_pos hc (hθ _ hu)).le
        (mul_le_mul_of_nonneg_left (mθ _ _ hu huv) hc.le)
        (hφ _ hu) (mφ _ _ hu huv)) 1)
    refine (Complex.norm_cpow_le _ _).trans ?_
    rw [Complex.arg_ofReal_of_nonneg hx.le, zero_mul, Real.exp_zero, div_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, Real.rpow_def_of_pos hx]
    calc
      _ ≤ Real.exp (Real.log x * (1 - c * θ (2 * T + 1) / φ (2 * T + 1))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre hl)
      _ = Real.exp (Real.log x + E) := by unfold E; congr 1; ring
      _ = _ := by rw [Real.exp_add, Real.exp_log hx]
  have hs : (∑ ρ ∈ Z, ‖ρ‖⁻¹) ≤ C₂ * (Real.log x) ^ 2 :=
    hsum.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg hT) (Real.log_le_log ht hTx) 2) hC)
  let S := ∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ
  have hS : ‖S‖ ≤ C₂ * x * Real.log x ^ 2 * Real.exp E := by
    calc
      ‖S‖ ≤ ∑ ρ ∈ Z, ‖(x : ℂ) ^ ρ / ρ‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, x * Real.exp E * ‖ρ‖⁻¹ := by
        apply Finset.sum_le_sum
        intro ρ hρ
        rw [norm_div, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (bound ρ hρ) (by positivity)
      _ = x * Real.exp E * ∑ ρ ∈ Z, ‖ρ‖⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ x * Real.exp E * (C₂ * Real.log x ^ 2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  calc
    |ψ - x| = ‖((ψ : ℂ) - x + S) - S‖ := by
      rw [add_sub_cancel_right, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖(ψ : ℂ) - x + S‖ + ‖S‖ := norm_sub_le _ _
    _ ≤ C₁ * x * Real.log x / T + C₂ * x * Real.log x ^ 2 * Real.exp E :=
      add_le_add herr hS
    _ = _ := add_comm _ _
