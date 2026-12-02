import OMAStatements.S_mo_321583
import Mathlib
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

theorem OMA.solution : type_of% @OMA.S_mo_321583.main := by
  intro a q
  have hsum : ∀ {r : ℝ}, ‖r‖ < 1 →
      Summable (fun n : ℕ+ => (n : ℝ) ^ a * r ^ (n : ℕ) / (1 - r ^ (n : ℕ))) := fun hr =>
    (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℝ) a hr).comp_injective PNat.coe_injective
  refine ⟨fun hq => ?_, fun hq0 hq1 => ?_⟩
  · have hr : ‖q⁻¹‖ < 1 := by
      rw [norm_inv, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact inv_lt_one_of_one_lt₀ hq
    have key : ∀ n : ℕ+, (n : ℝ) ^ a / (1 - q ^ (n : ℕ)) =
        -((n : ℝ) ^ a * q⁻¹ ^ (n : ℕ) / (1 - q⁻¹ ^ (n : ℕ))) := by
      intro n
      have h1 : 1 < q ^ (n : ℕ) := one_lt_pow₀ hq n.ne_zero
      have h2 : q ^ (n : ℕ) ≠ 0 := by positivity
      have h3 : 1 - q ^ (n : ℕ) ≠ 0 := by linarith
      rw [inv_pow]
      have h4 : 1 - (q ^ (n : ℕ))⁻¹ = (q ^ (n : ℕ) - 1) / q ^ (n : ℕ) := by field_simp
      rw [h4]
      have h5 : q ^ (n : ℕ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    simp_rw [key]
    refine ⟨(hsum hr).neg, ?_⟩
    rw [tsum_neg, tsum_pow_div_one_sub_eq_tsum_sigma hr a]
  · have hr : ‖q‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
    have hqn : ∀ n : ℕ, 1 ≤ n → 0 < 1 - q ^ n := fun n hn => by
      have := pow_lt_one₀ hq0.le hq1 (by omega : n ≠ 0)
      linarith
    refine ⟨?_, ?_, hsum hr, tsum_pow_div_one_sub_eq_tsum_sigma hr a⟩
    · intro hs
      have hle : ∀ n : ℕ+, (1 : ℝ) ≤ (n : ℝ) ^ a / (1 - q ^ (n : ℕ)) := by
        intro n
        have hp := hqn n n.pos
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ a := one_le_pow₀ (by exact_mod_cast n.pos)
        have h2 : 1 - q ^ (n : ℕ) ≤ 1 := by
          have : 0 < q ^ (n : ℕ) := by positivity
          linarith
        rw [le_div_iff₀ hp]; nlinarith
      have := Summable.of_nonneg_of_le (fun _ => zero_le_one) hle hs
      have := (summable_const_iff (β := ℕ+) (1 : ℝ)).mp this
      exact one_ne_zero this
    · intro N
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hp := (hqn n (Finset.mem_Icc.mp hn).1).ne'
      field_simp
      ring
