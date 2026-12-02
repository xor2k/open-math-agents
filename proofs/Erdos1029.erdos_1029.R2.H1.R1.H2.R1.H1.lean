import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R1_H2_R1
import Mathlib

/-!
# Binomial bound `C(M,k) ≤ (e M / k)^k` and uniform per-clique aggregation.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H1_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro M k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : ((M.choose k : ℕ) : ℝ) ≤ (M : ℝ) ^ k / (k.factorial : ℝ) :=
      Nat.choose_le_pow_div k M
    have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp k :=
      Real.pow_div_factorial_le_exp (k : ℝ) hk0.le k
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hexp : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
      rw [← Real.exp_nat_mul]; simp
    rw [hexp, div_le_iff₀ hf] at h2
    rw [div_pow, mul_pow]
    calc ((M.choose k : ℕ) : ℝ) ≤ (M : ℝ) ^ k / (k.factorial : ℝ) := h1
      _ ≤ Real.exp 1 ^ k * (M : ℝ) ^ k / (k : ℝ) ^ k := by
        rw [div_le_div_iff₀ hf (pow_pos hk0 k)]
        have hM : 0 ≤ (M : ℝ) ^ k := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h2 hM]
  · intro M k T g w p B hw hpos hS hB
    calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard k, p * (∑ ω, w ω) :=
          Finset.sum_le_sum hS
      _ = ((M.choose k : ℕ) : ℝ) * p * (∑ ω, w ω) := by
          rw [Finset.sum_const, Finset.card_powersetCard]
          simp [mul_assoc]
      _ ≤ B * (∑ ω, w ω) := mul_le_mul_of_nonneg_right hB hpos.le
