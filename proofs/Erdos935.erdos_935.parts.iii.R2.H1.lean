import OMAReductions.R_Erdos935_erdos_935_parts_iii_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R2.H1 := by
  intro h ℓ hℓ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := h ℓ hℓ M
  refine ⟨N + 1, fun n hn => ?_⟩
  have h1 := hN n (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hP : (0 : ℝ) < (n : ℝ) ^ (ℓ + 1) := by positivity
  generalize Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) = q at h1 ⊢
  have h2 : (M : ℝ) * q ≤ (n : ℝ) ^ (ℓ + 1) := by exact_mod_cast h1
  have hMε : 1 < (M : ℝ) * ε := by
    rw [div_lt_iff₀ hε] at hM; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hP]
  have hq : (0 : ℝ) ≤ q := by positivity
  rcases hq.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith
