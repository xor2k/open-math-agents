import OMAReductions.R_Erdos572_erdos_572_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos572_erdos_572_R2.H1 := by
  intro h k hk
  obtain ⟨C, N, hC, hN⟩ := h k hk
  refine ⟨1 / (C : ℝ), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hk0 : k ≠ 0 := by omega
  have h1 := hN n hn
  have h2 : (n : ℝ) ^ (k + 1) ≤ (C : ℝ) ^ k * ((SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℕ) : ℝ) ^ k := by
    exact_mod_cast h1
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  have hpow : ((n : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k = (n : ℝ) ^ (k + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have : (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
      push_cast; field_simp
    rw [this, Real.rpow_natCast]
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) hk0, mul_pow, hpow, one_div, inv_pow]
  rw [inv_mul_le_iff₀ (by positivity)]
  exact h2
