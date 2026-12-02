import OMAReductions.R_Erdos233_erdos_233_R2
import Mathlib

/-! Bridge: `⌊log₂ N⌋ · log 2 ≤ log N` turns the bound `C N ⌊log₂ N⌋²` into `(C / log² 2) · N log² N`. -/

theorem OMA.solution : OMA.R_Erdos233_erdos_233_R2.H1 := by
  rintro ⟨C, N₀, h⟩
  have hl2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine Asymptotics.IsBigO.of_bound ((C:ℝ) / (Real.log 2)^2) ?_
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with N hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hpow : 2 ^ (Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hk : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    have := Real.log_le_log (by positivity) (show ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ N by exact_mod_cast hpow)
    simpa [Real.log_pow] using this
  have hk0 : (0:ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
  have hs : ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) ≤ (C:ℝ) * N * (Nat.log 2 N : ℝ) ^ 2 := by
    exact_mod_cast h N hN0
  have hsq : ((Nat.log 2 N : ℝ) * Real.log 2) ^ 2 ≤ (Real.log N) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hk 2
  have hsum0 : (0:ℝ) ≤ ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hNr : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hlogN : (0:ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hC : (0:ℝ) ≤ C := Nat.cast_nonneg _
  push_cast at hs hsum0 ⊢
  rw [Real.norm_of_nonneg hsum0, Real.norm_of_nonneg (by positivity)]
  have hl2' : (0:ℝ) < (Real.log 2)^2 := by positivity
  have key : (C:ℝ) * N * (Nat.log 2 N : ℝ) ^ 2 * (Real.log 2)^2 ≤ (C:ℝ) * N * (Real.log N)^2 := by
    have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hC hNr)
    nlinarith [this]
  calc _ ≤ (C:ℝ) * N * (Nat.log 2 N : ℝ) ^ 2 := hs
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2']
      nlinarith [key]
