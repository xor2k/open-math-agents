import OMAStatements.S_mse_3385196

open OMA.S_mse_3385196

theorem OMA.solution : type_of% @OMA.S_mse_3385196.main := by
  intro S hS k h
  have hs : (0 : ℚ) < S := by exact_mod_cast hS
  have hd : 0 < 2 * (S : ℚ) + 1 := by positivity
  have hsim : similarity 1 (2 * S) = (2 * (S : ℚ) + 1) / (4 * (S : ℚ)) := by
    simp only [similarity, Nat.gcd_one_left, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat, mul_one]
    ring
  rw [hsim, div_div_eq_mul_div] at h
  have he := (div_eq_iff hd.ne').mp h
  by_cases hk : k < 2 * S
  · have hk' : (k : ℚ) + 1 ≤ 2 * (S : ℚ) := by
      exact_mod_cast (show k + 1 ≤ 2 * S by omega)
    have hbound := mul_le_mul_of_nonneg_right hk' hd.le
    nlinarith only [he, hbound]
  · have hk' : 2 * (S : ℚ) ≤ k := by
      exact_mod_cast (show 2 * S ≤ k by omega)
    have hbound := mul_le_mul_of_nonneg_right hk' hd.le
    nlinarith only [he, hbound, hs]
