import OMAStatements.S_oeis_a180638

namespace OMA.S_oeis_a180638.Sol

lemma bound_eq_of_int (Z : ℕ) (k : ℤ)
    (h1 : 0 ≤ 50 * k - 61 * (Z : ℤ))
    (h2 : (50 * k - 61 * (Z : ℤ)) ^ 3 ≤ 155 ^ 3 * (Z : ℤ))
    (h3 : 155 ^ 3 * (Z : ℤ) < (50 * (k + 1) - 61 * (Z : ℤ)) ^ 3) :
    OMA.S_oeis_a180638.bound Z = k := by
  unfold OMA.S_oeis_a180638.bound
  rw [Int.floor_eq_iff]
  have hZ0 : (0 : ℝ) ≤ (Z : ℝ) := Nat.cast_nonneg Z
  set c : ℝ := (Z : ℝ) ^ (1 / 3 : ℝ) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg hZ0 _
  have hc3 : c ^ 3 = (Z : ℝ) := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hZ0]
    norm_num
  have h1' : (0 : ℝ) ≤ 50 * (k : ℝ) - 61 * (Z : ℝ) := by exact_mod_cast h1
  have h2' : (50 * (k : ℝ) - 61 * (Z : ℝ)) ^ 3 ≤ 155 ^ 3 * (Z : ℝ) := by exact_mod_cast h2
  have h3' : 155 ^ 3 * (Z : ℝ) < (50 * ((k : ℝ) + 1) - 61 * (Z : ℝ)) ^ 3 := by exact_mod_cast h3
  have e : (155 : ℝ) ^ 3 * (Z : ℝ) = (155 * c) ^ 3 := by rw [mul_pow, hc3]
  rw [e] at h2' h3'
  have hle : 50 * (k : ℝ) - 61 * (Z : ℝ) ≤ 155 * c :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h2'
  have hlt : 155 * c < 50 * ((k : ℝ) + 1) - 61 * (Z : ℝ) :=
    lt_of_pow_lt_pow_left₀ 3 (by linarith) h3'
  constructor
  · norm_num; linarith
  · push_cast; norm_num; linarith

end OMA.S_oeis_a180638.Sol

theorem OMA.solution : type_of% @OMA.S_oeis_a180638.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  exact OMA.S_oeis_a180638.Sol.bound_eq_of_int _ _ (by norm_num) (by norm_num) (by norm_num)
