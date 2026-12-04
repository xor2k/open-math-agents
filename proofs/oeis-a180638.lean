import OMAStatements.S_oeis_a180638
open OMA.S_oeis_a180638

lemma a180638_bound_eq (n : ℕ) (k : ℤ)
    (hlower : (((k : ℝ) - 1.22 * (n : ℝ)) / 3.1) ^ 3 ≤ (n : ℝ))
    (hupper : (n : ℝ) < (((k : ℝ) + 1 - 1.22 * (n : ℝ)) / 3.1) ^ 3)
    (hnonneg : 0 ≤ ((k : ℝ) + 1 - 1.22 * (n : ℝ)) / 3.1) :
    bound n = k := by
  let x : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hx : 0 ≤ x := Real.rpow_nonneg hn _
  have hx_cube : x ^ 3 = (n : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
    norm_num
  have hlo : ((k : ℝ) - 1.22 * (n : ℝ)) / 3.1 ≤ x := by
    by_contra! h
    have hc := pow_lt_pow_left₀ h hx (by decide : (3 : ℕ) ≠ 0)
    rw [hx_cube] at hc
    exact (not_lt_of_ge hlower) hc
  have hhi : x < ((k : ℝ) + 1 - 1.22 * (n : ℝ)) / 3.1 := by
    by_contra! h
    have hc := pow_le_pow_left₀ hnonneg h 3
    rw [hx_cube] at hc
    exact (not_lt_of_ge hc) hupper
  change ⌊(1.22 : ℝ) * (n : ℝ) + 3.1 * x⌋ = k
  apply Int.floor_eq_iff.mpr
  have hpos : (0 : ℝ) < 3.1 := by norm_num
  constructor
  · have h := (div_le_iff₀ hpos).mp hlo
    linarith only [h]
  · have h := (lt_div_iff₀ hpos).mp hhi
    linarith only [h]

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_oeis_a180638.main := by
  repeat' apply And.intro
  all_goals apply a180638_bound_eq <;> norm_num
