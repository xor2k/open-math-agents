import OMAStatements.S_oeis_a213687

open OMA.S_oeis_a213687

theorem OMA.solution : type_of% @OMA.S_oeis_a213687.main := by
  intro k t
  have hp : 0 < esValue k t := by
    unfold esValue
    positivity
  refine ⟨hp, ?_⟩
  have hpq : (esValue k t : ℚ) ≠ 0 := by positivity
  have hk : (1 + k : ℚ) ≠ 0 := by positivity
  have ht : (2 * t + 1 : ℚ) ≠ 0 := by positivity
  field_simp [hpq, hk, ht]
  simp only [esValue, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring
