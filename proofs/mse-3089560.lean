import OMAStatements.S_mse_3089560
open OMA.S_mse_3089560

theorem OMA.solution : type_of% @OMA.S_mse_3089560.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold label
    split <;> omega
  · intro i j hi hj hij
    unfold label at hij
    split at hij <;> split at hij <;> omega
  · intro v hv
    by_cases h : 2 * v ≤ n
    · refine ⟨2 * v, h, ?_⟩
      have hp : (2 * v) % 2 = 0 := by omega
      simp only [label, if_pos hp]
      omega
    · refine ⟨2 * (n - v) + 1, by omega, ?_⟩
      have hp : (2 * (n - v) + 1) % 2 ≠ 0 := by omega
      simp only [label, if_neg hp]
      omega
  · intro i hi
    by_cases h : i % 2 = 0
    · have h' : (i + 1) % 2 ≠ 0 := by omega
      simp only [label, if_pos h, if_neg h']
      have hd : (↑(n - (i + 1) / 2) : ℤ) - ↑(i / 2) = ↑(n - i) := by
        omega
      rw [hd]
      simp
    · have h' : (i + 1) % 2 = 0 := by omega
      simp only [label, if_neg h, if_pos h']
      have hd : (↑((i + 1) / 2) : ℤ) - ↑(n - i / 2) = -(↑(n - i) : ℤ) := by
        omega
      rw [hd]
      simp
