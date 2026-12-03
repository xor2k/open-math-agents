import OMAStatements.S_mo_301313
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301313.main := by
  intro n A hA k f g hf hg
  have hk : k ≤ 1 := by
    simpa using Fintype.card_le_of_injective f hf
  interval_cases k
  · simp only [Matrix.det_fin_zero]
    exact ⟨SignType.pos, rfl⟩
  · simp only [Matrix.det_unique, Fin.default_eq_zero, Matrix.submatrix_apply]
    have hf0 : f 0 = 0 := Fin.eq_zero (f 0)
    rw [hf0]
    rcases hA (g 0) with h | h | h <;> rw [h]
    · exact ⟨SignType.zero, rfl⟩
    · exact ⟨SignType.pos, rfl⟩
    · exact ⟨SignType.neg, rfl⟩
