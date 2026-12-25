import OMAStatements.S_mo_392328
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392328.main := by
  intro V W _ _ _ _ π K H C r e he hne hπ hK hH
  refine ⟨e, he, by rw [hπ, map_zero, hH], ?_⟩
  rintro ⟨a, ha, rfl⟩
  have h1 : a * K (π r) = 0 := by
    rw [← smul_eq_mul, ← map_smul, ← map_smul, hπ, map_zero]
  rcases mul_eq_zero.1 h1 with h | h
  · exact hne (by rw [h, zero_smul])
  · linarith
