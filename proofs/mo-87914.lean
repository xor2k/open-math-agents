import OMAStatements.S_mo_87914
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_87914.main := by
  intro f g h hf
  refine ⟨by linarith [sq_nonneg g, sq_nonneg h], by linarith [sq_nonneg h], ?_⟩
  have hsq : f - g^2 = h^2 := by linarith
  rw [hsq, Real.sqrt_sq_eq_abs]
  rcases le_total 0 h with hh | hh
  · left
    exact (abs_of_nonneg hh).symm
  · right
    rw [abs_of_nonpos hh, neg_neg]
