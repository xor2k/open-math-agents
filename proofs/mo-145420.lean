import OMAStatements.S_mo_145420
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145420.main := by
  intro R _ J A hJ hinj hdiv
  constructor
  · intro h
    obtain ⟨y, hy⟩ := hdiv (J * A)
    refine ⟨y, hinj ?_⟩
    show A + A = (y * J - J * y) + (y * J - J * y)
    have h1 : (y * J - J * y) + (y * J - J * y) = (y + y) * J - J * (y + y) := by
      noncomm_ring
    have h2 : J * A = -(A * J) := eq_neg_of_add_eq_zero_left h
    have h3 : J * A * J = A := by
      rw [h2, neg_mul, mul_assoc, hJ]; simp
    have h4 : J * (J * A) = -A := by
      rw [← mul_assoc, hJ]; simp
    rw [h1, hy, h3, h4, sub_neg_eq_add]
  · rintro ⟨B, rfl⟩
    have h1 : J * (B * J - J * B) + (B * J - J * B) * J = B * (J * J) - (J * J) * B := by
      noncomm_ring
    rw [h1, hJ]; simp
