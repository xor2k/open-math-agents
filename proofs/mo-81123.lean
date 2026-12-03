import OMAStatements.S_mo_81123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81123.main := by
  intro G _ _
  have : NeZero (Nat.card G : ℂ) := ⟨by
    have : 0 < Nat.card G := Nat.card_pos
    exact_mod_cast this.ne'⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  refine ⟨n, d, e, fun i => Nat.pos_of_ne_zero (hd i).out, fun a => ?_⟩
  have h1 : (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a).det ≠ 0 ↔ IsUnit a := by
    rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, Algebra.lmul_isUnit_iff]
  have h2 : IsUnit a ↔ ∀ i, (e a i).det ≠ 0 := by
    rw [← (MulEquiv.isUnit_map e.toMulEquiv), Pi.isUnit_iff]
    simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rfl
  rw [← not_iff_not, ← ne_eq, h1, h2]
  push_neg
  rfl
