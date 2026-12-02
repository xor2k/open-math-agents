import OMAStatements.S_mo_81123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81123.main := by
  intro G _ _
  classical
  let _ : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let _ := Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  refine ⟨n, d, e, fun i => Nat.pos_of_ne_zero (hd i).out, fun a => ?_⟩
  -- Invertibility in the product is equivalent to invertibility in every matrix block.
  -- adapted from `OMA.solution` in mo-453901.lean
  have h : (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a).det ≠ 0 ↔
      ∀ i, (e a i).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, Algebra.lmul_isUnit_iff,
      ← MulEquiv.isUnit_map (x := a) e, Pi.isUnit_iff]
    simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simpa only [not_forall, not_not] using not_congr h
