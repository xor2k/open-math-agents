import OMAStatements.S_mo_410566
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410566.main := by
  intro m A11 a12 a21 α hA hdet v1
  have hmul : (OMA.S_mo_410566.blockA A11 a12 a21 α).mulVec (Sum.elim v1 (fun _ => 1)) =
      Sum.elim (A11.mulVec v1 + a12) (fun _ => dotProduct a21 v1 + α) := by
    unfold OMA.S_mo_410566.blockA
    rw [Matrix.fromBlocks_mulVec]
    congr 1
    · ext i; simp [Matrix.mulVec, dotProduct]
    · ext i; simp [Matrix.mulVec, dotProduct]
  rw [hmul]
  constructor
  · intro h
    ext i
    simpa using congrFun h (Sum.inl i)
  · intro h
    have : Invertible A11 := A11.invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 hA)
    have hd := hdet
    unfold OMA.S_mo_410566.blockA at hd
    rw [Matrix.det_fromBlocks₁₁] at hd
    have hα : α - dotProduct a21 (Matrix.mulVec (⅟A11) a12) = 0 := by
      rcases mul_eq_zero.1 hd with h1 | h1
      · exact absurd h1 hA
      · rw [Matrix.det_unique] at h1
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc] at h1 ⊢
        rw [Finset.sum_comm]; exact h1
    have hv : v1 = -(Matrix.mulVec (⅟A11) a12) := by
      have : A11.mulVec v1 = -a12 := eq_neg_of_add_eq_zero_left h
      calc v1 = Matrix.mulVec (⅟A11 * A11) v1 := by simp
        _ = Matrix.mulVec (⅟A11) (A11.mulVec v1) := by rw [Matrix.mulVec_mulVec]
        _ = _ := by rw [this, Matrix.mulVec_neg]
    have hl : dotProduct a21 v1 + α = 0 := by
      rw [hv, dotProduct_neg]; linarith
    ext i
    cases i with
    | inl i => simpa using congrFun h i
    | inr i => simpa using hl
