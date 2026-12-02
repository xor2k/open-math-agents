import OMAStatements.S_mo_287826
import Mathlib

namespace OMAH287826
lemma inv_mul_cancel_vec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (h : IsUnit C.det) (v : Fin n → ℝ) :
    C.mulVec (C⁻¹.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]
lemma inv_mul_cancel_vec' {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (h : IsUnit C.det) (v : Fin n → ℝ) :
    C⁻¹.mulVec (C.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec]
end OMAH287826

theorem OMA.solution : type_of% @OMA.S_mo_287826.main := by
  intro n a b θ C hC x
  have dist : ∀ (t : ℝ), θ ⬝ᵥ C⁻¹.mulVec (a - t • b) = θ ⬝ᵥ C⁻¹.mulVec a - t * θ ⬝ᵥ C⁻¹.mulVec b := by
    intro t
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  constructor
  · intro h
    have hx : x = C⁻¹.mulVec (a - Real.exp (θ ⬝ᵥ x) • b) := by
      have : C.mulVec x = a - Real.exp (θ ⬝ᵥ x) • b := by
        rw [sub_eq_zero] at h; exact h.symm
      rw [← this, OMAH287826.inv_mul_cancel_vec' C hC]
    have hs : θ ⬝ᵥ x = θ ⬝ᵥ C⁻¹.mulVec a - Real.exp (θ ⬝ᵥ x) * θ ⬝ᵥ C⁻¹.mulVec b := by
      conv_lhs => rw [hx]
      exact dist _
    refine ⟨θ ⬝ᵥ C⁻¹.mulVec a - θ ⬝ᵥ x, ?_, ?_⟩
    · have : θ ⬝ᵥ C⁻¹.mulVec a - θ ⬝ᵥ x = Real.exp (θ ⬝ᵥ x) * θ ⬝ᵥ C⁻¹.mulVec b := by linarith
      rw [Real.exp_sub, this]; field_simp
    · rw [sub_sub_cancel]; exact hx
  · rintro ⟨w, hw, hx⟩
    have key : w = Real.exp (θ ⬝ᵥ C⁻¹.mulVec a - w) * θ ⬝ᵥ C⁻¹.mulVec b := by
      rw [Real.exp_sub, div_mul_eq_mul_div, eq_div_iff (Real.exp_pos _).ne', hw]; ring
    have hs : θ ⬝ᵥ x = θ ⬝ᵥ C⁻¹.mulVec a - w := by
      rw [hx, dist]; linarith
    rw [hs, hx, OMAH287826.inv_mul_cancel_vec C hC, sub_self]
