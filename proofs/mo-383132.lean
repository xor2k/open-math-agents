import OMAStatements.S_mo_383132
import Mathlib

namespace OMA.S_mo_383132

open Matrix Unitary
open scoped BigOperators

theorem solution_aux :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
      (s : Finset (Fin n)), s.Nonempty →
      let h := hA.isHermitian
      let U := h.eigenvectorUnitary
      let d := pooled s h.eigenvalues
      let B := conjStarAlgAut ℝ _ U (diagonal d)
      B.PosDef ∧
        (∀ i ∈ s, ∀ j ∈ s, d i = d j) ∧
        ((B - A) * (B - A)).trace = ∑ i, (d i - h.eigenvalues i)^2 := by
  intro n A hA s hs h U d B
  have hd : ∀ i, 0 < d i := by
    intro i
    simp only [d, pooled]
    split_ifs
    · exact div_pos (Finset.sum_pos (fun j _ => hA.eigenvalues_pos j) hs) (by exact_mod_cast hs.card_pos)
    · exact hA.eigenvalues_pos i
  have hAe : A = conjStarAlgAut ℝ _ U (diagonal (fun i => h.eigenvalues i)) := by
    have := h.spectral_theorem
    simpa using this
  refine ⟨?_, ?_, ?_⟩
  · simp only [B, conjStarAlgAut_apply]
    apply PosDef.mul_mul_conjTranspose_same (posDef_diagonal_iff.mpr hd)
    exact Matrix.vecMul_injective_iff_isUnit.mpr Unitary.isUnit_coe
  · intro i hi j hj; simp [d, pooled, hi, hj]
  · have e : (B - A) * (B - A) = conjStarAlgAut ℝ _ U (diagonal (fun i => (d i - h.eigenvalues i)^2)) := by
      conv_lhs => rw [hAe]
      simp only [B, ← map_sub, ← map_mul, diagonal_sub, diagonal_mul_diagonal, sq]
    rw [e, conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, trace_diagonal]

end OMA.S_mo_383132

theorem OMA.solution : type_of% @OMA.S_mo_383132.main := OMA.S_mo_383132.solution_aux
