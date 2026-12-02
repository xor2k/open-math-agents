import OMAStatements.S_mo_422913
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

open Matrix

namespace OMA.S_mo_422913

private def crossMatrix (a : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -a 2, a 1; a 2, 0, -a 0; -a 1, a 0, 0]

private lemma exists_crossMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : Aᵀ = -A) :
    ∃ a, A = crossMatrix a := by
  have hskew (i j : Fin 3) : A j i = -A i j :=
    congrFun (congrFun hA i) j
  have hdiag (i : Fin 3) : A i i = 0 := by
    linarith only [hskew i i]
  refine ⟨![A 2 1, A 0 2, A 1 0], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossMatrix, hdiag, hskew 1 0, hskew 0 2, hskew 2 1]

private lemma crossMatrix_mulVec (a v : Fin 3 → ℝ) :
    crossMatrix a *ᵥ v = a ⨯₃ v := by
  funext i
  fin_cases i <;> simp [crossMatrix, mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

private lemma crossMatrix_smul (c : ℝ) (a : Fin 3 → ℝ) :
    crossMatrix (c • a) = c • crossMatrix a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix, smul_eq_mul, mul_neg]

-- adapted from `dep` in Erdos211.erdos_211.variants.one_sixth.lean
private lemma exists_smul_of_cross_eq_zero {a b : Fin 3 → ℝ} (ha : a ≠ 0)
    (h : a ⨯₃ b = 0) : ∃ c : ℝ, c • a = b := by
  by_contra! hmul
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr
    ((LinearIndependent.pair_iff' ha).mpr hmul)) h

end OMA.S_mo_422913

open OMA.S_mo_422913 in
theorem OMA.solution : type_of% @OMA.S_mo_422913.main := by
  intro X hX hXne Y hY
  constructor
  · intro hcomm
    obtain ⟨a, rfl⟩ := exists_crossMatrix X hX
    obtain ⟨b, rfl⟩ := exists_crossMatrix Y hY
    have ha : a ≠ 0 := by
      intro ha
      apply hXne
      ext i j
      fin_cases i <;> fin_cases j <;> simp [crossMatrix, ha]
    -- The commutator vanishes, so the image of the axis under Y belongs to the axis.
    have haxis : a ⨯₃ (b ⨯₃ a) = 0 := by
      simpa only [← mulVec_mulVec, crossMatrix_mulVec, cross_self, map_zero,
        LinearMap.zero_apply] using congrArg (fun M => M *ᵥ a) hcomm
    obtain ⟨t, ht⟩ := exists_smul_of_cross_eq_zero ha haxis
    -- The image is also perpendicular to the axis, so Y kills it.
    have htzero : t = 0 := by
      have horth : a ⬝ᵥ b ⨯₃ a = 0 := dot_cross_self b a
      rw [← ht, dotProduct_smul] at horth
      exact (mul_eq_zero.mp horth).resolve_right (mt (dotProduct_self_eq_zero (v := a)).mp ha)
    have hab : a ⨯₃ b = 0 := by
      rw [htzero, zero_smul] at ht
      rw [← cross_anticomm, ← ht, neg_zero]
    obtain ⟨c, rfl⟩ := exists_smul_of_cross_eq_zero ha hab
    exact ⟨c, crossMatrix_smul c a⟩
  · rintro ⟨c, rfl⟩
    rw [Matrix.mul_smul, Matrix.smul_mul]
