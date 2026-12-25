import OMAStatements.S_mo_383657
import Mathlib

open OMA.S_mo_383657 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_383657.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C IsMono IsInj; rfl
  · intro C _ IsInj
    constructor
    · intro hinj X
      obtain ⟨I, hI, f, hf⟩ := hinj X.unop
      refine ⟨Opposite.op I, hI, f.op, ?_⟩
      exact ⟨fun {Z} g1 g2 h => Quiver.Hom.unop_inj (by
        have h' := congrArg Quiver.Hom.unop h
        exact (@CategoryTheory.Mono.right_cancellation _ _ _ _ f hf Z.unop g1.unop g2.unop h'))⟩
    · intro hproj X
      obtain ⟨P, hP, f, hf⟩ := hproj (Opposite.op X)
      refine ⟨P.unop, hP, f.unop, ?_⟩
      exact ⟨fun {Z} g1 g2 h => Quiver.Hom.op_inj (by
        have h' := congrArg Quiver.Hom.op h
        exact (@CategoryTheory.Epi.left_cancellation _ _ _ _ f hf (Opposite.op Z) g1.op g2.op h'))⟩
  · intro n
    have hdiag : ∀ i : Fin (n + 1), beilMat n i i = 1 := by
      intro i; simp [beilMat, beilChi]
    have hzero : ∀ i j : Fin (n + 1), j < i → beilMat n i j = 0 := by
      intro i j hij
      have hnot : ¬ i ≤ j := not_le_of_gt hij
      simp [beilMat, beilChi, hnot]
    have htri : (beilMat n).BlockTriangular id := fun i j hij => hzero i j hij
    have hdet : (beilMat n).det = 1 := by
      rw [Matrix.BlockTriangular.det htri]
      simp [Matrix.toSquareBlock_def, hdiag]
    exact ⟨hdiag, hzero, hdet⟩
  · refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [beilMat, beilChi, beilMat2Inv, Matrix.mul_apply, Fin.sum_univ_three] <;> decide
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [beilMat, beilChi, beilMat2Inv, Matrix.mul_apply, Fin.sum_univ_three] <;> decide
    · have hzero : ∀ i j : Fin 3, j < i → beilMat 2 i j = 0 := by
        intro i j hij
        have hnot : ¬ i ≤ j := not_le_of_gt hij
        simp [beilMat, beilChi, hnot]
      have htri : (beilMat 2).BlockTriangular id := fun i j hij => hzero i j hij
      rw [Matrix.BlockTriangular.det htri]
      simp [Matrix.toSquareBlock_def, beilMat, beilChi]
