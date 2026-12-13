import OMAStatements.S_mo_280568
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.RingTheory.Ideal.Operations

theorem OMA.solution : type_of% @OMA.S_mo_280568.main := by
  intro R _ I n
  refine ⟨{
    carrier := {A | ∀ j : Fin (n + 1),
      A.val (Fin.last n) j - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j ∈ I}
    one_mem' := by
      intro j
      simp
    mul_mem' := by
      intro A B hA hB j
      have hmul : (A * B).val (Fin.last n) j -
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j =
          (∑ k : Fin (n + 1),
            (A.val (Fin.last n) k -
              (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) k) * B.val k j) +
          (B.val (Fin.last n) j -
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j) := by
        have h1 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * B.val = B.val := Matrix.one_mul _
        have h1' : ∑ k : Fin (n + 1),
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) k * B.val k j =
            B.val (Fin.last n) j := by
          simpa [Matrix.mul_apply] using congrFun (congrFun h1 (Fin.last n)) j
        simp only [Units.val_mul, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, h1']
        ring
      rw [hmul]
      apply I.add_mem
      · apply I.sum_mem
        intro k _
        exact I.mul_mem_right _ (hA k)
      · exact hB j
    inv_mem' := by
      intro A hA j
      have hmul : A.val * A⁻¹.val = 1 := Units.mul_inv A
      have hrow : ∑ k : Fin (n + 1), A.val (Fin.last n) k * A⁻¹.val k j =
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hmul (Fin.last n)) j
      have h1 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * A⁻¹.val = A⁻¹.val :=
        Matrix.one_mul _
      have h1' : ∑ k : Fin (n + 1),
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) k * A⁻¹.val k j =
          A⁻¹.val (Fin.last n) j := by
        simpa [Matrix.mul_apply] using congrFun (congrFun h1 (Fin.last n)) j
      have hid : A⁻¹.val (Fin.last n) j -
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j =
          - ∑ k : Fin (n + 1),
            (A.val (Fin.last n) k -
              (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) k) * A⁻¹.val k j := by
        simp only [sub_mul, Finset.sum_sub_distrib, hrow, h1']
        ring
      rw [hid]
      apply I.neg_mem
      apply I.sum_mem
      intro k _
      exact I.mul_mem_right _ (hA k)
  }, ?_⟩
  intro A
  rfl
