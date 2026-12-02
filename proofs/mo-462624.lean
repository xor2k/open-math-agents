import OMAStatements.S_mo_462624

open Matrix
open OMA.S_mo_462624

theorem OMA.solution : type_of% @OMA.S_mo_462624.main := by
  intro n a B
  let A : Matrix (Fin n ⊕ Fin n) Unit ℝ := Matrix.of fun i _ => Sum.elim a 0 i
  change (fromBlocks 1 0 A (fromBlocks 1 B 0 1)).transpose *
    Ω n * fromBlocks 1 0 A (fromBlocks 1 B 0 1) = Ω n ↔
      a = 0 ∧ B.transpose = B
  -- The lower-right block of the difference is `B - Bᵀ`.
  simp only [Ω, fromBlocks_transpose, transpose_one, transpose_zero, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_neg, fromBlocks_inj, ← sub_eq_add_neg, sub_eq_zero, zero_sub, true_and]
  constructor
  · rintro ⟨_, _, hcolumn, hsymm⟩
    refine ⟨funext fun i => ?_, hsymm.symm⟩
    have hi := congrArg (fun N : Matrix (Fin n ⊕ Fin n) Unit ℝ => N (Sum.inr i) ()) hcolumn
    simpa [A, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using hi
  · rintro ⟨ha, hB⟩
    have hzero : A = 0 := by
      ext (i | i) j <;> simp [A, ha]
    simp [hzero, hB]
