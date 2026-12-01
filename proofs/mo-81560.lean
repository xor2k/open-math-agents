import OMAStatements.S_mo_81560
import Mathlib

open scoped Matrix
open OMA.S_mo_81560

theorem OMA.solution : type_of% @OMA.S_mo_81560.main := by
  intro ι _ _ K hK
  rw [packed, weights, ← Matrix.fromBlocks_diagonal, Matrix.fromCols_mul_fromBlocks,
    Matrix.transpose_fromCols]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.fromCols_mul_fromRows,
    Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, hK]
  rw [← Matrix.smul_eq_mul_diagonal, ← Matrix.smul_eq_mul_diagonal]
  -- The quadratic and constant terms cancel, leaving four copies of K scaled by 1/4.
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.mul_one, Matrix.one_mul]
  module
