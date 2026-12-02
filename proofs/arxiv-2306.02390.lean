import OMAStatements.S_arxiv_2306_02390
import Mathlib

namespace OMA.Aux2306
open OMA.S_arxiv_2306_02390

set_option maxHeartbeats 4000000 in
lemma l1 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) : xbar F a ^ 2 = 1 := by
  rw [pow_two]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xbar, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp [h2])

set_option maxHeartbeats 4000000 in
lemma l2 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) : ybar F ^ 3 = 1 := by
  rw [pow_succ, pow_two]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ybar, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> (try field_simp) <;> (try ring_nf) <;> (try simp [h2])

set_option maxHeartbeats 4000000 in
lemma l3 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) : (ybar F).det = 1 := by
  simp [ybar, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  field_simp

set_option maxHeartbeats 4000000 in
lemma l4 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a).transpose * J F * xbar F a = J F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xbar, J, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;> (try field_simp) <;> (try ring_nf) <;> (try simp [h2])

set_option maxHeartbeats 4000000 in
lemma l5 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    (ybar F).transpose * J F * ybar F = J F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ybar, J, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;> (try field_simp) <;> (try ring_nf) <;> (try simp [h2])

set_option maxHeartbeats 4000000 in
lemma l6 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a * ybar F).trace = -(a + a⁻¹) := by
  simp [xbar, ybar, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  field_simp

end OMA.Aux2306

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_02390.main := by
  intro F _ h2 a ha
  exact ⟨OMA.Aux2306.l1 F h2 a ha, OMA.Aux2306.l2 F h2, OMA.Aux2306.l3 F h2, OMA.Aux2306.l4 F h2 a ha,
    OMA.Aux2306.l5 F h2, OMA.Aux2306.l6 F h2 a ha⟩
