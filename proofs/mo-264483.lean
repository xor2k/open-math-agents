import OMAStatements.S_mo_264483
import Mathlib.Tactic.Ring

open OMA.S_mo_264483

theorem OMA.solution : type_of% @OMA.S_mo_264483.main := by
  intro R inst
  have scale (A : Matrix (Fin 2) (Fin 2) R) (v w : Fin 2 → R) :
      areaForm (A.mulVec v) (A.mulVec w) = A.det * areaForm v w := by
    simp only [areaForm, Matrix.det_fin_two, Matrix.mulVec_apply, dotProduct, Matrix.row, Fin.sum_univ_two]
    ring
  refine ⟨scale, ?_, ?_⟩
  · intro A
    constructor
    · intro h
      have e := h ![1, 0] ![0, 1]
      rw [scale] at e
      simpa [areaForm] using e
    · intro h v w
      rw [scale, h, one_mul]
  · intro A v w
    rw [scale, A.prop, one_mul]
