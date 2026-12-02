import OMAStatements.S_mo_488551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_488551.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · ext g
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨a, b, c⟩, rfl⟩
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    · rintro ⟨h1, h2⟩
      refine ⟨⟨g 0 1, 0, g 1 0⟩, ?_⟩
      rw [Matrix.det_fin_two, h2] at h1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h2] <;> linear_combination -h1
  · simp [Matrix.det_fin_two]
  · intro a b c h
    have := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
