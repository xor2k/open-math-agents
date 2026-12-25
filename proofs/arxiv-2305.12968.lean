import OMAStatements.S_arxiv_2305_12968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_12968.main := by
  intro r s d
  have hd : d = 1 - r * s := rfl
  clear_value d s
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hd] <;> ring
  · intro h
    have h1 : r / d * d = r := div_mul_cancel₀ r h
    have h2 : d * (-s / d) = -s := mul_div_cancel₀ (-s) h
    have h3 : r / d * d * (-s / d) + d⁻¹ = 1 := by
      field_simp
      rw [hd]; ring
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h2.symm
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h1.symm
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h3.symm
