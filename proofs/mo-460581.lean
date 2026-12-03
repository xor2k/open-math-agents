import OMAStatements.S_mo_460581
open OMA.S_mo_460581
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_460581.main := by
  intro a b h
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![a^2, a*b; a*b, b^2]
  change P.transpose = P ∧ P * P * P - P = 0 ∧
    ∀ v : Fin 2 → ℝ, 0 ≤ ∑ i, ∑ j, v i * P i j * v j
  have hp : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination a^2 * h
    · linear_combination a*b * h
    · linear_combination a*b * h
    · linear_combination b^2 * h
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.transpose_apply]
  · simp [hp]
  · intro v
    have hq : (∑ i, ∑ j, v i * P i j * v j) = (a*v 0 + b*v 1)^2 := by
      simp [P, Fin.sum_univ_two]
      ring
    rw [hq]
    exact sq_nonneg _
