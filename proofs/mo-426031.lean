import OMAStatements.S_mo_426031

open Matrix OMA.S_mo_426031

/-- A nonorthogonal complex structure can give a coordinate swap an invertible linear part. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426031.main) := by
  intro h
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -2; 1 / 2, 0]
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let e : Fin 0 → Fin 2 → ℝ := Fin.elim0
  let r : Fin 0 → Matrix (Fin 2) (Fin 2) ℝ := Fin.elim0
  have hJ : J * J = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hA : A.transpose * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hdet : (linearPart J A).det = 9 / 16 := by
    norm_num [linearPart, J, A, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hker (v : Fin 2 → ℝ) :
      (linearPart J A).transpose *ᵥ v = 0 ↔ v ∈ Submodule.span ℝ (Set.range e) := by
    have hdet' : (linearPart J A).transpose.det ≠ 0 := by
      rw [Matrix.det_transpose, hdet]
      norm_num
    have hrange : Set.range e = ∅ := by simp
    rw [hrange, Submodule.span_empty, Submodule.mem_bot]
    exact ⟨Matrix.eq_zero_of_mulVec_eq_zero hdet', by rintro rfl; simp⟩
  have hB := h 2 0 J A e r hJ hA linearIndependent_empty_type
    (fun i => Fin.elim0 i) hker (fun i => Fin.elim0 i)
  have hprod : (List.ofFn r).prod * A = A := by simp
  have hdetA : A.det = 1 := hprod ▸ hB.2.1
  norm_num [A, Matrix.det_fin_two] at hdetA
