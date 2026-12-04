import OMAStatements.S_mo_503981

open OMA.S_mo_503981

theorem OMA.solution : type_of% @OMA.S_mo_503981.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro a p
    have ha : (a : R) * (↑(a⁻¹) : R) = 1 := by
      rw [← Units.val_mul]
      simp
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [contract, cocharacter, Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, p.property.1,
        mul_comm (a : R) (p.val 0 0), mul_assoc, ha]
  · intro a
    constructor
    · intro h
      let p : Parabolic R := ⟨!![1, 1; 0, 1], by
        constructor
        · rfl
        · simp [Matrix.det_fin_two]⟩
      have hentry : (a : R) * (a : R) = (a : R) := by
        simpa [rees, diagonalAction, contract, p] using
          congrArg (fun q : Parabolic R × R => q.1.val 0 1) (h (p, 1))
      have hinv : (↑(a⁻¹) : R) * (a : R) = 1 := by
        rw [← Units.val_mul]
        simp
      apply Units.ext
      simpa [← mul_assoc, hinv] using
        congrArg (fun x : R => (↑(a⁻¹) : R) * x) hentry
    · rintro rfl q
      apply Prod.ext
      · apply Subtype.ext
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [rees, diagonalAction, contract]
      · simp [rees, diagonalAction]
  · intro a q
    apply Prod.ext
    · apply Subtype.ext
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [rees, diagonalAction, sourceAction, contract, mul_assoc]
    · rfl
