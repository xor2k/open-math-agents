import OMAStatements.S_mo_279555

open OMA.S_mo_279555

theorem OMA.solution : type_of% @OMA.S_mo_279555.main := by
  intro K _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M
    constructor
    · intro h
      have h₀ : M 1 0 = 0 := by
        have h' := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 1 1) h
        simpa [Matrix.mul_apply, Fin.sum_univ_two, nilpotent] using h'
      have h₁ : M 0 0 = M 1 1 := by
        have h' := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) h
        simpa [Matrix.mul_apply, Fin.sum_univ_two, nilpotent] using h'
      refine ⟨(M 0 0, M 0 1), ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [h₀, ← h₁]
      · intro p hp
        apply Prod.ext
        · have hp' := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 0) hp
          simpa using hp'.symm
        · have hp' := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) hp
          simpa using hp'.symm
    · rintro ⟨p, rfl, _⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, nilpotent]
  · intro v
    constructor
    · intro h
      have h₀ : v 1 = 0 := by
        have h' := congrFun h 0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nilpotent] using h'
      refine ⟨v 0, ?_, ?_⟩
      · funext i
        fin_cases i <;> simp [h₀]
      · intro a ha
        have ha' := congrFun ha 0
        simpa using ha'.symm
    · rintro ⟨a, rfl, _⟩
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nilpotent]
  · intro v
    constructor
    · intro h
      have h₀ : v 0 = 0 := by
        have h' := congrFun h 1
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, nilpotent] using h'
      refine ⟨v 1, ?_, ?_⟩
      · funext i
        fin_cases i <;> simp [h₀]
      · intro a ha
        have ha' := congrFun ha 1
        simpa using ha'.symm
    · rintro ⟨a, rfl, _⟩
      funext i
      fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, nilpotent]
  · norm_num [Matrix.det_fin_two]
