import OMAStatements.S_mo_80275

theorem OMA.solution : type_of% @OMA.S_mo_80275.main := by
  intro R _ v
  have hvv : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := v.mul_inv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; funext i; fin_cases i <;>
      simp [OMA.S_mo_80275.mulTs, OMA.S_mo_80275.qParam] <;> ring
  · intro x; funext i; fin_cases i <;>
      simp [OMA.S_mo_80275.mulTt, OMA.S_mo_80275.qParam] <;> ring
  · intro x; funext i; fin_cases i <;>
      simp [OMA.S_mo_80275.mulTs, OMA.S_mo_80275.mulTt, OMA.S_mo_80275.qParam] <;> ring
  · funext i; fin_cases i <;>
      simp [OMA.S_mo_80275.mulCs, OMA.S_mo_80275.Cs, OMA.S_mo_80275.e1,
            OMA.S_mo_80275.mulTs, OMA.S_mo_80275.qParam] <;>
      (ring_nf; try simp [v.inv_mul])
  · funext i; fin_cases i <;>
      simp [OMA.S_mo_80275.mulCt, OMA.S_mo_80275.Ct, OMA.S_mo_80275.e1,
            OMA.S_mo_80275.mulTt, OMA.S_mo_80275.qParam] <;>
      (ring_nf; try simp [v.inv_mul])
  · funext i; fin_cases i <;>
      simp [OMA.S_mo_80275.mulCs, OMA.S_mo_80275.Cts, OMA.S_mo_80275.mulCt,
            OMA.S_mo_80275.Cs, OMA.S_mo_80275.e1, OMA.S_mo_80275.mulTs,
            OMA.S_mo_80275.mulTt, OMA.S_mo_80275.Csts, OMA.S_mo_80275.qParam] <;>
      (ring_nf; try simp [v.inv_mul])
  · funext i; fin_cases i <;>
      simp [OMA.S_mo_80275.mulCt, OMA.S_mo_80275.Cst, OMA.S_mo_80275.mulCs,
            OMA.S_mo_80275.Ct, OMA.S_mo_80275.e1, OMA.S_mo_80275.mulTs,
            OMA.S_mo_80275.mulTt, OMA.S_mo_80275.Csts, OMA.S_mo_80275.qParam] <;>
      (ring_nf; try simp [v.inv_mul])
  · funext i; fin_cases i
    · simp only [OMA.S_mo_80275.mulCs, OMA.S_mo_80275.Csts, OMA.S_mo_80275.mulTs]
      have h : ((v⁻¹ : Rˣ) : R) ^ 3 * (v : R) = ((v⁻¹ : Rˣ) : R) ^ 2 := by
        calc ((v⁻¹ : Rˣ) : R) ^ 3 * (v : R)
            = ((v⁻¹ : Rˣ) : R) ^ 2 * (((v⁻¹ : Rˣ) : R) * (v : R)) := by ring
          _ = ((v⁻¹ : Rˣ) : R) ^ 2 * 1 := by rw [v.inv_mul]
          _ = ((v⁻¹ : Rˣ) : R) ^ 2 := mul_one _
      linear_combination -h
    · simp only [OMA.S_mo_80275.mulCs, OMA.S_mo_80275.Csts, OMA.S_mo_80275.mulTs, OMA.S_mo_80275.qParam]; ring
    · simp only [OMA.S_mo_80275.mulCs, OMA.S_mo_80275.Csts, OMA.S_mo_80275.mulTs]
      have h : ((v⁻¹ : Rˣ) : R) ^ 2 * (v : R) = ((v⁻¹ : Rˣ) : R) := by
        calc ((v⁻¹ : Rˣ) : R) ^ 2 * (v : R)
            = ((v⁻¹ : Rˣ) : R) * (((v⁻¹ : Rˣ) : R) * (v : R)) := by ring
          _ = ((v⁻¹ : Rˣ) : R) * 1 := by rw [v.inv_mul]
          _ = ((v⁻¹ : Rˣ) : R) := mul_one _
      linear_combination -h
    · simp only [OMA.S_mo_80275.mulCs, OMA.S_mo_80275.Csts, OMA.S_mo_80275.mulTs, OMA.S_mo_80275.qParam]; ring
    · simp only [OMA.S_mo_80275.mulCs, OMA.S_mo_80275.Csts, OMA.S_mo_80275.mulTs]
      have h : ((v⁻¹ : Rˣ) : R) * (v : R) = 1 := v.inv_mul
      linear_combination -h
    · simp only [OMA.S_mo_80275.mulCs, OMA.S_mo_80275.Csts, OMA.S_mo_80275.mulTs, OMA.S_mo_80275.qParam]; ring
  · intro _ heq
    have h1 := congrFun heq (1 : Fin 6)
    simp [OMA.S_mo_80275.mulCs, OMA.S_mo_80275.Cts, OMA.S_mo_80275.mulCt,
          OMA.S_mo_80275.Cs, OMA.S_mo_80275.e1, OMA.S_mo_80275.mulTs,
          OMA.S_mo_80275.mulTt, OMA.S_mo_80275.Csts, OMA.S_mo_80275.qParam] at h1
    exact one_ne_zero (by linear_combination h1 - hvv)
