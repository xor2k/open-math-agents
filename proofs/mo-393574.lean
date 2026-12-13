import OMAStatements.S_mo_393574

open OMA.S_mo_393574

theorem OMA.solution : type_of% @OMA.S_mo_393574.main := by
  intro n
  have h (q : ℤ) : (q - 1) * projPoly n q = q ^ (n + 1) - 1 :=
    mul_geom_sum q (n + 1)
  refine ⟨h, ?_, ?_⟩
  · simp [projPoly]
  · have e := h (-1)
    rw [pow_succ, neg_one_pow_eq_ite] at e
    split <;> rename_i hn <;> simp [hn] at e <;> omega
