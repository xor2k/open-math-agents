import OMAStatements.S_mo_390369

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_390369.main := by
  have hf : (X ^ 3 : Polynomial ℂ).natDegree = 3 := natDegree_X_pow 3
  refine ⟨X ^ 3, 1, monic_X_pow 3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf]
    decide
  · rw [hf]
    decide
  · intro g _ _ hg s hs hgs
    rw [hf] at hg
    have hzero := eq_zero_of_dvd_of_natDegree_lt hgs (by omega)
    rw [hzero]
    exact dvd_zero _
  · refine ⟨X ^ 2, ?_⟩
    intro s hs hdiv
    have hdeg : (X ^ 2 - s).natDegree ≤ 2 := by
      exact (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow 2).le (hs.trans (by decide)))
    have hlt : (X ^ 2 - s).natDegree < (X ^ 3 : Polynomial ℂ).natDegree := by
      omega
    have hzero := eq_zero_of_dvd_of_natDegree_lt hdiv hlt
    have hscoeff : s.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff 2) hzero
    simp [coeff_sub, coeff_X_pow_self, hscoeff] at hcoeff
  · intro p
    refine ⟨C (p.coeff 0), by simp, 3, pow_dvd_pow_of_dvd ?_ 3⟩
    exact X_dvd_iff.mpr (by simp [coeff_sub])
