import OMAStatements.S_mo_390369
open OMA.S_mo_390369
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_390369.main := by
  refine ⟨(X : P) ^ 3, 1, monic_X.pow 3, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [natDegree_X_pow]
    decide
  · intro g _ _ hg s hs hgs
    by_cases hz : s = 0
    · simp [hz]
    · have hle := natDegree_le_of_dvd hgs hz
      rw [natDegree_X_pow] at hg
      omega
  · refine ⟨(X : P) ^ 2, ?_⟩
    intro s hs hdiv
    have hne : (X : P) ^ 2 - s ≠ 0 := by
      intro h
      have hdeg := congrArg natDegree (sub_eq_zero.mp h)
      rw [natDegree_X_pow] at hdeg
      omega
    have hlo := natDegree_le_of_dvd hdiv hne
    have hhi := natDegree_sub_le ((X : P) ^ 2) s
    rw [natDegree_X_pow] at hlo hhi
    omega
  · intro p
    refine ⟨C (p.coeff 0), by simp, 3, ?_⟩
    have h : (X : P) ∣ p - C (p.coeff 0) := by
      rw [X_dvd_iff]
      simp
    exact pow_dvd_pow_of_dvd h 3
