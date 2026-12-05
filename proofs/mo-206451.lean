import OMAStatements.S_mo_206451

open MvPolynomial
open OMA.S_mo_206451

/-! The graph of `y = x z^(n-1)` contains the `z`-axis and a line in every plane `z = a`. -/

theorem OMA.solution : type_of% @OMA.S_mo_206451.main := by
  intro n hn
  let g : MvPolynomial (Fin 3) ℂ := X 0 * X 2 ^ (n - 1)
  let axis (t : ℂ) : Fin 3 → ℂ := ![0, 0, t]
  let ruling (a t : ℂ) : Fin 3 → ℂ := ![t, t * a ^ (n - 1), a]
  have hvars : (1 : Fin 3) ∉ g.vars := by
    intro h
    rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h
    · simp [vars_X] at h
    · simpa [vars_X] using vars_pow _ _ h
  have hdegree : g.totalDegree = n := by
    dsimp [g]
    rw [totalDegree_mul_of_isDomain (X_ne_zero _) (pow_ne_zero _ (X_ne_zero _)),
      totalDegree_X, totalDegree_X_pow]
    omega
  refine ⟨X 1 - g, Set.range axis, fun a => Set.range (ruling a), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt, totalDegree_neg, hdegree]
    rw [totalDegree_X, totalDegree_neg, hdegree]
    omega
  · simpa [sub_eq_add_neg] using
      (irreducible_mul_X_add 1 (-g) 1 one_ne_zero (by simp)
        (by simpa [vars_neg] using hvars) isRelPrime_one_left)
  · intro p _
    refine ⟨1, ?_⟩
    simp [pderiv_eq_zero_of_notMem_vars hvars]
  · refine ⟨0, ![0, 0, 1], ?_, ?_⟩
    · intro h
      have := congrFun h (2 : Fin 3)
      simp at this
    · apply congrArg Set.range
      funext t i
      fin_cases i <;> simp [axis]
  · rintro p ⟨t, rfl⟩
    simp [g, axis, eval_sub, eval_mul, eval_pow]
  · intro a b hab
    change Set.range (ruling a) = Set.range (ruling b) at hab
    have h : ruling a 0 ∈ Set.range (ruling b) := by
      rw [← hab]
      exact Set.mem_range_self 0
    obtain ⟨t, ht⟩ := h
    exact (show b = a from congrFun ht (2 : Fin 3)).symm
  · intro a
    refine ⟨⟨axis a, ![1, a ^ (n - 1), 0], ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro h
      have := congrFun h (0 : Fin 3)
      simp at this
    · apply congrArg Set.range
      funext t i
      fin_cases i <;> simp [axis, ruling, Pi.add_apply, smul_eq_mul]
    · intro h
      change Set.range (ruling a) = Set.range axis at h
      have hp : ruling a 1 ∈ Set.range axis := by
        rw [← h]
        exact Set.mem_range_self 1
      obtain ⟨t, ht⟩ := hp
      have := congrFun ht (0 : Fin 3)
      simp [axis, ruling] at this
    · rintro p ⟨t, rfl⟩
      simp [g, ruling, eval_sub, eval_mul, eval_pow]
    · exact ⟨axis a, ⟨0, by simp [ruling, axis]⟩, Set.mem_range_self a⟩
