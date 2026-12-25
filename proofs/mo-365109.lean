import OMAStatements.S_mo_365109

theorem OMA.solution : type_of% @OMA.S_mo_365109.main := by
  intro n U hU hne
  obtain ⟨a, ha⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a ha
  have key : ∀ p q : MvPolynomial (Fin n) ℝ,
      (∀ x ∈ U, MvPolynomial.eval x p = MvPolynomial.eval x q) → p = q := by
    intro p q h
    refine MvPolynomial.funext_set (fun i => Set.Ioo (a i - ε) (a i + ε))
      (fun i => Set.Ioo_infinite (by linarith)) ?_
    intro x hx
    apply h
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    have hi := hx i (Set.mem_univ i)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hi.1, hi.2]
  refine ⟨?_, key⟩
  intro p hp
  apply key
  intro x hx
  rw [hp x hx, map_zero]
