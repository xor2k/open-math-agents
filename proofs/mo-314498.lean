import OMAStatements.S_mo_314498

theorem OMA.solution : type_of% @OMA.S_mo_314498.main := by
  constructor
  · intro x hx
    funext i
    exact (Finset.sum_mul_self_eq_zero_iff Finset.univ x).mp (by simpa only [pow_two] using hx.1)
      i (Finset.mem_univ i)
  · dsimp only
    refine ⟨?_, ?_, one_ne_zero⟩
    · norm_num [Fin.sum_univ_succ, Complex.I_sq]
    · have h : Odd (3 : ℕ) := by decide
      norm_num [Fin.sum_univ_succ, h.neg_pow, Complex.I_pow_three]
