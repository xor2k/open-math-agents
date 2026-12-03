import OMAStatements.S_arxiv_2605_30499

open OMA.S_arxiv_2605_30499

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30499.main := by
  intro Ω _ μ _ V β hβ
  have hfun :
      (fun ω => Real.exp (-V ω) ^ β * |Real.log (Real.exp (-V ω))|) =
        (fun ω => |(-V ω)| ^ (1 : ℕ) * Real.exp (β * (-V ω))) := by
    funext ω
    rw [← Real.exp_mul, Real.log_exp, pow_one, mul_comm (-V ω) β]
    exact mul_comm _ _
  rw [hfun]
  exact ProbabilityTheory.integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet hβ 1
