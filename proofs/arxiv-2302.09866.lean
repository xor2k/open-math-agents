import OMAStatements.S_arxiv_2302_09866

open OMA.S_arxiv_2302_09866
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09866.main := by
  intro Ω mΩ μ hμ X hm a b hb
  have hparam : ((‖b - a‖₊ / 2) ^ 2 : NNReal) =
      ⟨(b - a) ^ 2 / 4, by positivity⟩ := by
    apply Subtype.ext
    change (((‖b - a‖₊ / 2) ^ 2 : NNReal) : ℝ) = (b - a) ^ 2 / 4
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
      coe_nnnorm, Real.norm_eq_abs, div_pow, sq_abs] <;> norm_num
  rw [← hparam]
  exact ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hm hb
