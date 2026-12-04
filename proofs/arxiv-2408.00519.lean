import OMAStatements.S_arxiv_2408_00519

open OMA.S_arxiv_2408_00519

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_00519.main := by
  intro α ν x hα h
  have hα₂ : 0 < α ^ 2 := pow_pos hα 2
  have hdiv : (4 * x ^ 2 - 4 * ν * x) / α ^ 2 ≤ 1 := by
    rw [sub_div]
    linarith
  have hquad := (div_le_iff₀ hα₂).mp hdiv
  have hrad : 0 ≤ ν ^ 2 + α ^ 2 := add_nonneg (sq_nonneg ν) (sq_nonneg α)
  have hsquare : (2 * x - ν) ^ 2 ≤ (Real.sqrt (ν ^ 2 + α ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt hrad]
    nlinarith only [hquad]
  have habs := sq_le_sq.mp hsquare
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_le] at habs
  constructor <;> linarith [habs.1, habs.2]
