import OMAStatements.S_arxiv_2302_01156

open OMA.S_arxiv_2302_01156 MeasureTheory
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_01156.main := by
  intro Ω _ μ _ T a n _ hIntegrable hMoment x y
  let s := Finset.Icc a n
  calc
    (∫ ω, bandField T a n x ω * bandField T a n y ω ∂μ) =
        ∫ ω, (normalization a n) ^ 2 *
          (∑ i ∈ s, ∑ j ∈ s, T i x ω * T j y ω) ∂μ := by
      congr 1
      funext ω
      unfold bandField
      rw [mul_mul_mul_comm, ← pow_two, Finset.sum_mul]
      congr 1
      simp_rw [s, Finset.mul_sum]
    _ = (normalization a n) ^ 2 * ∑ i ∈ s, kernel i x y := by
      rw [integral_const_mul, integral_finsetSum s
        (fun i _ => integrable_finsetSum s (fun j _ => hIntegrable i j x y))]
      refine congrArg ((normalization a n) ^ 2 * ·) (Finset.sum_congr rfl ?_)
      intro i hi
      rw [integral_finsetSum s (fun j _ => hIntegrable i j x y)]
      simp [hMoment, hi]
