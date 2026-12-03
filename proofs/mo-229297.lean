import OMAStatements.S_mo_229297
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_229297.main := by
  intro Ω _ μ _ n X δ t hn hδ ht hX hindep
  have hc : 0 < (n : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hct : 0 < (n : ℝ) ^ (1 + δ) * t := mul_pos hc ht
  have hS : MemLp (∑ i, X i) 2 μ := by
    have h := memLp_finsetSum Finset.univ fun i _ => hX i
    simpa only [← Finset.sum_apply] using h
  have hint : ∀ i ∈ Finset.univ, Integrable (X i) μ :=
    fun i _ => (hX i).integrable (by norm_num)
  have hsum_int : (∫ u, (∑ i, X i) u ∂μ) = ∑ i, ∫ u, X i u ∂μ := by
    simp_rw [Finset.sum_apply]
    exact integral_finsetSum Finset.univ hint
  have hset :
      {ω | t ≤ |(∑ i, X i ω) / (n : ℝ) ^ (1 + δ) -
          (∑ i, ∫ u, X i u ∂μ) / (n : ℝ) ^ (1 + δ)|} =
        {ω | (n : ℝ) ^ (1 + δ) * t ≤ |(∑ i, X i) ω - ∫ u, (∑ i, X i) u ∂μ|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hsum_int, Finset.sum_apply, ← sub_div, abs_div, abs_of_pos hc, le_div_iff₀ hc, mul_comm]
  rw [hset]
  have hcheb := meas_ge_le_variance_div_sq hS hct
  have hvar : variance (∑ i, X i) μ = ∑ i, variance (X i) μ :=
    IndepFun.variance_sum (fun i _ => hX i) (by simpa using hindep)
  rw [hvar] at hcheb
  exact hcheb
