import OMAStatements.S_arxiv_1901_02140

open scoped BigOperators
open OMA.S_arxiv_1901_02140

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_02140.main := by
  intro r d t m μ hr hμr _ ht _ htest hdim
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have ht_one : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < t := by linarith
  have hμ_pos : 0 < μ := (Real.sqrt_nonneg _).trans_lt hμr
  let s := Real.sqrt (μ ^ 2 - r)
  have hs_sq : s ^ 2 = μ ^ 2 - r := by
    apply Real.sq_sqrt
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg (r : ℝ)) hμr.le 2
    rw [Real.sq_sqrt hr_pos.le] at h
    exact sub_nonneg.mpr h
  let total : ℝ := ∑ i, (m i : ℝ)
  let bound : ℝ := (total + s * t) / μ
  have hbound : (d : ℝ) ≤ bound := by
    change (d : ℝ) ≤ (total + s * t) / μ
    have h := (div_le_iff₀ ht_pos).mp htest
    change μ * (d : ℝ) - total ≤ s * t at h
    apply (le_div_iff₀ hμ_pos).2
    linarith
  have hbound_sq : (d : ℝ) ^ 2 ≤ bound ^ 2 :=
    pow_le_pow_left₀ hd_nonneg hbound 2
  have htotal_nonneg : 0 ≤ total := Finset.sum_nonneg fun i _ => Nat.cast_nonneg (m i)
  have hsum_sq : total ^ 2 / (r : ℝ) ≤ ∑ i, (m i : ℝ) ^ 2 := by
    apply (div_le_iff₀ hr_pos).2
    simpa [total] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin r => (m i : ℝ)) (fun _ => (1 : ℝ))
  have hsum :
      (∑ i, (m i : ℝ) * ((m i : ℝ) + 1)) = (∑ i, (m i : ℝ) ^ 2) + total := by
    simp only [total, mul_add, mul_one, pow_two, Finset.sum_add_distrib]
  have hdim' : (t : ℝ) * ((t : ℝ) + 1) - 4 <
      ((d : ℝ) + 2) * ((d : ℝ) + 1) - ((∑ i, (m i : ℝ) ^ 2) + total) := by
    rw [← hsum]
    exact (le_max_left _ _).trans_lt hdim
  have hbound_expand : bound ^ 2 =
      total ^ 2 / μ ^ 2 + 2 * total * s * t / μ ^ 2 +
        (μ ^ 2 - r) / μ ^ 2 * (t : ℝ) ^ 2 := by
    dsimp only [bound]
    rw [← hs_sq, div_pow]
    ring
  have hquadratic : quadratic r μ (total / r) t =
      bound ^ 2 + 3 * bound + 6 - total ^ 2 / r - total - (t : ℝ) * ((t : ℝ) + 1) := by
    rw [hbound_expand]
    unfold quadratic
    dsimp only [bound, s]
    field_simp [hr_pos.ne', hμ_pos.ne']
    ring
  change (1 : ℝ) ≤ t ∧ 0 ≤ total / r ∧ 0 < quadratic r μ (total / r) t
  refine ⟨ht_one, div_nonneg htotal_nonneg hr_pos.le, ?_⟩
  rw [hquadratic]
  nlinarith only [hdim', hsum_sq, hbound, hbound_sq]
