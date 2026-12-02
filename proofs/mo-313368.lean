import OMAStatements.S_mo_313368

-- The sum is determined by its first term and its shifted tail.
-- adapted from `hasSum_geometric_normedField` in proofs/mo-412631.lean
private theorem half_geometric_sum : HasSum (fun n : ℕ => (-(1/2 : ℂ))^n) (2/3 : ℂ) := by
  have hnorm : ‖-(1/2 : ℂ)‖ < 1 := by
    norm_num [norm_neg, norm_div, Complex.norm_ofNat]
  have hsummable : Summable (fun n : ℕ => (-(1/2 : ℂ))^n) :=
    summable_geometric_of_norm_lt_one hnorm
  obtain ⟨s, hs⟩ := hsummable
  have hshift : HasSum (fun n : ℕ => (-(1/2 : ℂ))^(n+1)) (-(1/2 : ℂ) * s) := by
    simpa only [pow_succ'] using hs.mul_left (-(1/2 : ℂ))
  have htail : HasSum (fun n : ℕ => (-(1/2 : ℂ))^(n+1)) (s - 1) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hs
  have hsum : s = (2/3 : ℂ) := by
    linear_combination (-2/3 : ℂ) * hshift.unique htail
  rwa [← hsum]

theorem OMA.solution : type_of% @OMA.S_mo_313368.main := by
  intro G _
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact MonoidAlgebra.single_ne_zero.mpr (by norm_num)
  · rw [MonoidAlgebra.one_def, ← MonoidAlgebra.single_add, MonoidAlgebra.single_mul_single,
      mul_one]
    congr 1
    norm_num
  · simpa only [← mul_pow, neg_one_mul] using half_geometric_sum
