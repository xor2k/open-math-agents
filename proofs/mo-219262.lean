import OMAStatements.S_mo_219262

theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ hN hd
  have h1 : ∑ k ∈ Finset.range N, ζ ^ (d * k) = ∑ k ∈ Finset.range N, (ζ ^ d) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_mul]
  rw [h1]
  have hmul : (ζ ^ d - 1) * ∑ k ∈ Finset.range N, (ζ ^ d) ^ k = (ζ ^ d) ^ N - 1 := by
    rw [mul_comm, geom_sum_mul]
  have hpow : (ζ ^ d) ^ N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hN, one_pow]
  rw [hpow, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hd)
