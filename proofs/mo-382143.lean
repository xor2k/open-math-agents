import OMAStatements.S_mo_382143

/- Local collision mechanism only. In a domain specializing to a field of characteristic p, a nontrivial p-th root collapses to one. Its displacement divides p via the geometric sum. This does not realize the root in an elliptic surface Picard group. -/
open OMA.S_mo_382143

theorem OMA.solution : type_of% @OMA.S_mo_382143.main := by
  intro R k _ _ _ p hp _ φ ζ hz hne
  constructor
  · have e : (φ ζ - 1) ^ p = 0 := by
      rw [sub_pow_char, ← map_pow, hz, map_one, one_pow, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero e)
  · have hs : ∑ i ∈ Finset.range p, ζ ^ i = 0 := by
      apply (mul_eq_zero.mp (show (∑ i ∈ Finset.range p, ζ ^ i) * (ζ - 1) = 0 by
        rw [geom_sum_mul, hz, sub_self])).resolve_right (sub_ne_zero.mpr hne)
    have hd : ζ - 1 ∣ ∑ i ∈ Finset.range p, (ζ ^ i - 1) := by
      apply Finset.dvd_sum
      intro i _
      exact ⟨_, (geom_sum_mul ζ i).symm.trans (mul_comm _ _)⟩
    simpa [Finset.sum_sub_distrib, hs] using hd
