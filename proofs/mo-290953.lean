import OMAStatements.S_mo_290953

open OMA.S_mo_290953

theorem OMA.solution : type_of% @OMA.S_mo_290953.main := by
  intro I J _ r q α hα_nonneg hα_le hr hq hr_sum hq_sum i
  constructor
  · intro j
    exact add_nonneg
      (mul_nonneg hα_nonneg (hr j))
      (mul_nonneg (sub_nonneg.mpr hα_le) (hq i j))
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hr_sum, hq_sum i, mul_one]
    ring
