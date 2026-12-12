import OMAStatements.S_mo_501691

theorem OMA.solution : type_of% @OMA.S_mo_501691.main := by
  intro A _ _ _ x hx
  have hs := summable_geometric_of_norm_lt_one hx
  exact ⟨hs, isUnit_one_sub_of_norm_lt_one hx, hs.one_sub_mul_tsum_pow,
    hs.tsum_pow_mul_one_sub⟩
