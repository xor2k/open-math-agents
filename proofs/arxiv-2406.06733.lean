import OMAStatements.S_arxiv_2406_06733

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_06733.main := by
  intro E _ _ _ J H henergy
  have hcontract (a : E) (ha : a ≠ 0) : ‖H a‖ < ‖a‖ := by
    have hinner : inner ℝ a (-J (H a)) ≤ ‖a‖ * ‖H a‖ := by
      simpa only [norm_neg, J.norm_map] using real_inner_le_norm a (-J (H a))
    have hmul := (henergy a ha).trans_le hinner
    by_contra! hle
    rw [pow_two] at hmul
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hle (norm_nonneg (H a)))) hmul
  refine ⟨hcontract, ?_⟩
  intro hsq
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  have heval : H (H a) = -a := by
    simpa only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] using
      DFunLike.congr_fun hsq a
  have hHa : H a ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at heval
    exact ha (neg_eq_zero.mp heval.symm)
  have hlt : ‖H (H a)‖ < ‖a‖ := (hcontract (H a) hHa).trans (hcontract a ha)
  rw [heval, norm_neg] at hlt
  exact (lt_irrefl _) hlt
