import OMAStatements.S_mo_278893

theorem OMA.solution : type_of% @OMA.S_mo_278893.main := by
  refine ⟨fun x y => |x - y|, fun x y => min |x - y| 1, fun x => x / 2,
    rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro ε hε
    constructor
    · exact ⟨ε, hε, fun x y h => (min_le_left |x - y| 1).trans_lt h⟩
    · refine ⟨min ε 1, lt_min_iff.mpr ⟨hε, zero_lt_one⟩, ?_⟩
      intro x y h
      change min |x - y| 1 < min ε 1 at h
      have h₁ := h.trans_le (min_le_right ε 1)
      have hd : |x - y| < 1 :=
        (min_lt_iff.mp h₁).resolve_right (lt_irrefl 1)
      rw [min_eq_left hd.le] at h
      exact h.trans_le (min_le_left ε 1)
  · intro x y
    change |x / 2 - y / 2| = (1 / 2 : ℝ) * |x - y|
    rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      div_eq_mul_inv, one_div, mul_comm]
  · rintro ⟨c, _, hc, h⟩
    have hpair := h 2 0
    norm_num at hpair
    exact (not_le_of_gt hc) hpair
