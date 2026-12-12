import OMAStatements.S_mo_484670

theorem OMA.solution : type_of% @OMA.S_mo_484670.main := by
  intro V _ _ G _
  refine ⟨G.isSymm_lapMatrix ℝ, ?_, G.lapMatrix_mulVec_const_eq_zero,
    fun x => G.lapMatrix_mulVec_eq_zero_iff_forall_adj, ?_⟩
  · intro x
    rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' (R := ℝ) x]
    constructor
    · rw [div_eq_mul_inv, one_div, mul_comm]
    · exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        ite_nonneg (sq_nonneg _) le_rfl) (by norm_num)
  · intro h x
    rw [G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
    constructor
    · intro hx
      obtain ⟨v⟩ := h.nonempty
      exact ⟨x v, fun u => hx u v (h.preconnected u v)⟩
    · rintro ⟨c, hc⟩ u v _
      exact (hc u).trans (hc v).symm
