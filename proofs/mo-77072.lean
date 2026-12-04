import OMAStatements.S_mo_77072
open OMA.S_mo_77072
open Set Metric Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_77072.main := by
  intro p hp n hn
  dsimp only
  rintro ⟨f, hf, himage⟩
  have hc : IsClosed (closedBall (0 : Fin n → ℚ_[p]) 1 \ {0}) := by
    rw [← himage]
    exact ((isCompact_closedBall _ _).image_of_continuousOn hf).isClosed
  have hnorm : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let s : ℕ → Fin n → ℚ_[p] := fun k _ => (p : ℚ_[p]) ^ k
  have hs : Tendsto s atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm
  have hmem : ∀ k, s k ∈ closedBall (0 : Fin n → ℚ_[p]) 1 \ {0} := by
    intro k
    constructor
    · rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      change ‖(p : ℚ_[p]) ^ k‖ ≤ 1
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hnorm.le
    · rw [mem_singleton_iff]
      intro heq
      have i : Fin n := ⟨0, by omega⟩
      exact (pow_ne_zero k hp0) (congrFun heq i)
  exact (hc.mem_of_tendsto hs (Eventually.of_forall hmem)).2 (mem_singleton 0)
