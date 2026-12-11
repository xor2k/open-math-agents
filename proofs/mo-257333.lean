import OMAStatements.S_mo_257333

open OMA.S_mo_257333

theorem OMA.solution : type_of% @OMA.S_mo_257333.main := by
  classical
  have pointwise :
      ∀ (N : ℕ) (M : Space N ≃L[ℝ] Space N) (i : Fin N) (c : ℝ), 0 < c →
        ∃ s : Space N, ‖s‖ = Real.sqrt N ∧
          (∀ j : Fin N, j ≠ i → angularScore M s j = 0) ∧
          (largeDirections M s c).card ≤ 1 := by
    intro N M i c hc
    let b := EuclideanSpace.basisFun (Fin N) ℝ
    let s : Space N := Real.sqrt N • b i
    have hz (j : Fin N) (hj : j ≠ i) : angularScore M s j = 0 := by
      have horth : inner ℝ (b i) (b j) = 0 := b.inner_eq_zero (Ne.symm hj)
      unfold angularScore dualDirection
      rw [InnerProductGeometry.cos_angle, ContinuousLinearMap.adjoint_inner_right]
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      change (inner ℝ s (b j) / _) ^ 2 / _ = 0
      simp [s, real_inner_smul_left, horth]
    refine ⟨s, ?_, hz, ?_⟩
    · simp [s, norm_smul, b.norm_eq_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    · have hN : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
      have hs : largeDirections M s c ⊆ {i} := by
        intro j hj
        have hle : c / (N : ℝ) ^ 3 ≤ angularScore M s j :=
          (Finset.mem_filter.mp (show j ∈ Finset.univ.filter
            (fun k => c / (N : ℝ) ^ 3 ≤ angularScore M s k) from hj)).2
        by_contra hm
        have hji : j ≠ i := fun h => hm (Finset.mem_singleton.mpr h)
        rw [hz j hji] at hle
        exact (not_le_of_gt (div_pos hc (pow_pos hN 3))) hle
      simpa using Finset.card_le_card hs
  refine ⟨pointwise, ?_⟩
  intro M h
  obtain ⟨c, d, hc, hd, N₀, h⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
  let N := max N₀ (n + 1)
  have hN₀ : N₀ ≤ N := le_max_left _ _
  have hnN : n + 1 ≤ N := le_max_right _ _
  have hN : 0 < N := by omega
  have hnN' : (n : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show n ≤ N by omega)
  obtain ⟨s, hs, _, hcard⟩ := pointwise N (M N) ⟨0, hN⟩ c hc
  have hupper : ((largeDirections (M N) s c).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  have hlower : 1 < d * (N : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hd).mp (hn.trans_le hnN')
  exact (not_le_of_gt hlower) ((h N hN₀ hN s hs).trans hupper)
