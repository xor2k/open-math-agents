import OMAStatements.S_mo_270682

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_270682.main := by
  intro K _ _ _ _ b hb0 hb1 ⟨a, ha, hs⟩
  obtain ⟨M, hM⟩ := ha.norm.bddAbove_range_of_cofinite
  set M' := max M 1 with hM'
  have hM'pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have key : ∀ n : ℕ, ‖b‖ ^ n ≤ M' * ‖b‖ ^ (2 * n) := by
    intro n
    have hterm : ∀ i : ℤ, ‖a i * (OMA.S_mo_270682.coeffZ i n : K) * (b^2)^n‖ ≤ M' * ‖b‖ ^ (2 * n) := by
      intro i
      rw [norm_mul, norm_mul, norm_pow, norm_pow, ← pow_mul]
      have h1 : ‖a i‖ ≤ M' := le_trans (hM ⟨i, rfl⟩) (le_max_left _ _)
      have h2 : ‖((OMA.S_mo_270682.coeffZ i n : ℤ) : K)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one K _
      have h3 : 0 ≤ ‖b‖ ^ (2 * n) := by positivity
      calc ‖a i‖ * ‖((OMA.S_mo_270682.coeffZ i n : ℤ) : K)‖ * ‖b‖ ^ (2 * n)
          ≤ M' * 1 * ‖b‖ ^ (2 * n) := by gcongr
        _ = M' * ‖b‖ ^ (2 * n) := by ring
    have := le_of_tendsto' (hs n).norm (fun s => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i _ => hterm i))
    simpa [norm_pow] using this
  have ht : Tendsto (fun n : ℕ => ‖b‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hb1
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (inv_pos.mpr hM'pos))).exists
  have hk := key n
  have hpos : 0 < ‖b‖ ^ n := pow_pos (norm_pos_iff.mpr hb0) n
  rw [pow_mul', sq] at hk
  have : 1 ≤ M' * ‖b‖ ^ n := by
    have : ‖b‖ ^ n * 1 ≤ ‖b‖ ^ n * (M' * ‖b‖ ^ n) := by nlinarith
    exact le_of_mul_le_mul_left this hpos
  have : M' * ‖b‖ ^ n < 1 := by
    calc M' * ‖b‖ ^ n < M' * M'⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hM'pos.ne'
  linarith
