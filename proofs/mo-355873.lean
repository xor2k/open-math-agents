import OMAStatements.S_mo_355873

open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_355873.main := by
  intro K L _ _ _ _ B i
  have : FiniteDimensional K L := Module.Finite.of_basis B.basis
  have hcont : Continuous (B.basis.coord i) :=
    LinearMap.continuous_of_finiteDimensional (B.basis.coord i)
  have hclosed : IsClosed ((B.basis.coord i).ker : Set L) :=
    isClosed_singleton.preimage hcont
  have hne : ((B.basis.coord i).ker : Set L).Nonempty := ⟨0, Submodule.zero_mem _⟩
  have hself : (B.basis.coord i) (B.basis i) = 1 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hnot : B.basis i ∉ ((B.basis.coord i).ker : Set L) := by
    rw [SetLike.mem_coe, LinearMap.mem_ker, hself]
    exact one_ne_zero
  have hpos : 0 < Metric.infDist (B.basis i) ((B.basis.coord i).ker : Set L) := by
    refine lt_of_le_of_ne Metric.infDist_nonneg (fun h => hnot ?_)
    have hmem : B.basis i ∈ closure ((B.basis.coord i).ker : Set L) :=
      (hclosed.closure_eq ▸ (Metric.mem_closure_iff_infDist_zero hne).mpr h.symm)
    exact hclosed.closure_subset hmem
  refine ⟨hpos, fun a => ?_⟩
  by_cases ha : a i = 0
  · simp [ha]
    exact mul_nonneg (inv_nonneg.mpr Metric.infDist_nonneg) (norm_nonneg _)
  · have hcoord : (B.basis.coord i) (∑ j, a j • B.gen ^ (j : ℕ)) = a i := by
      simp_rw [← B.basis_eq_pow, map_sum, map_smul, smul_eq_mul,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp
    let y : L := (a i)⁻¹ • ∑ j, a j • B.gen ^ (j : ℕ)
    have hy_mem : B.basis i - y ∈ ((B.basis.coord i).ker : Set L) := by
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hself]
      dsimp only [y]
      rw [map_smul, hcoord, smul_eq_mul, inv_mul_cancel₀ ha, sub_self]
    have hd : Metric.infDist (B.basis i) ((B.basis.coord i).ker : Set L) ≤ ‖y‖ := by
      calc Metric.infDist (B.basis i) ((B.basis.coord i).ker : Set L)
          ≤ dist (B.basis i) (B.basis i - y) := Metric.infDist_le_dist_of_mem hy_mem
        _ = ‖y‖ := by simp
    have hd' : Metric.infDist (B.basis i) ((B.basis.coord i).ker : Set L) ≤
        ‖a i‖⁻¹ * ‖∑ j, a j • B.gen ^ (j : ℕ)‖ := by
      simpa [y, norm_smul, norm_inv] using hd
    have hna : 0 < ‖a i‖ := norm_pos_iff.mpr ha
    calc ‖a i‖
        = (Metric.infDist (B.basis i) ((B.basis.coord i).ker : Set L))⁻¹ *
            (Metric.infDist (B.basis i) ((B.basis.coord i).ker : Set L) * ‖a i‖) := by
          field_simp [hpos.ne']
      _ ≤ (Metric.infDist (B.basis i) ((B.basis.coord i).ker : Set L))⁻¹ *
            ((‖a i‖⁻¹ * ‖∑ j, a j • B.gen ^ (j : ℕ)‖) * ‖a i‖) := by
          gcongr
      _ = (Metric.infDist (B.basis i) ((B.basis.coord i).ker : Set L))⁻¹ *
            ‖∑ j, a j • B.gen ^ (j : ℕ)‖ := by
          field_simp [hna.ne']
