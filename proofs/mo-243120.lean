import OMAStatements.S_mo_243120

open OMA.S_mo_243120

theorem OMA.solution : type_of% @OMA.S_mo_243120.main := by
  intro V _ _ _ Z S
  let T : Set V := closure ((fun v : V => ‖v‖⁻¹ • v) '' (S \ {0}))
  change (∃ D : ℝ, 0 < D ∧ ∀ v ∈ S, ‖v‖ ≤ D * ‖Z v‖) ↔
    Disjoint T ((Z.ker : Submodule ℝ V) : Set V)
  have hc : Continuous (fun v : V => ‖Z v‖) :=
    Z.continuous_of_finiteDimensional.norm
  have hn (v : V) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hZ (v : V) : ‖Z (‖v‖⁻¹ • v)‖ = ‖v‖⁻¹ * ‖Z v‖ := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
  have hmem (v : V) (hv : v ∈ S) (hv0 : v ≠ 0) : ‖v‖⁻¹ • v ∈ T :=
    subset_closure ⟨v, ⟨hv, fun h => hv0 (Set.mem_singleton_iff.mp h)⟩, rfl⟩
  constructor
  · rintro ⟨D, _, hD⟩
    have hbound : T ⊆ {x : V | 1 ≤ D * ‖Z x‖} := by
      apply closure_minimal _ (isClosed_le continuous_const (continuous_const.mul hc))
      rintro _ ⟨v, ⟨hv, hv0⟩, rfl⟩
      have hv' : v ≠ 0 := fun h => hv0 (Set.mem_singleton_iff.mpr h)
      change 1 ≤ D * ‖Z (‖v‖⁻¹ • v)‖
      calc
        1 = ‖v‖⁻¹ * ‖v‖ := (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')).symm
        _ ≤ ‖v‖⁻¹ * (D * ‖Z v‖) :=
          mul_le_mul_of_nonneg_left (hD v hv) (inv_nonneg.mpr (norm_nonneg v))
        _ = D * ‖Z (‖v‖⁻¹ • v)‖ := by rw [hZ]; ring
    refine Set.disjoint_left.mpr ?_
    intro x hx hxker
    have hxzero : Z x = 0 := LinearMap.mem_ker.mp hxker
    have hxbound : 1 ≤ D * ‖Z x‖ := hbound hx
    rw [hxzero, norm_zero, mul_zero] at hxbound
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hxbound
  · intro hd
    by_cases hne : T.Nonempty
    · have hsub : T ⊆ Metric.sphere (0 : V) 1 := by
        apply closure_minimal _ Metric.isClosed_sphere
        rintro _ ⟨v, ⟨_, hv0⟩, rfl⟩
        rw [Metric.mem_sphere, dist_zero_right]
        exact hn v (fun h => hv0 (Set.mem_singleton_iff.mpr h))
      have hcompact : IsCompact T :=
        (isCompact_sphere (0 : V) 1).of_isClosed_subset isClosed_closure hsub
      obtain ⟨u, hu, hmin⟩ := hcompact.exists_isMinOn hne hc.continuousOn
      have hupos : 0 < ‖Z u‖ := by
        apply norm_pos_iff.mpr
        intro he
        exact Set.disjoint_left.mp hd hu (LinearMap.mem_ker.mpr he)
      refine ⟨‖Z u‖⁻¹, inv_pos.mpr hupos, ?_⟩
      intro v hv
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hb : ‖Z u‖ ≤ ‖Z (‖v‖⁻¹ • v)‖ := hmin (hmem v hv hv0)
        rw [hZ, ← div_eq_inv_mul] at hb
        rw [← div_eq_inv_mul]
        apply (le_div_iff₀ hupos).mpr
        rw [mul_comm]
        exact (le_div_iff₀ (norm_pos_iff.mpr hv0)).mp hb
    · refine ⟨1, zero_lt_one, ?_⟩
      intro v hv
      by_cases hv0 : v = 0
      · simp [hv0]
      · exact (hne ⟨_, hmem v hv hv0⟩).elim
