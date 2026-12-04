import OMAStatements.S_mo_395977
open OMA.S_mo_395977
open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_395977.main := by
  intro X Y _ _ h
  obtain ⟨K, hK, hcofinal⟩ := h
  let B : ℕ × ℕ → Set (C(X, Y) × C(X, Y)) := fun i =>
    {fg | ∀ x ∈ K i.1, dist (fg.1 x) (fg.2 x) < 1 / ((i.2 : ℝ) + 1)}
  have hb : (uniformity C(X, Y)).HasBasis (fun _ : ℕ × ℕ => True) B := by
    refine ContinuousMap.hasBasis_compactConvergenceUniformity.to_hasBasis ?_ ?_
    · rintro ⟨L, U⟩ ⟨hL, hU⟩
      obtain ⟨n, hn⟩ := hcofinal L hL
      obtain ⟨ε, hε, hεU⟩ := Metric.uniformity_basis_dist.mem_iff.mp hU
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      refine ⟨(n, m), trivial, ?_⟩
      intro fg hfg x hx
      have hclosed : IsClosed {z : X | dist (fg.1 z) (fg.2 z) ≤ 1 / ((m : ℝ) + 1)} :=
        isClosed_le (fg.1.continuous.dist fg.2.continuous) continuous_const
      have hsub : closure (K n) ⊆
          {z : X | dist (fg.1 z) (fg.2 z) ≤ 1 / ((m : ℝ) + 1)} :=
        closure_minimal (fun z hz => (hfg z hz).le) hclosed
      exact hεU (lt_of_le_of_lt (hsub (hn hx)) hm)
    · rintro ⟨n, m⟩ _
      let V : Set (Y × Y) := {p | dist p.1 p.2 < 1 / ((m : ℝ) + 1)}
      have hV : V ∈ uniformity Y :=
        Metric.uniformity_basis_dist_inv_nat_succ.mem_iff.mpr ⟨m, trivial, Subset.rfl⟩
      exact ⟨(K n, V), ⟨hK n, hV⟩, Subset.rfl⟩
  letI : (uniformity C(X, Y)).IsCountablyGenerated := hb.isCountablyGenerated
  letI : FirstCountableTopology C(X, Y) := UniformSpace.firstCountableTopology _
  infer_instance
