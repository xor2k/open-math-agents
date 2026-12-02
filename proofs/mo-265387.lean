import OMAStatements.S_mo_265387

/-!
If every subset of `V` has bounded image under a real linear functional `f : V →ₗ[ℝ] ℝ`,
then in particular `f '' Set.univ` is bounded in `ℝ`, which forces `f = 0` by homogeneity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_265387.main := by
  intro V _ _ f hf
  have hbdd : Bornology.IsBounded (f '' Set.univ) := hf Set.univ
  rcases hbdd.subset_closedBall 0 with ⟨R, hR⟩
  ext v
  simp only [LinearMap.zero_apply]
  by_contra hv
  have h1 : f (((|R| + 1) / f v) • v) ∈ f '' Set.univ := ⟨_, Set.mem_univ _, rfl⟩
  have h2 := hR h1
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, map_smul, smul_eq_mul,
    div_mul_cancel₀ _ hv, abs_of_pos (by positivity)] at h2
  linarith [le_abs_self R]
