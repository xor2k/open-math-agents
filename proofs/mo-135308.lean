import OMAStatements.S_mo_135308

open scoped ContDiff Manifold
open OMA.S_mo_135308

private abbrev ZeroModel := Fin 0 → ℝ
private abbrev ThreePermutations := Equiv.Perm (Fin 3)

/-- The permutation action on three points has a nontrivial stabilizer and a zero-dimensional slice. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135308.main) := by
  intro bound
  let : TopologicalSpace ThreePermutations := ⊥
  have : DiscreteTopology ThreePermutations := ⟨rfl⟩
  let : ChartedSpace ZeroModel ThreePermutations := ChartedSpace.ofDiscreteTopology
  let : ChartedSpace ZeroModel (Fin 3) := ChartedSpace.ofDiscreteTopology
  have : IsManifold 𝓘(ℝ, ZeroModel) ∞ ThreePermutations := IsManifold.of_discreteTopology ∞
  have : IsManifold 𝓘(ℝ, ZeroModel) ∞ (Fin 3) := IsManifold.of_discreteTopology ∞
  have : LieGroup 𝓘(ℝ, ZeroModel) ∞ ThreePermutations :=
    { contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  have smooth : ContMDiff (𝓘(ℝ, ZeroModel).prod 𝓘(ℝ, ZeroModel)) 𝓘(ℝ, ZeroModel) ∞
      (fun p : ThreePermutations × Fin 3 => p.1 • p.2) :=
    contMDiff_of_discreteTopology
  have oriented : preservesOrientation (n := 0) (G := ThreePermutations) (M := (Fin 3)) := by
    refine ⟨chartAt ZeroModel, fun x => ⟨mem_chart_source ZeroModel x, IsManifold.chart_mem_maximalAtlas x⟩, ?_⟩
    intro g x y z _ _
    rw [LinearMap.det_eq_one_of_subsingleton]
    exact zero_lt_one
  let H := MulAction.stabilizer ThreePermutations (0 : Fin 3)
  have closedH : IsClosed (H : Set ThreePermutations) := isClosed_discrete _
  have nontrivialH : H ≠ ⊥ := by
    intro heq
    have hswap : Equiv.swap (1 : Fin 3) 2 ∈ H :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    rw [heq, Subgroup.mem_bot] at hswap
    exact (by decide : Equiv.swap (1 : Fin 3) 2 ≠ 1) hswap
  have hx : (0 : Fin 3) ∈ orbitType H := by
    refine ⟨1, fun k => ?_⟩
    simpa only [one_mul, inv_one, mul_one] using
      (MulAction.mem_stabilizer_iff (a := (0 : Fin 3)) (g := k))
  have impossible := bound 0 0 ThreePermutations (Fin 3) smooth oriented H closedH nontrivialH 0 hx
  simp at impossible
