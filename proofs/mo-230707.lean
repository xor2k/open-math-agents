import OMAStatements.S_mo_230707

open Filter Topology
open OMA.S_mo_230707

namespace OMA.Mo230707

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The finite-rank operators form a linear subspace. -/
private def finiteRankOperators : Submodule 𝕜 (X →L[𝕜] X) where
  carrier := {T | IsFiniteRank T}
  zero_mem' := by
    change FiniteDimensional 𝕜 (LinearMap.range (0 : X →ₗ[𝕜] X))
    rw [LinearMap.range_zero]
    infer_instance
  add_mem' {T U} hT hU := by
    change IsFiniteRank T at hT
    change IsFiniteRank U at hU
    let : FiniteDimensional 𝕜 (LinearMap.range (T : X →ₗ[𝕜] X)) := hT
    let : FiniteDimensional 𝕜 (LinearMap.range (U : X →ₗ[𝕜] X)) := hU
    exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le T.toLinearMap U.toLinearMap)
  smul_mem' a T hT := by
    change IsFiniteRank T at hT
    let : FiniteDimensional 𝕜 (LinearMap.range (T : X →ₗ[𝕜] X)) := hT
    exact Submodule.finiteDimensional_of_le (LinearMap.range_smul_le_range T.toLinearMap a)

/-- Weak convergence against coordinate functionals on a finite product gives norm closure
of any convex set containing the net, by Hahn–Banach separation. The separation argument
follows mo-383985 and uses the real-part form of separation as in mo-403406. -/
private theorem mem_closure_of_pointWeak {α ι : Type*} [Fintype α] {l : Filter ι} [l.NeBot]
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    {C : Set (α → X)} (hC : Convex ℝ C)
    {z : α → X} {y : ι → α → X} (hy : ∀ i, y i ∈ C)
    (h : ∀ (j : α) (f : StrongDual 𝕜 X),
      Tendsto (fun i => f (y i j)) l (𝓝 (f (z j)))) :
    z ∈ closure C := by
  classical
  by_contra hz
  obtain ⟨L, b, hLb, hb⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hC.closure isClosed_closure hz
  let f (j : α) : StrongDual 𝕜 X :=
    L.comp (ContinuousLinearMap.single 𝕜 (fun _ : α => X) j)
  have hL : Tendsto (fun i => L (y i)) l (𝓝 (L z)) := by
    simpa only [f, ContinuousLinearMap.sum_comp_single] using
      (tendsto_finsetSum Finset.univ (fun j _ => h j (f j)))
  have hlim : Tendsto (fun i => RCLike.re (L (y i))) l (𝓝 (RCLike.re (L z))) :=
    (RCLike.continuous_re.tendsto _).comp hL
  exact hb.not_ge (le_of_tendsto' hlim fun i => (hLb _ (subset_closure (hy i))).le)

/-- Finite tuples can be approximated simultaneously with the original operator norm bound. -/
private theorem approximate_finite {ι : Type*} {l : Filter ι} [l.NeBot]
    {S : ι → X →L[𝕜] X} {lam : ℝ}
    (hRank : ∀ i, IsFiniteRank (S i)) (hNorm : ∀ i, ‖S i‖ ≤ lam)
    (hWeak : ∀ (x : X) (f : StrongDual 𝕜 X), Tendsto (fun i => f (S i x)) l (𝓝 (f x)))
    (s : Finset X) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : X →L[𝕜] X, IsFiniteRank T ∧ ‖T‖ ≤ lam ∧ ∀ x ∈ s, ‖T x - x‖ < ε := by
  classical
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X
  let eval : (X →L[𝕜] X) →ₗ[𝕜] (s → X) :=
    { toFun := fun T j => T j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let K := convexHull ℝ (Set.range S)
  let C := (eval.restrictScalars ℝ) '' K
  have hC : Convex ℝ C := (convex_convexHull ℝ _).linear_image _
  have hz : (fun j : s => (j : X)) ∈ closure C :=
    mem_closure_of_pointWeak hC
      (fun i => ⟨S i, subset_convexHull ℝ _ (Set.mem_range_self i), rfl⟩)
      (fun j f => hWeak j f)
  obtain ⟨_, ⟨T, hTK, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hz ε hε
  have hAdmissible :
      K ⊆ (↑((finiteRankOperators (𝕜 := 𝕜) (X := X)).restrictScalars ℝ) :
        Set (X →L[𝕜] X)) ∩ Metric.closedBall 0 lam :=
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact ⟨hRank i, by simpa using hNorm i⟩)
      (Submodule.convex _ |>.inter (convex_closedBall _ _))
  obtain ⟨hT, hBound⟩ := hAdmissible hTK
  refine ⟨T, hT, by simpa using hBound, fun x hx => ?_⟩
  let j : s := ⟨x, hx⟩
  have hCoord := (dist_le_pi_dist (fun j : s => (j : X)) (eval T) j).trans_lt hdist
  rw [dist_comm, dist_eq_norm] at hCoord
  exact hCoord

end OMA.Mo230707

theorem OMA.solution : type_of% @OMA.S_mo_230707.main := by
  classical
  intro 𝕜 _ X _ _ _ lam h
  obtain ⟨ι, _, _, _, S, hRank, hNorm, hWeak⟩ := h
  have hApprox (p : Finset X × ℕ) :
      ∃ T : X →L[𝕜] X, IsFiniteRank T ∧ ‖T‖ ≤ lam ∧
        ∀ x ∈ p.1, ‖T x - x‖ < 1 / ((p.2 : ℝ) + 1) :=
    OMA.Mo230707.approximate_finite hRank hNorm hWeak p.1 (by positivity)
  choose T hT hBound hError using hApprox
  refine ⟨Finset X × ℕ, inferInstance, inferInstance, inferInstance, T, hT, hBound, ?_⟩
  intro x
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨({x}, n), fun p hp => ?_⟩
  have hx : x ∈ p.1 := hp.1 (Finset.mem_singleton_self x)
  have hn' : 1 / ((p.2 : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hp.2 1)
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using
    (hError p x hx).trans_le (hn'.trans hn.le)
