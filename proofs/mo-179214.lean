import OMAStatements.S_mo_179214

private theorem separates_iff_separatingLeft {K E F : Type} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (B : E →ₗ[K] F →ₗ[K] K) :
    (∀ x : E, x ≠ 0 → ∃ y : F, B x y ≠ 0) ↔ B.SeparatingLeft := by
  classical
  constructor
  · intro h x hx
    by_contra hne
    obtain ⟨y, hy⟩ := h x hne
    exact hy (hx y)
  · intro h x hne
    by_contra! hx
    exact hne (h x hx)

/-- The weak topology is induced by the map into the product of the scalar spaces. -/
private theorem separatingLeft_iff_hausdorff {K E F : Type} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [TopologicalSpace K] [T2Space K] (B : E →ₗ[K] F →ₗ[K] K) :
    B.SeparatingLeft ↔ T2Space (WeakBilin B) := by
  rw [LinearMap.separatingLeft_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  constructor
  · intro h
    exact (WeakBilin.isEmbedding h).t2Space
  · intro h
    let _ := h
    have hInducing : Topology.IsInducing (fun (x : WeakBilin B) y => B x y) := ⟨rfl⟩
    intro x x' hxx'
    exact hInducing.injective (funext fun y => LinearMap.congr_fun hxx' y)

theorem OMA.solution : type_of% @OMA.S_mo_179214.main := by
  intro K E F _ _ _ _ _ B
  dsimp only
  refine ⟨and_congr (separates_iff_separatingLeft B) (separates_iff_separatingLeft B.flip), ?_⟩
  intro _ _
  exact and_congr ((separates_iff_separatingLeft B).trans (separatingLeft_iff_hausdorff B))
    ((separates_iff_separatingLeft B.flip).trans (separatingLeft_iff_hausdorff B.flip))
