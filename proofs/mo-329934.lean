import OMAStatements.S_mo_329934
import Mathlib

namespace OMA.S_mo_329934

theorem vt_sInf {V : Type*} [AddCommGroup V] [Module ℝ V] (ts : Set (TopologicalSpace V))
    (h : ∀ t ∈ ts, VectorTopology t) : VectorTopology (sInf ts) := by
  have h1 : ∀ t ∈ ts, @IsTopologicalAddGroup V t _ := fun t ht => (h t ht).1
  have h2 : ∀ t ∈ ts, @ContinuousSMul ℝ V _ _ t := fun t ht => (h t ht).2.1
  have h3 : ∀ t ∈ ts, @LocallyConvexSpace ℝ V _ _ _ _ t := fun t ht => (h t ht).2.2
  exact ⟨topologicalAddGroup_sInf h1, continuousSMul_sInf h2, LocallyConvexSpace.sInf h3⟩

theorem vt_induced {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (τ : TopologicalSpace W) (h : VectorTopology τ) (g : V →ₗ[ℝ] W) :
    VectorTopology (τ.induced g) := by
  letI : TopologicalSpace W := τ
  obtain ⟨h1, h2, h3⟩ := h
  letI : TopologicalSpace V := τ.induced g
  show IsTopologicalAddGroup V ∧ ContinuousSMul ℝ V ∧ LocallyConvexSpace ℝ V
  exact ⟨topologicalAddGroup_induced g, continuousSMul_induced g, LocallyConvexSpace.induced g⟩

theorem vt_limit {I : Type*} {E : I → Type*} {V : Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)] [AddCommGroup V] [Module ℝ V]
    (j : ∀ i, E i →ₗ[ℝ] V) : VectorTopology (limitTopology j) := by
  apply vt_sInf
  intro t ht; exact ht.1


end OMA.S_mo_329934

open OMA.S_mo_329934 in
theorem OMA.solution : type_of% @OMA.S_mo_329934.main := by
  intro I E F V W _ _ _ _ _ _ _ _ _ _ j k f g hcomm
  refine ⟨vt_limit j, vt_limit k, ?_⟩
  have hk : ∀ i, @Continuous (F i) W _ (limitTopology k) (k i) := fun i =>
    continuous_sInf_rng.2 fun t ht => ht.2 i
  refine (continuous_iff_le_induced (t₁ := limitTopology j) (t₂ := limitTopology k)).2 ?_
  apply sInf_le
  refine ⟨vt_induced _ (vt_limit k) g, fun i => ?_⟩
  have e : ((g : V → W) ∘ (j i)) = (k i) ∘ (f i) := by
    funext x
    have := congrArg (fun φ => φ x) (hcomm i)
    simpa using this
  rw [continuous_induced_rng, e]
  exact @Continuous.comp _ _ _ _ _ (limitTopology k) _ _ (hk i) (f i).continuous

