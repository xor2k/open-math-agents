import OMAStatements.S_mo_325603
import Mathlib

open MeasureTheory

namespace OMAH325603
open OMA.S_mo_325603 MeasureTheory

def outer {ι κ : Type} (x : ι → ℝ) (y : κ → ℝ) : ι × κ → ℝ := fun ij => x ij.1 * y ij.2

lemma cube_sub {ι : Type} [Finite ι] (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    x ∈ convexHull ℝ ((Set.univ : Set ι).pi (fun _ => ({-1, 1} : Set ℝ))) := by
  rw [convexHull_pi]
  intro i _
  rw [convexHull_pair, segment_eq_Icc (by norm_num)]
  exact abs_le.1 (hx i)

lemma sign_of_mem {ι : Type} (y : ι → ℝ) (hy : y ∈ (Set.univ : Set ι).pi (fun _ => ({-1, 1} : Set ℝ))) :
    ∃ b : ι → Bool, y = fun j => signValue (b j) := by
  classical
  refine ⟨fun j => decide (y j = 1), ?_⟩
  funext j
  have := hy j (Set.mem_univ _)
  rcases this with h | h
  · simp [h, signValue]
  · rw [Set.mem_singleton_iff] at h; simp [h, signValue]

lemma key {ι κ : Type} [Finite ι] [Finite κ] (x : ι → ℝ) (y : κ → ℝ) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1) :
    outer x y ∈ convexHull ℝ (signProducts ι κ) := by
  have hA : ∀ a : ι → Bool, outer (fun i => signValue (a i)) y ∈ convexHull ℝ (signProducts ι κ) := by
    intro a
    have hc : Convex ℝ {y' : κ → ℝ | outer (fun i => signValue (a i)) y' ∈ convexHull ℝ (signProducts ι κ)} := by
      intro u hu v hv s t hs ht hst
      have : outer (fun i => signValue (a i)) (s • u + t • v) =
          s • outer (fun i => signValue (a i)) u + t • outer (fun i => signValue (a i)) v := by
        funext ij; simp [outer]; ring
      change outer (fun i => signValue (a i)) (s • u + t • v) ∈ convexHull ℝ (signProducts ι κ)
      rw [this]
      exact convex_convexHull ℝ _ hu hv hs ht hst
    have hsub : (Set.univ : Set κ).pi (fun _ => ({-1, 1} : Set ℝ)) ⊆
        {y' : κ → ℝ | outer (fun i => signValue (a i)) y' ∈ convexHull ℝ (signProducts ι κ)} := by
      intro y' hy'
      obtain ⟨b, rfl⟩ := sign_of_mem y' hy'
      apply subset_convexHull
      exact ⟨(a, b), rfl⟩
    exact convexHull_min hsub hc (cube_sub y hy)
  have hc : Convex ℝ {x' : ι → ℝ | outer x' y ∈ convexHull ℝ (signProducts ι κ)} := by
    intro u hu v hv s t hs ht hst
    have : outer (s • u + t • v) y = s • outer u y + t • outer v y := by
      funext ij; simp [outer]; ring
    change outer (s • u + t • v) y ∈ convexHull ℝ (signProducts ι κ)
    rw [this]
    exact convex_convexHull ℝ _ hu hv hs ht hst
  have hsub : (Set.univ : Set ι).pi (fun _ => ({-1, 1} : Set ℝ)) ⊆
      {x' : ι → ℝ | outer x' y ∈ convexHull ℝ (signProducts ι κ)} := by
    intro x' hx'
    obtain ⟨a, rfl⟩ := sign_of_mem x' hx'
    exact hA a
  exact convexHull_min hsub hc (cube_sub x hx)

end OMAH325603

theorem OMA.solution : type_of% @OMA.S_mo_325603.main := by
  intro ι κ _ _ C
  constructor
  · rintro ⟨Ω, m, μ, hμ, X, Y, hX, hY, hXb, hYb, hC⟩
    set f : Ω → ι × κ → ℝ := fun ω => OMAH325603.outer (fun i => X i ω) (fun j => Y j ω) with hf
    have hfm : Measurable f := by
      rw [measurable_pi_iff]; intro ij
      exact (hX ij.1).mul (hY ij.2)
    have hfb : ∀ ω, ‖f ω‖ ≤ 1 := by
      intro ω
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun ij => ?_
      simp only [hf, OMAH325603.outer, Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (hXb _ _) (abs_nonneg _) (hYb _ _)
    have hfi : Integrable f μ := Integrable.of_bound hfm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hfb)
    have hCf : C = ∫ ω, f ω ∂μ := by
      funext ij
      rw [hC ij.1 ij.2]
      have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × κ => ℝ) ij).integral_comp_comm hfi
      simpa [hf, OMAH325603.outer] using this
    rw [hCf]
    apply Convex.integral_mem (convex_convexHull ℝ _)
    · exact (Set.finite_range _).isClosed_convexHull (𝕜 := ℝ)
    · exact Filter.Eventually.of_forall fun ω => OMAH325603.key _ _ (hXb · ω) (hYb · ω)
    · exact hfi
  · intro hC
    rw [OMA.S_mo_325603.signProducts, convexHull_range_eq_exists_affineCombination] at hC
    obtain ⟨s, w, hw0, hw1, hC⟩ := hC
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hC
    classical
    let T := (ι → Bool) × (κ → Bool)
    let μ : Measure T := ∑ t ∈ s, ENNReal.ofReal (w t) • Measure.dirac t
    have hμ : IsProbabilityMeasure μ := by
      constructor
      simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg hw0, hw1, ENNReal.ofReal_one]
    refine ⟨T, inferInstance, μ, hμ, fun i t => OMA.S_mo_325603.signValue (t.1 i),
      fun j t => OMA.S_mo_325603.signValue (t.2 j), fun i => measurable_of_finite _,
      fun j => measurable_of_finite _, ?_, ?_, ?_⟩
    · intro i t; show |OMA.S_mo_325603.signValue _| ≤ 1
      unfold OMA.S_mo_325603.signValue; split_ifs <;> simp
    · intro i t; show |OMA.S_mo_325603.signValue _| ≤ 1
      unfold OMA.S_mo_325603.signValue; split_ifs <;> simp
    · intro i j
      rw [← hC]
      simp only [μ]
      rw [integral_finsetSum_measure]
      · simp only [integral_smul_measure, integral_dirac, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [ENNReal.toReal_ofReal (hw0 t ht)]
      · intro t _
        exact Integrable.smul_measure Integrable.of_finite ENNReal.ofReal_ne_top
