import OMAStatements.S_mo_120316

open Filter Set Manifold Bundle
open scoped ContDiff Topology ENNReal

namespace OMAHelper

noncomputable def metricOf (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ContMDiffRiemannianMetric (𝓘(ℝ, F)) ∞ F (fun x : F ↦ TangentSpace (𝓘(ℝ, F)) x) :=
  { (riemannianMetricVectorSpace F) with
    contMDiff := (riemannianMetricVectorSpace F).contMDiff.of_le le_top }

noncomputable def mk (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] : OMA.S_mo_120316.PointedRiemannian where
  model := F
  carrier := F
  point := 0
  metric := metricOf F
  intrinsic := by
    have h : IsRiemannianManifold 𝓘(ℝ, F) F := inferInstance
    exact h

end OMAHelper

open OMA.S_mo_120316 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120316.main) := by
  rintro ⟨t, ht⟩
  letI := t
  let M := OMAHelper.mk ℝ
  let N := OMAHelper.mk (EuclideanSpace ℝ (Fin 0))
  let seq : ℕ → PointedRiemannian := fun n => if n = 0 then N else M
  have hT : Tendsto seq atTop (nhds M) := by
    apply (tendsto_const_nhds (x := M) (f := atTop)).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [seq, show n ≠ 0 by omega]
  obtain ⟨f, hf, -⟩ := (ht seq M).2 hT 1 one_pos
  have h0 := (hf 0).2.1
  have hinj := h0.injective
  have hm0 : (0 : ℝ) ∈ ball M 1 := by
    show edist (0:ℝ) 0 < ENNReal.ofReal 1
    simp
  have hm1 : (1/2 : ℝ) ∈ ball M 1 := by
    show edist (1/2:ℝ) 0 < ENNReal.ofReal 1
    rw [edist_dist]
    norm_num
  have hsub : ∀ a b : (seq 0).carrier, a = b := fun a b => by
    change EuclideanSpace ℝ (Fin 0) at a b
    exact Subsingleton.elim a b
  have := @hinj ⟨(0:ℝ), hm0⟩ ⟨(1/2 : ℝ), hm1⟩ (hsub _ _)
  rw [Subtype.ext_iff] at this
  change (0:ℝ) = 1/2 at this
  norm_num at this
