import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R20_H2_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H1_R1.H1 := by
  classical
  intro T
  let slope (pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
    (pq.1 0 - pq.2 0) / (pq.2 1 - pq.1 1)
  let bad : Finset ℝ := (T.product T).image slope
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ bad := by
    first
    | exact Finset.exists_notMem bad
    | exact Finset.exists_not_mem bad
  let coord (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj i).toLinearMap
  refine ⟨coord 0 + t • coord 1, ?_⟩
  intro p hp q hq heq
  change p ∈ T at hp
  change q ∈ T at hq
  change p 0 + t * p 1 = q 0 + t * q 1 at heq
  have h₁ : p 1 = q 1 := by
    by_contra hne
    have hden : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hslope : slope (p, q) = t := by
      change (p 0 - q 0) / (q 1 - p 1) = t
      apply (div_eq_iff hden).2
      linear_combination heq
    apply ht
    change t ∈ (T.product T).image slope
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, hslope⟩
  have h₀ : p 0 = q 0 := by
    rw [h₁] at heq
    exact add_right_cancel heq
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
