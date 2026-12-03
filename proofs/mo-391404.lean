import OMAStatements.S_mo_391404
import Mathlib

open OMA.S_mo_391404

lemma two_mul_mul_div_cancel (a b : ℝ) {x : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    2 * a * b * (x / (a * b)) = 2 * x := by
  have hd : a * b ≠ 0 := mul_ne_zero ha hb
  have h : x / (a * b) * (a * b) = x := by field_simp
  calc 2 * a * b * (x / (a * b))
      = 2 * (x / (a * b) * (a * b)) := by ring
    _ = 2 * x := by rw [h]

lemma vec_law_of_cosines (u v : EuclideanSpace ℝ (Fin 2)) :
    2 * ‖u‖ * ‖v‖ * Real.cos (InnerProductGeometry.angle u v) =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [norm_zero, zero_sub, norm_neg]
    ring
  rcases eq_or_ne v 0 with rfl | hv
  · rw [norm_zero, sub_zero]
    ring
  have hnu : ‖u‖ ≠ 0 := fun h => hu (norm_eq_zero.mp h)
  have hnv : ‖v‖ ≠ 0 := fun h => hv (norm_eq_zero.mp h)
  rw [InnerProductGeometry.cos_angle, two_mul_mul_div_cancel ‖u‖ ‖v‖ hnu hnv, norm_sub_sq_real]
  ring

lemma law_of_cosines (X Y Z : EuclideanSpace ℝ (Fin 2)) :
    2 * dist X Y * dist Y Z * Real.cos (EuclideanGeometry.angle X Y Z) =
      dist X Y ^ 2 + dist Y Z ^ 2 - dist X Z ^ 2 := by
  rw [EuclideanGeometry.angle, dist_comm Y Z]
  simp only [vsub_eq_sub, dist_eq_norm]
  have hsub : X - Z = (X - Y) - (Z - Y) := by abel
  rw [hsub]
  exact vec_law_of_cosines (X - Y) (Z - Y)

lemma two_mul_sin_half_sq (θ : ℝ) : 2 * Real.sin (θ / 2) ^ 2 = 1 - Real.cos θ := by
  have h1 : θ / 2 + θ / 2 = θ := by ring
  have h2 := Real.cos_add (θ / 2) (θ / 2)
  rw [h1, ← sq (Real.cos (θ / 2)), ← sq (Real.sin (θ / 2))] at h2
  have h3 := Real.sin_sq_add_cos_sq (θ / 2)
  linarith

lemma two_mul_cos_half_sq (θ : ℝ) : 2 * Real.cos (θ / 2) ^ 2 = 1 + Real.cos θ := by
  have h1 : θ / 2 + θ / 2 = θ := by ring
  have h2 := Real.cos_add (θ / 2) (θ / 2)
  rw [h1, ← sq (Real.cos (θ / 2)), ← sq (Real.sin (θ / 2))] at h2
  have h3 := Real.sin_sq_add_cos_sq (θ / 2)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_391404.main := by
  intro A B C D
  have hA := law_of_cosines D A B
  rw [dist_comm D B] at hA
  have hC := law_of_cosines B C D
  have hsinA := two_mul_sin_half_sq (EuclideanGeometry.angle D A B)
  have hcosA := two_mul_cos_half_sq (EuclideanGeometry.angle D A B)
  have hsinC := two_mul_sin_half_sq (EuclideanGeometry.angle B C D)
  have hcosC := two_mul_cos_half_sq (EuclideanGeometry.angle B C D)
  constructor
  · calc dist A B * dist D A * Real.sin (EuclideanGeometry.angle D A B / 2) ^ 2 +
          dist B C * dist C D * Real.cos (EuclideanGeometry.angle B C D / 2) ^ 2
        = (dist A B * dist D A * (2 * Real.sin (EuclideanGeometry.angle D A B / 2) ^ 2) +
            dist B C * dist C D * (2 * Real.cos (EuclideanGeometry.angle B C D / 2) ^ 2)) / 2 := by
            ring
      _ = (dist A B * dist D A * (1 - Real.cos (EuclideanGeometry.angle D A B)) +
            dist B C * dist C D * (1 + Real.cos (EuclideanGeometry.angle B C D))) / 2 := by
            rw [hsinA, hcosC]
      _ = (2 * dist A B * dist D A -
            2 * dist D A * dist A B * Real.cos (EuclideanGeometry.angle D A B) +
            2 * dist B C * dist C D +
            2 * dist B C * dist C D * Real.cos (EuclideanGeometry.angle B C D)) / 4 := by
            ring
      _ = (2 * dist A B * dist D A - (dist D A ^ 2 + dist A B ^ 2 - dist B D ^ 2) +
            2 * dist B C * dist C D + (dist B C ^ 2 + dist C D ^ 2 - dist B D ^ 2)) / 4 := by
            rw [hA, hC]
      _ = ((dist A B + dist B C + dist C D + dist D A) / 2 - dist A B) *
            ((dist A B + dist B C + dist C D + dist D A) / 2 - dist D A) := by
            ring
  · calc dist B C * dist C D * Real.sin (EuclideanGeometry.angle B C D / 2) ^ 2 +
          dist A B * dist D A * Real.cos (EuclideanGeometry.angle D A B / 2) ^ 2
        = (dist B C * dist C D * (2 * Real.sin (EuclideanGeometry.angle B C D / 2) ^ 2) +
            dist A B * dist D A * (2 * Real.cos (EuclideanGeometry.angle D A B / 2) ^ 2)) / 2 := by
            ring
      _ = (dist B C * dist C D * (1 - Real.cos (EuclideanGeometry.angle B C D)) +
            dist A B * dist D A * (1 + Real.cos (EuclideanGeometry.angle D A B))) / 2 := by
            rw [hsinC, hcosA]
      _ = (2 * dist B C * dist C D -
            2 * dist B C * dist C D * Real.cos (EuclideanGeometry.angle B C D) +
            2 * dist A B * dist D A +
            2 * dist D A * dist A B * Real.cos (EuclideanGeometry.angle D A B)) / 4 := by
            ring
      _ = (2 * dist B C * dist C D - (dist B C ^ 2 + dist C D ^ 2 - dist B D ^ 2) +
            2 * dist A B * dist D A + (dist D A ^ 2 + dist A B ^ 2 - dist B D ^ 2)) / 4 := by
            rw [hC, hA]
      _ = ((dist A B + dist B C + dist C D + dist D A) / 2 - dist B C) *
            ((dist A B + dist B C + dist C D + dist D A) / 2 - dist C D) := by
            ring
