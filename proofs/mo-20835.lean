import OMAStatements.S_mo_20835
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_20835

lemma rot_zero : rotMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat]

lemma vortex_deriv (p : ℝ × ℝ) (c : ℝ) (q : ℝ × ℝ) (h : q ≠ p) :
    ∃ d : ℝ, HasDerivAt (fun x => (vortexConn p c (x, q.2)).2) d q.1 ∧
      HasDerivAt (fun y => (vortexConn p c (q.1, y)).1) d q.2 := by
  have hne : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 ≠ 0 := by
    intro h0
    apply h
    have h1 : q.1 - p.1 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
    have h2 : q.2 - p.2 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
    exact Prod.ext (by linarith) (by linarith)
  refine ⟨c * ((q.2 - p.2) ^ 2 - (q.1 - p.1) ^ 2) / ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) ^ 2, ?_, ?_⟩
  · have hu := (hasDerivAt_id' q.1).sub_const p.1
    have := (hu.const_mul c).fun_div ((hu.fun_pow 2).add_const ((q.2 - p.2) ^ 2)) hne
    refine this.congr_deriv ?_
    congr 1
    push_cast
    ring
  · have hu := (hasDerivAt_id' q.2).sub_const p.2
    have := (hu.const_mul (-c)).fun_div ((hu.fun_pow 2).const_add ((q.1 - p.1) ^ 2)) hne
    refine this.congr_deriv ?_
    congr 1
    push_cast
    ring

lemma multi_deriv (q : ℝ × ℝ) : ∀ pts : List ((ℝ × ℝ) × ℝ), (∀ pc ∈ pts, q ≠ pc.1) →
    ∃ d : ℝ, HasDerivAt (fun x => (multiVortexConn pts (x, q.2)).2) d q.1 ∧
      HasDerivAt (fun y => (multiVortexConn pts (q.1, y)).1) d q.2
  | [], _ => ⟨0, hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  | (p, c) :: rest, h => by
    obtain ⟨d, h1, h2⟩ := vortex_deriv p c q (h (p, c) (by simp))
    obtain ⟨e, h3, h4⟩ := multi_deriv q rest (fun pc hpc => h pc (by simp [hpc]))
    exact ⟨d + e, h1.add h3, h2.add h4⟩

lemma circle_angle (p : ℝ × ℝ) (c r : ℝ) (hr : 0 < r) :
    holAngle (vortexConn p c) (circleLoop p r) 0 (2 * Real.pi) = 2 * Real.pi * c := by
  have key : ∀ t : ℝ, ((vortexConn p c (circleLoop p r t)).1 *
      deriv (fun s => (circleLoop p r s).1) t + (vortexConn p c (circleLoop p r t)).2 *
      deriv (fun s => (circleLoop p r s).2) t) = c := by
    intro t
    have h1 : deriv (fun s => (circleLoop p r s).1) t = r * -Real.sin t :=
      (((Real.hasDerivAt_cos t).const_mul r).const_add p.1).deriv
    have h2 : deriv (fun s => (circleLoop p r s).2) t = r * Real.cos t :=
      (((Real.hasDerivAt_sin t).const_mul r).const_add p.2).deriv
    rw [h1, h2]
    have h3 : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
    simp only [vortexConn, circleLoop, add_sub_cancel_left, h3]
    field_simp
    linear_combination c * Real.sin_sq_add_cos_sq t
  unfold holAngle
  simp only [key]
  simp

lemma rot_iff (c : ℝ) : rotMat (2 * Real.pi * c) = 1 ↔ ∃ k : ℤ, c = (k : ℝ) := by
  constructor
  · intro h
    have h0 : Real.cos (2 * Real.pi * c) = 1 := by
      simpa [rotMat] using congrFun (congrFun h 0) 0
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h0
    refine ⟨k, ?_⟩
    have : (2 * Real.pi) ≠ 0 := by positivity
    apply mul_left_cancel₀ this
    linarith
  · rintro ⟨k, rfl⟩
    have h0 : Real.cos (2 * Real.pi * k) = 1 := (Real.cos_eq_one_iff _).2 ⟨k, by ring⟩
    have h1 : Real.sin (2 * Real.pi * k) = 0 := by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * k)
      rw [h0] at this
      nlinarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotMat, h0, h1]

end OMA_Helpers

open OMA.S_mo_20835 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_20835.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro A f γ a b hab hd hi
    have h : holAngle A γ a b = 0 := by
      unfold holAngle
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, hab, sub_self]
    exact ⟨h, by rw [holonomy, h, rot_zero]⟩
  · rintro ⟨x, y⟩
    have hD : x ^ 2 + y ^ 2 + 1 ≠ 0 := by positivity
    have hz : 1 - (x ^ 2 + y ^ 2 - 1) / (x ^ 2 + y ^ 2 + 1) = 2 / (x ^ 2 + y ^ 2 + 1) := by
      field_simp
      ring
    refine ⟨?_, ?_, ?_⟩
    · simp only [stereoInv, unitSphere, Set.mem_setOf_eq]
      field_simp
      ring
    · intro h
      have h2 : (x ^ 2 + y ^ 2 - 1) / (x ^ 2 + y ^ 2 + 1) = 1 :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      rw [div_eq_one_iff_eq hD] at h2
      linarith
    · simp only [stereoInv, stereo, hz]
      ext
      · simp only
        field_simp
      · simp only
        field_simp
  · rintro ⟨x, y, z⟩ hp hn
    simp only [unitSphere, Set.mem_setOf_eq] at hp
    have hz : 1 - z ≠ 0 := by
      intro h
      have hz1 : z = 1 := by linarith
      subst hz1
      have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      exact hn (by rw [hx, hy]; rfl)
    have hs : (x / (1 - z)) ^ 2 + (y / (1 - z)) ^ 2 = (1 + z) / (1 - z) := by
      field_simp
      linear_combination hp
    have hs1 : (1 + z) / (1 - z) + 1 = 2 / (1 - z) := by
      field_simp
      ring
    have hs2 : (1 + z) / (1 - z) - 1 = 2 * z / (1 - z) := by
      field_simp
      ring
    simp only [stereoInv, stereo, hs, hs1, hs2]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> field_simp
  · intro γ a b
    have h : holAngle (fun _ => (0, 0)) (stereo ∘ γ) a b = 0 := by simp [holAngle]
    exact ⟨h, by rw [holonomy, h, rot_zero]⟩
  · intro pts q h
    obtain ⟨d, h1, h2⟩ := multi_deriv q pts h
    rw [curvature, h1.deriv, h2.deriv, sub_self]
  · intro p c r hr
    refine ⟨circle_angle p c r hr, ?_⟩
    rw [holonomy, circle_angle p c r hr]
    exact rot_iff c
  · intro G _ r
    refine ⟨(FreeGroup.lift (α := Fin r) (β := G)).symm.bijective, fun ρ => ⟨fun h i => h _, fun h w => ?_⟩⟩
    have : ρ = 1 := FreeGroup.ext_hom _ _ (fun i => by simpa using h i)
    rw [this]
    rfl
