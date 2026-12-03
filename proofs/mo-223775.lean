import OMAStatements.S_mo_223775
import Mathlib

namespace OMA.P223775

open OMA.S_mo_223775

lemma det3 (u v w : Fin 3 → ℝ) : Matrix.det (Matrix.of ![u, v, w]) =
    u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0)
      + u 2 * (v 0 * w 1 - v 1 * w 0) := by
  rw [Matrix.det_fin_three]
  simp
  ring

lemma had (u v w : Fin 3 → ℝ) : |Matrix.det (Matrix.of ![u, v, w])| ≤ len u * len v * len w := by
  have hN : ∀ x : Fin 3 → ℝ, 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := fun x => by positivity
  rw [len, len, len, ← Real.sqrt_mul (hN u), ← Real.sqrt_mul (by have := hN u; have := hN v; positivity)]
  apply Real.abs_le_sqrt
  rw [det3]
  set c0 := v 1 * w 2 - v 2 * w 1 with hc0
  set c1 := v 2 * w 0 - v 0 * w 2 with hc1
  set c2 := v 0 * w 1 - v 1 * w 0 with hc2
  have h1 : (u 0 * c0 + u 1 * c1 + u 2 * c2) ^ 2 ≤
      (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) := by
    nlinarith [sq_nonneg (u 1 * c2 - u 2 * c1), sq_nonneg (u 2 * c0 - u 0 * c2),
      sq_nonneg (u 0 * c1 - u 1 * c0)]
  have h2 : c0 ^ 2 + c1 ^ 2 + c2 ^ 2 ≤
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
    nlinarith [sq_nonneg (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)]
  have e : u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0)
      + u 2 * (v 0 * w 1 - v 1 * w 0) = u 0 * c0 + u 1 * c1 + u 2 * c2 := by
    rw [hc0, hc1, hc2]; ring
  rw [e]
  calc _ ≤ _ := h1
    _ ≤ (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (hN u)
    _ = _ := by ring

lemma amgm (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    a * b * c ≤ 1 / 27 := by
  have hc' : c = 1 - a - b := by linarith
  subst hc'
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc, sq_nonneg (a - b),
    sq_nonneg (a + b - 2 / 3), sq_nonneg (a - 1 / 3), sq_nonneg (b - 1 / 3),
    mul_nonneg ha (sq_nonneg (b - (1 - a - b))), mul_nonneg hb (sq_nonneg (a - (1 - a - b))),
    mul_nonneg hc (sq_nonneg (a - b))]

lemma bound (u v w : Fin 3 → ℝ) (h : len u + len v + len w = 1) :
    |Matrix.det (Matrix.of ![u, v, w])| / 6 ≤ 1 / 162 := by
  have h0 : ∀ x, 0 ≤ len x := fun x => Real.sqrt_nonneg _
  have := amgm _ _ _ (h0 u) (h0 v) (h0 w) h
  have := had u v w
  linarith

lemma len_x (t : ℝ) (ht : 0 ≤ t) (x : Fin 3 → ℝ) (h0 : x 0 = t) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    len x = t := by
  rw [len, h0, h1, h2]; simp [Real.sqrt_sq ht]

lemma len_y (t : ℝ) (ht : 0 ≤ t) (x : Fin 3 → ℝ) (h0 : x 0 = 0) (h1 : x 1 = t) (h2 : x 2 = 0) :
    len x = t := by
  rw [len, h0, h1, h2]; simp [Real.sqrt_sq ht]

lemma len_z (t : ℝ) (ht : 0 ≤ t) (x : Fin 3 → ℝ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = t) :
    len x = t := by
  rw [len, h0, h1, h2]; simp [Real.sqrt_sq ht]

end OMA.P223775

open OMA.S_mo_223775 OMA.P223775 in
theorem OMA.solution : type_of% @OMA.S_mo_223775.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B C D h
    have e : Matrix.det (Matrix.of ![B - A, C - A, D - A])
        = Matrix.det (Matrix.of ![B - A, C - B, D - C]) := by
      rw [det3, det3]; simp; ring
    rw [e]
    exact bound _ _ _ h
  · refine ⟨0, ![1/3, 0, 0], ![1/3, 1/3, 0], ![1/3, 1/3, 1/3], ?_, ?_⟩
    · rw [len_x (1/3) (by norm_num) _ (by simp) (by simp) (by simp),
        len_y (1/3) (by norm_num) _ (by simp) (by simp) (by simp),
        len_z (1/3) (by norm_num) _ (by simp) (by simp) (by simp)]
      norm_num
    · rw [det3]
      simp
      norm_num [abs_of_pos]
  · intro O A B C h
    exact bound _ _ _ h
  · refine ⟨0, ![1/3, 0, 0], ![0, 1/3, 0], ![0, 0, 1/3], ?_, ?_⟩
    · rw [len_x (1/3) (by norm_num) _ (by simp) (by simp) (by simp),
        len_y (1/3) (by norm_num) _ (by simp) (by simp) (by simp),
        len_z (1/3) (by norm_num) _ (by simp) (by simp) (by simp)]
      norm_num
    · rw [det3]
      simp
      norm_num [abs_of_pos]
