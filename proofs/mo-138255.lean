import OMAStatements.S_mo_138255
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_138255

lemma dpow (k t : ℝ) (n : ℕ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => k / s ^ (n + 1)) (-((n + 1) * k) / t ^ (n + 2)) t := by
  have h := (hasDerivAt_const t k).div (hasDerivAt_pow (n + 1) t) (by positivity)
  refine h.congr_deriv ?_
  rw [show n + 1 - 1 = n from rfl]
  push_cast
  field_simp
  ring

lemma dpoly (A B C D v x : ℝ) :
    HasDerivAt (fun y : ℝ => A * (y + v) ^ 3 + B * (y + v) ^ 2 + C * (y + v) + D)
      (3 * A * (x + v) ^ 2 + 2 * B * (x + v) + C) x := by
  have h := (hasDerivAt_id' x).add_const v
  have h' := ((((h.pow 3).const_mul A).add ((h.pow 2).const_mul B)).add
    (h.const_mul C)).add_const D
  refine h'.congr_deriv ?_
  norm_num
  ring

lemma cons (q f : ℝ → ℝ → ℝ) (x t k A B C D v : ℝ) (n : ℕ) (ht : 0 < t)
    (hq : ∀ s, q x s = k / s ^ (n + 1))
    (hf : ∀ y, f y t = A * (y + v) ^ 3 + B * (y + v) ^ 2 + C * (y + v) + D)
    (h : -((n + 1) * k) / t ^ (n + 2) + (3 * A * (x + v) ^ 2 + 2 * B * (x + v) + C) = 0) :
    ConservedAt q f x t := by
  refine ⟨_, _, ?_, ?_, h⟩
  · rw [show (fun s => q x s) = _ from funext hq]
    exact dpow k t n ht
  · rw [show (fun y => f y t) = _ from funext hf]
    exact dpoly A B C D v x

lemma euler (r v P x t : ℝ) (ht : 0 < t) : (expanding r v P).EulerAt x t := by
  refine ⟨cons _ _ x t r 0 0 (r / t ^ 2) 0 v 0 ht ?_ ?_ ?_,
    cons _ _ x t (r * (x + v)) 0 (r / t ^ 3) 0 (P / t ^ 3) v 1 ht ?_ ?_ ?_,
    cons _ _ x t (P / 2 + r * (x + v) ^ 2 / 2) (r / (2 * t ^ 4)) 0 (3 * P / (2 * t ^ 4)) 0 v 2 ht
      ?_ ?_ ?_⟩
  all_goals first
    | (intro s
       simp only [Flow.mom, Flow.momFlux, Flow.energy, Flow.energyFlux, expanding]
       ring)
    | (push_cast
       field_simp
       ring)

lemma sound_eq (r v P x t : ℝ) (ht : 0 < t) :
    (expanding r v P).sound x t = Real.sqrt (3 * P / r) / t := by
  have h : 3 * (P / t ^ 3) / (r / t) = (3 * P / r) / t ^ 2 := by
    field_simp
  simp only [Flow.sound, expanding]
  rw [h, Real.sqrt_div' _ (by positivity), Real.sqrt_sq ht.le]

end OMA_Helpers

open OMA.S_mo_138255 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_138255.main := by
  intro r₀ v₀ P₀ c σ hr hP hσ
  obtain ⟨M, hM, hPM⟩ : ∃ M : ℝ, 0 < M ∧ P₀ = M ^ 2 * r₀ / (2 * σ + 1) := by
    refine ⟨Real.sqrt (P₀ * (2 * σ + 1) / r₀), Real.sqrt_pos.mpr (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have h1 : (0 : ℝ) < 2 * σ + 1 := by linarith
  have h2 : (0 : ℝ) < σ + 2 := by linarith
  have hA : 0 < Real.sqrt (3 * P₀ / r₀) := Real.sqrt_pos.mpr (by positivity)
  have hAM : Real.sqrt (3 * P₀ / r₀) < M := by
    rw [Real.sqrt_lt' hM, hPM]
    have : 3 * (M ^ 2 * r₀ / (2 * σ + 1)) / r₀ = M ^ 2 * (3 / (2 * σ + 1)) := by field_simp
    rw [this]
    have h3 : 3 / (2 * σ + 1) < 1 := by rw [div_lt_one h1]; linarith
    nlinarith [pow_pos hM 2]
  have hB : M * (σ + 2) / (2 * σ + 1) <
      Real.sqrt (3 * (σ * P₀) / (r₀ * (2 * σ + 1) / (σ + 2))) := by
    rw [Real.lt_sqrt (by positivity), hPM]
    have e : 3 * (σ * (M ^ 2 * r₀ / (2 * σ + 1))) / (r₀ * (2 * σ + 1) / (σ + 2))
        - (M * (σ + 2) / (2 * σ + 1)) ^ 2
        = M ^ 2 * (σ + 2) * (2 * (σ - 1)) / (2 * σ + 1) ^ 2 := by
      field_simp
      ring
    have : 0 < M ^ 2 * (σ + 2) * (2 * (σ - 1)) / (2 * σ + 1) ^ 2 := by
      have : 0 < σ - 1 := by linarith
      positivity
    linarith
  refine ⟨r₀ * (2 * σ + 1) / (σ + 2), v₀ + M - M * (σ + 2) / (2 * σ + 1), v₀ + M,
    -v₀ - Real.sqrt (3 * P₀ / r₀), -v₀ + Real.sqrt (3 * P₀ / r₀), by linarith, ?_, ?_⟩
  · intro x t ht
    refine ⟨?_, ?_, euler _ _ _ _ _ ht, euler _ _ _ _ _ ht, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sound_eq _ _ _ _ _ ht]
      simp only [expanding]
      ring
    · rw [sound_eq _ _ _ _ _ ht]
      simp only [expanding]
      ring
    · simp only [expanding]; positivity
    · simp only [expanding]; positivity
    · simp only [expanding]; positivity
    · simp only [expanding]; ring
    · simp only [expanding]
      rw [← sub_pos]
      have e : σ * P₀ / t ^ 3 / (r₀ * (2 * σ + 1) / (σ + 2) / t) ^ 3 - P₀ / t ^ 3 / (r₀ / t) ^ 3
          = P₀ * ((σ - 1) ^ 3 * (σ + 1)) / (r₀ ^ 3 * (2 * σ + 1) ^ 3) := by
        field_simp
        ring
      rw [e]
      have : 0 < σ - 1 := by linarith
      positivity
  · intro t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · subst hPM
      simp only [RankineHugoniot, Flow.mom, Flow.momFlux, Flow.energy, Flow.energyFlux, expanding]
      refine ⟨?_, ?_, ?_⟩
      · field_simp
        ring
      · field_simp
        ring
      · field_simp
        ring
    · rw [sound_eq _ _ _ _ _ ht]
      simp only [expanding]
      rw [← add_div, div_lt_iff₀ ht]
      linarith
    · simp only [expanding]
      rw [div_lt_iff₀ ht]
      have : 0 < M * (σ + 2) / (2 * σ + 1) := by positivity
      linarith
    · rw [sound_eq _ _ _ _ _ ht]
      simp only [expanding]
      rw [← add_div, lt_div_iff₀ ht]
      linarith
