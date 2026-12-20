import OMAStatements.S_mo_362117
import Mathlib

open Polynomial OMA.S_mo_362117

namespace OMA_Helpers

theorem dcov (w : ℂ) : deriv cover w = 2 * w := by
  have : cover = fun w : ℂ => w ^ 2 := rfl
  rw [this]; simp

theorem br (z : ℂ) : branch z ↔ z = 0 := by
  unfold branch
  constructor
  · rintro ⟨w, h1, h2⟩
    rw [dcov] at h2
    have : w = 0 := by simpa using h2
    subst this; rw [← h1]; simp [cover]
  · rintro rfl; exact ⟨0, by simp [cover], by simp [dcov]⟩

theorem sq_ex (z : ℂ) : ∃ w, cover w = z := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
  exact ⟨w, hw⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_362117.main := by
  refine ⟨?_, br, ?_, ?_⟩
  · intro w t
    simp only [cover]
    constructor
    · intro h
      have : (t - w) * (t + w) = 0 := by ring_nf; rw [h]; ring
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    · rintro (rfl | rfl) <;> ring
  · intro r hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw; unfold gen; field_simp
    · intro w; simp only [gen, constantTerm, cover]; ring
    · intro A B h
      have hB : B = 0 := by
        apply Polynomial.funext
        intro z
        obtain ⟨w, rfl⟩ := sq_ex z
        have h1 := h w
        have h2 := h (-w)
        have hc : cover (-w) = cover w := by simp [cover]
        simp only [gen, hc] at h1 h2
        simp
        linear_combination (h1 + h2) / 2
      subst hB
      refine ⟨?_, rfl⟩
      have : A * r * X = 0 := by
        apply Polynomial.funext
        intro z
        obtain ⟨w, rfl⟩ := sq_ex z
        have h1 := h w
        simp only [gen, eval_zero, add_zero] at h1
        simp only [eval_mul, eval_X, eval_zero]
        have hc : cover w = w ^ 2 := rfl
        rw [hc] at h1 ⊢
        linear_combination w * h1
      have hX : (X : ℂ[X]) ≠ 0 := X_ne_zero
      simpa [hr, hX] using this
    · intro z
      rw [br]
      simp only [disc, constantTerm]
      constructor
      · intro h
        have : z * r.eval z ^ 2 = 0 := by linear_combination h / 4
        rcases mul_eq_zero.mp this with h | h
        · left; exact h
        · right; exact pow_eq_zero_iff (by norm_num) |>.mp h
      · rintro (rfl | h) <;> simp [*]
  · refine ⟨X_sub_C_ne_zero 1, ?_, ?_⟩
    · simp [disc, constantTerm]
    · rw [br]; norm_num
