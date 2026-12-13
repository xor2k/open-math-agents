import OMAStatements.S_mo_252945
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_252945.main := by
  intro H _ _ _ _ P _ h
  let μ : H := ∫ x, x ∂P
  let f : H → H := fun x => x - μ
  have hf : MemLp f 2 P := h.sub (memLp_const μ)
  have hi : Integrable f P := hf.integrable (by simp)
  have hs := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hz : (∫ x, f x ∂P) = 0 := by
    have hx : Integrable (fun x : H => x) P := h.integrable (by simp)
    dsimp [f]
    rw [integral_sub hx (integrable_const μ)]
    simp [μ]
  have key (p : H) :
      (∫ x, ‖p - x‖ ^ 2 ∂P) = (∫ x, ‖f x‖ ^ 2 ∂P) + ‖p - μ‖ ^ 2 := by
    have he (x : H) : ‖p - x‖ ^ 2 =
        ‖p - μ‖ ^ 2 - 2 * ⟪p - μ, f x⟫ + ‖f x‖ ^ 2 := by
      rw [← norm_sub_sq_real, show p - μ - f x = p - x by simp [f]]
    have hc : Integrable (fun x => 2 * ⟪p - μ, f x⟫) P :=
      (hi.const_inner (𝕜 := ℝ) (p - μ)).const_mul 2
    rw [funext he]
    have hd : Integrable (fun x => ‖p - μ‖ ^ 2 - 2 * ⟪p - μ, f x⟫) P :=
      (integrable_const (‖p - μ‖ ^ 2)).sub hc
    rw [integral_add hd hs,
      integral_sub (integrable_const _) hc, integral_const_mul, integral_inner hi, hz]
    simp [add_comm]
  refine ⟨key, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · have hm := hp μ
    rw [key p, key μ, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
      add_le_iff_nonpos_right] at hm
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hm (sq_nonneg _))))
  · intro heq q
    rw [heq]
    rw [key, key, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
