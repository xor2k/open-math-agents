import OMAStatements.S_mo_379289
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379289.main := by
  intro G H _ _ _ b a hb ho _
  have key : ∀ n, ∑' g, ‖a n g‖ ^ 2 * ‖b g - b 1‖ ^ 2
      = 2 * ∑' g : {g : G // g ≠ 1}, ‖a n g‖ ^ 2 := by
    intro n
    have h1 : ∑' g : {g : G // g ≠ 1}, ‖a n g‖ ^ 2
        = ∑' g, ({g : G | g ≠ 1}).indicator (fun g => ‖a n g‖ ^ 2) g :=
      tsum_subtype {g : G | g ≠ 1} (fun g => ‖a n g‖ ^ 2)
    rw [h1, ← tsum_mul_left]
    refine tsum_congr fun g => ?_
    by_cases hg : g = 1
    · subst hg
      simp
    · have hm : g ∈ {g : G | g ≠ 1} := hg
      rw [Set.indicator_of_mem hm, norm_sub_sq_real, hb, hb, ho g hg]
      ring
  simp_rw [key]
  constructor
  · intro h
    have h2 := h.const_mul (1 / 2 : ℝ)
    simpa using h2
  · intro h
    have h2 := h.const_mul (2 : ℝ)
    simpa using h2
