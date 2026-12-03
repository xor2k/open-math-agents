import OMAStatements.S_mo_396056
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_396056.main := by
  intro ε hε
  refine ⟨ε / 2, half_pos hε, half_lt_self hε, ?_⟩
  intro x hx₁ _
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, abs_zero] at hx₁
    linarith
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · have h_ev : (fun y : ℝ => |y|) =ᶠ[nhds x] (fun y : ℝ => -y) := by
      filter_upwards [Iio_mem_nhds hx_neg] with y hy
      exact abs_of_neg hy
    rw [h_ev.deriv_eq]
    have hd : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    rw [hd.deriv]
    norm_num
  · have h_ev : (fun y : ℝ => |y|) =ᶠ[nhds x] id := by
      filter_upwards [Ioi_mem_nhds hx_pos] with y hy
      exact abs_of_pos hy
    rw [h_ev.deriv_eq, (hasDerivAt_id x).deriv]
    norm_num
