import OMAStatements.S_mo_63949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_63949.main := by
  intro p x hpx
  have h_eq : (fun z : ℝ => |z - p|) =ᶠ[nhds x] (fun z : ℝ => z - p) := by
    filter_upwards [Ioi_mem_nhds hpx] with z hz
    exact abs_of_pos (sub_pos.mpr hz)
  have h_deriv_eq : deriv (fun z : ℝ => |z - p|) =ᶠ[nhds x] fun _ : ℝ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hpx] with y hy
    have h_eq_y : (fun z : ℝ => |z - p|) =ᶠ[nhds y] (fun z : ℝ => z - p) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact abs_of_pos (sub_pos.mpr hz)
    rw [h_eq_y.deriv_eq]
    exact ((hasDerivAt_id y).sub_const p).deriv
  refine ⟨?_, ?_⟩
  · rw [h_eq.deriv_eq]
    exact ((hasDerivAt_id x).sub_const p).deriv
  · rw [h_deriv_eq.deriv_eq, deriv_const]
