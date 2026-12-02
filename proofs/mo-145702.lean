import OMAStatements.S_mo_145702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145702.main := by
  intro α β w y z x hy hz hx t
  have h : ∀ s, HasDerivAt (fun s => y s + z s + x s) 0 s := by
    intro s
    have := ((hy s).add (hz s)).add (hx s)
    refine this.congr_deriv ?_
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  exact hc
