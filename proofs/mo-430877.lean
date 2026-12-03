import OMAStatements.S_mo_430877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_430877.main := by
  refine ⟨fun t => ⟨Real.cos_sq_add_sin_sq t, Real.hasDerivAt_cos t, Real.hasDerivAt_sin t⟩, ?_⟩
  have h : (fun t : ℝ => Real.sqrt ((-Real.sin t) ^ 2 + (Real.cos t) ^ 2)) = fun _ => 1 := by
    ext t
    rw [neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]
  rw [h]
  simp
