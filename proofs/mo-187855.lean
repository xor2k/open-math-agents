import OMAStatements.S_mo_187855
import Mathlib.Analysis.Calculus.Deriv.Add

open OMA.S_mo_187855

theorem OMA.solution : type_of% @OMA.S_mo_187855.main := by
  intro f g x hf hg hdf hdg
  have hderiv : deriv (wronskian f g) x =
      f x * deriv (deriv g) x - deriv (deriv f) x * g x := by
    exact ((hf.hasDerivAt.mul hdg.hasDerivAt).sub
      (hdf.hasDerivAt.mul hg.hasDerivAt)).deriv.trans (by ring)
  refine ⟨?_, ?_, hderiv, ?_⟩
  · unfold wronskian
    ring
  · unfold wronskian
    ring
  · intro p q hfp hgp
    rw [hderiv]
    unfold wronskian
    linear_combination f x * hgp - g x * hfp
