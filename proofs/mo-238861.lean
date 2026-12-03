import OMAStatements.S_mo_238861
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_238861.main := by
  intro f g a hf hg
  refine ⟨fun x y => ?_, ?_⟩
  · by_cases h : x = y
    · subst h; simp
    · have h1 : x - y ≠ 0 := sub_ne_zero.mpr h
      have h2 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      field_simp
      ring
  · have h_eq : (fun x => (f x * g a - f a * g x) / (x - a)) =
        (fun x => slope f a x * g a - f a * slope g a x) := by
      ext x
      simp only [slope_def_field]
      ring
    rw [h_eq]
    exact (hf.hasDerivAt.tendsto_slope.mul_const (g a)).sub
      (tendsto_const_nhds.mul hg.hasDerivAt.tendsto_slope)
