import OMAStatements.S_mo_347131
import Mathlib.Analysis.Calculus.FDeriv.Const

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347131.main) := by
  intro h
  obtain ⟨C, _, hC⟩ := h 1 one_ne_zero ENNReal.one_ne_top
  have he := hC (fun _ => 1) (by intros; simp [fderiv_const_apply])
  simp [fderiv_const_apply, eLpNorm_const' _ one_ne_zero ENNReal.one_ne_top,
    Measure.restrict_apply, volume_pi_pi, Real.volume_Ioo] at he
