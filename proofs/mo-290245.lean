import OMAStatements.S_mo_290245
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290245.main) := by
  intro h
  have := h 1 1 0 0 0 0 1 0 (by norm_num) (by norm_num) 0 (by simp [OMA.S_mo_290245.line])
  have hd : deriv (OMA.S_mo_290245.line 1 1 0 0) 0 = -1 := by
    have : OMA.S_mo_290245.line 1 1 0 0 = fun x => -x := by
      funext x; simp [OMA.S_mo_290245.line]
    rw [this]; simp
  rw [hd] at this
  simp [OMA.S_mo_290245.line] at this
