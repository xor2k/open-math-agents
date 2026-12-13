import OMAStatements.S_mo_339573
import Mathlib.Analysis.Complex.Basic

open scoped ComplexOrder

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339573.main) := by
  intro h
  have he := h 1 le_rfl (-1) 1 Matrix.isHermitian_one.neg Matrix.PosDef.one (by simp)
  have he₀ := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℂ => A 0 0) he
  simp [Matrix.inv_subsingleton, Ring.inverse_eq_inv] at he₀
  norm_num at he₀
