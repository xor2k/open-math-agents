import OMAStatements.S_mo_108903
import Mathlib.Data.Rat.Cast.Order

theorem OMA.solution : type_of% @OMA.S_mo_108903.main := by
  rintro L _ ⟨φ⟩ d hd ⟨α, hα⟩
  have h := congrArg φ hα
  rw [map_pow, map_neg, map_ratCast] at h
  exact (not_lt_of_ge (sq_nonneg (φ α))) (h.symm ▸ neg_lt_zero.mpr (Rat.cast_pos.mpr hd))
