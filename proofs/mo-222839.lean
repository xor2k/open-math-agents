import OMAStatements.S_mo_222839
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

theorem OMA.solution : type_of% @OMA.S_mo_222839.main := by
  intro R M _ _ _ _ _ x h
  exact eq_top_iff.mpr (Submodule.le_of_le_smul_of_le_jacobson_bot
    Module.Finite.fg_top (IsLocalRing.maximalIdeal_le_jacobson ⊥) h.ge)
