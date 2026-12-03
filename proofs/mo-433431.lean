import OMAStatements.S_mo_433431
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    dsimp only at h
    omega
  · intro x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rfl
  · intro h
    have h01 : (0 : ZMod 2) = 1 := h (by decide)
    exact absurd h01 (by decide)
