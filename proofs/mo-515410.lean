import OMAStatements.S_mo_515410
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_515410.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp v h0 hrec m
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    induction m with
    | zero => simpa using h0
    | succ k ih =>
      have hk := hrec k
      rw [ih] at hk
      rw [pow_succ]
      field_simp [hp0] at hk ⊢
      linarith
  · intro M _ p π x h0 hrec m
    induction m with
    | zero => simpa using h0
    | succ k ih =>
      rw [pow_succ', pow_mul, hrec k, ih]
  · intro p _ R _ _ a b m
    exact add_pow_char_pow a b p m
  · intro p hp a b
    have : Fact (Nat.Prime p) := ⟨hp⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [add_pow_char (a : ZMod p) (b : ZMod p) p]
    ring
