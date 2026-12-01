import OMAStatements.S_mo_448993

open OMA.S_mo_448993 MulOpposite
open scoped Matrix

private def upper : Aᵐᵒᵖ := op !![0, 1; 0, 0]
private def lower : Aᵐᵒᵖ := op !![0, 0; 1, 0]

theorem OMA.solution : type_of% @OMA.S_mo_448993.main := by
  refine ⟨0, by simp, ⟨fun action => ?_⟩⟩
  let : Module Aᵐᵒᵖ K := action
  -- A square-zero scalar must send 1 to 0 in a two-element module.
  have killsOne (a : Aᵐᵒᵖ) (ha : a * a = 0) : a • (1 : K) = 0 := by
    have cases : ∀ x : K, x = 0 ∨ x = 1 := by decide
    rcases cases (a • (1 : K)) with h | h
    · exact h
    · calc
        a • (1 : K) = a • (a • (1 : K)) := congrArg (a • ·) h.symm
        _ = 0 := by rw [← mul_smul, ha, zero_smul]
  -- The sum of the two off-diagonal matrix units squares to the identity.
  have hsum : (upper + lower) • (1 : K) = 0 := by
    rw [add_smul, killsOne upper (by decide), killsOne lower (by decide), add_zero]
  have hsq : (upper + lower) * (upper + lower) = 1 := by decide
  have hne : (1 : K) ≠ 0 := by decide
  apply hne
  calc
    (1 : K) = ((upper + lower) * (upper + lower)) • (1 : K) := by rw [hsq, one_smul]
    _ = 0 := by rw [mul_smul, hsum, smul_zero]
