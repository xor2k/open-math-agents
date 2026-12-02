import OMAStatements.S_mse_4157573
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4157573.main := by
  intro m p k hm hp
  have h1 : p ^ k % 4 = 1 := by
    have : p ≡ 1 [ZMOD 4] := hp
    have := this.pow k
    simpa [Int.ModEq] using this
  have h2 : m ^ 2 % 4 = 1 := by
    have : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rcases this with h | h <;> simp [pow_two, Int.mul_emod, h]
  omega
