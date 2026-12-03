import OMAStatements.S_mo_234651
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234651.main := by
  intro a b c d e p q r s x y k hk hdet
  unfold OMA.S_mo_234651.quartic
  have hdetk : (k * p) * (k * s) - (k * q) * (k * r) ≠ 0 := by
    have h1 : (k * p) * (k * s) - (k * q) * (k * r) = k ^ 2 * (p * s - q * r) := by ring
    rw [h1]
    exact mul_ne_zero (pow_ne_zero 2 hk) hdet
  field_simp [hk, hdet, hdetk]
