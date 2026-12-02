import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3
import Mathlib

/-! If `n % p = i`, then `n = p * (n / p) + i`, so `p ∣ n - i`. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H3 := by
  intro n p i _ hin hmod
  have h := Nat.div_add_mod n p
  rw [hmod] at h
  exact ⟨n / p, by generalize p * (n / p) = a at h ⊢; omega⟩
