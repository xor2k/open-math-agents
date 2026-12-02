import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H2 := by
  intro p c r hp h
  -- c % p^(r+1) = p^r * ((c / p^r) % p) + c % p^r
  have h1 := Nat.mod_pow_succ (b := p) (k := r) (x := c)
  rw [h1, pow_succ]
  have : p ^ r * p ≤ p ^ r * (2 * ((c / p ^ r) % p)) := Nat.mul_le_mul_left _ h
  have e : p ^ r * (2 * (c / p ^ r % p)) = 2 * (p ^ r * (c / p ^ r % p)) := by ring
  generalize c % p ^ r = u
  generalize p ^ r * (c / p ^ r % p) = a at *
  generalize p ^ r * p = g at *
  omega
