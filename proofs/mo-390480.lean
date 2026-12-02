import OMAStatements.S_mo_390480
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_390480.main := by
  intro p g hp hg n
  have hco : Nat.Coprime g p := (Nat.Prime.coprime_iff_not_dvd hp).2 hg |>.symm
  have hf : g ^ (p - 1) ≡ 1 [MOD p] := by
    have := Nat.ModEq.pow_totient hco
    rwa [Nat.totient_prime hp] at this
  have h : g ^ (n + (p - 1)) % p = g ^ n % p := by
    have : g ^ n * g ^ (p - 1) ≡ g ^ n * 1 [MOD p] := hf.mul_left _
    rw [pow_add]; rw [mul_one] at this; exact this
  unfold OMA.S_mo_390480.a
  rw [h]
