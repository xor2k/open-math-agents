import OMAStatements.S_mo_479065
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479065.main := by
  intro p n hp hpn
  constructor
  · rintro ⟨j, hj, h, -⟩
    omega
  · intro h
    refine ⟨n / 2, by omega, by omega, ?_⟩
    intro hd
    have h1 : p ∣ n.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial (show n / 2 ≤ n by omega)]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
    have h2 := (Nat.Prime.dvd_factorial hp).1 h1
    omega
