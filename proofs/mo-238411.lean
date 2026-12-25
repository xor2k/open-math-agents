import OMAStatements.S_mo_238411
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_238411.main := by
  intro p hp hp5
  dsimp only
  have hmod2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have h0 : p % 3 ≠ 0 := fun h ↦ by
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
      omega
    omega
  have hmod12 : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases hmod12 with h | h | h | h
  · have h3 : p % 3 = 1 := by omega
    have h4 : p % 4 = 1 := by omega
    simp only [h, h3, h4, show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide,
      show (1 : ℕ) ≠ 11 by decide, ↓reduceIte, mul_zero, add_zero, tsub_zero]
    refine ⟨by omega, by omega, by omega, ?_⟩
    have : ((p - 1 : ℕ) : ℚ) = 12 * ((p / 12 : ℕ) : ℚ) := by exact_mod_cast (show p - 1 = 12 * (p / 12) by omega)
    rw [this]; push_cast; ring
  · have h3 : p % 3 = 2 := by omega
    have h4 : p % 4 = 1 := by omega
    simp only [h, h3, h4, show (1 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 1 by decide,
      show (5 : ℕ) ≠ 11 by decide, ↓reduceIte, mul_one, mul_zero, add_zero]
    refine ⟨by omega, by omega, by omega, ?_⟩
    have hng : p / 12 + 1 - 1 - 0 = p / 12 := by omega
    have hp_eq : ((p - 1 : ℕ) : ℚ) = 12 * ((p / 12 : ℕ) : ℚ) + 4 := by
      exact_mod_cast (show p - 1 = 12 * (p / 12) + 4 by omega)
    rw [hng, hp_eq]; push_cast; ring
  · have h3 : p % 3 = 1 := by omega
    have h4 : p % 4 = 3 := by omega
    simp only [h, h3, h4, show (1 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 1 by decide,
      show (7 : ℕ) ≠ 11 by decide, ↓reduceIte, mul_one, mul_zero, zero_add]
    refine ⟨by omega, by omega, by omega, ?_⟩
    have hng : p / 12 + 1 - 0 - 1 = p / 12 := by omega
    have hp_eq : ((p - 1 : ℕ) : ℚ) = 12 * ((p / 12 : ℕ) : ℚ) + 6 := by
      exact_mod_cast (show p - 1 = 12 * (p / 12) + 6 by omega)
    rw [hng, hp_eq]; push_cast; ring
  · have h3 : p % 3 = 2 := by omega
    have h4 : p % 4 = 3 := by omega
    simp only [h, h3, h4, show (11 : ℕ) ≠ 1 by decide, ↓reduceIte, mul_one]
    refine ⟨by omega, by omega, by omega, ?_⟩
    have hng : p / 12 + 2 - 1 - 1 = p / 12 := by omega
    have hp_eq : ((p - 1 : ℕ) : ℚ) = 12 * ((p / 12 : ℕ) : ℚ) + 10 := by
      exact_mod_cast (show p - 1 = 12 * (p / 12) + 10 by omega)
    rw [hng, hp_eq]; push_cast; ring
