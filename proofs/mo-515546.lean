import OMAStatements.S_mo_515546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_515546.main := by
  intro n k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨hk2, hkn⟩ := hk
  constructor
  · intro hp
    have hd : k ∣ Nat.factorial n + k := (Nat.dvd_add_right (Nat.dvd_factorial (by omega) hkn)).2 dvd_rfl
    have := (Nat.dvd_prime hp).1 hd
    have hf : 0 < Nat.factorial n := Nat.factorial_pos n
    have hkf : k ≤ Nat.factorial n := Nat.le_of_dvd hf (Nat.dvd_factorial (by omega) hkn)
    omega
  · intro hp
    obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    have hqn : q ≤ n := le_trans (Nat.le_of_dvd (by omega) hqk) hkn
    have h1 : q ∣ primorial n := Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hq⟩)
    have hd : q ∣ primorial n + k := dvd_add h1 hqk
    have := (Nat.dvd_prime hp).1 hd
    have hpos : 0 < primorial n := primorial_pos n
    have : primorial n + k ≥ 2 * q := by
      have := Nat.le_of_dvd hpos h1
      have := Nat.le_of_dvd (by omega) hqk
      have := hq.two_le
      omega
    rcases (Nat.dvd_prime hp).1 hd with h | h
    · exact hq.one_lt.ne' h
    · have := Nat.le_of_dvd hpos h1
      have := Nat.le_of_dvd (by omega) hqk
      omega
