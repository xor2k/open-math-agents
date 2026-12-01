import OMAReductions.R_Erdos389_erdos_389_R1_H1_R1
import Mathlib

/-! For `n = 2` and `k = 3`, the smooth block is the singleton `{4}`,
while the two products have 2-adic valuations 3 and 1. -/

theorem OMA.disproof : ¬ (OMA.R_Erdos389_erdos_389_R1_H1_R1.H2) := by
  intro h
  have hsqrt : Nat.sqrt 7 = 2 := ((Nat.eq_sqrt').mpr (by decide)).symm
  have hbound : max (2 - 1) (Nat.sqrt (2 + 2 * 3 - 1)) = 2 := by
    change max 1 (Nat.sqrt 7) = 2
    rw [hsqrt]
    decide
  have hsmooth : ∀ s : ℕ, 2 - 1 < 2 * s → s ≤ 2 - 1 →
      ∀ p : ℕ, p.Prime → p ∣ 3 + s →
        p ≤ max (2 - 1) (Nat.sqrt (2 + 2 * 3 - 1)) := by
    intro s hlo hhi p hp hd
    have hs : s = 1 := by omega
    subst s
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (n := 2) hd
    rw [hbound, (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2]
  have hval := h 2 3 (by decide) (by decide) hsmooth 2 Nat.prime_two hbound.ge
  have hleft : (∏ i ∈ Finset.range 3, (2 + i)) = 24 := by
    norm_num [Finset.prod_range_succ]
  have hright : (∏ i ∈ Finset.range 3, (2 + 3 + i)) = 210 := by
    norm_num [Finset.prod_range_succ]
  rw [hleft, hright] at hval
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h24 : ∀ a : ℕ, 2 ^ a ∣ (24 : ℕ) ↔ a ≤ padicValNat 2 24 :=
    fun _ => padicValNat_dvd_iff_le (by decide)
  have h210 : ∀ a : ℕ, 2 ^ a ∣ (210 : ℕ) ↔ a ≤ padicValNat 2 210 :=
    fun _ => padicValNat_dvd_iff_le (by decide)
  have hleftVal : padicValNat 2 24 = 3 := by
    have hlower := (h24 3).mp (by decide)
    have hupper : ¬ 4 ≤ padicValNat 2 24 := mt (h24 4).mpr (by decide)
    omega
  have hrightVal : padicValNat 2 210 = 1 := by
    have hlower := (h210 1).mp (by decide)
    have hupper : ¬ 2 ≤ padicValNat 2 210 := mt (h210 2).mpr (by decide)
    omega
  rw [hleftVal, hrightVal] at hval
  omega
