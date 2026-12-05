import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H2_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H2_R1.H3 := by
  intro k n hn hd
  obtain ⟨t, hnt⟩ := hd
  have ht : t ≠ 0 := by
    intro ht0
    exact (ne_of_gt hn) (by simpa only [ht0, mul_zero] using hnt)
  obtain ⟨a, s, h2s, hts⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd ht 2 (by decide)
  have hs : s ≠ 0 := by
    intro hs0
    exact ht (by simpa only [hs0, mul_zero] using hts)
  obtain ⟨b, m, h3m, hsm⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hs 3 (by decide)
  have hm : m ≠ 0 := by
    intro hm0
    exact hs (by simpa only [hm0, mul_zero] using hsm)
  have hms : m ∣ s := ⟨3 ^ b, hsm.trans (Nat.mul_comm _ _)⟩
  have h2m : ¬ 2 ∣ m := fun h => h2s (dvd_trans h hms)
  have hc : Nat.Coprime m 6 := by
    change Nat.Coprime m (2 * 3)
    exact Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h2m).symm,
       (Nat.prime_three.coprime_iff_not_dvd.mpr h3m).symm⟩
  refine ⟨k + a, k + b, m, by omega, by omega, Nat.pos_of_ne_zero hm, hc, ?_⟩
  have h6 : (6 : ℕ) ^ k = 2 ^ k * 3 ^ k := mul_pow (2 : ℕ) 3 k
  rw [hnt, h6, hts, hsm]
  simp only [pow_add]
  ac_rfl
