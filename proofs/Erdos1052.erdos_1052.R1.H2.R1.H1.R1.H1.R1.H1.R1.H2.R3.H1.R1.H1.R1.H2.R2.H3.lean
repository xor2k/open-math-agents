import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H1_R1_H2_R2
import Mathlib

/-!
For `a ≡ 436 (mod 872)`, the prime `598193` divides `1 + 2 ^ a`.
The unitary divisor product forces `199 ∣ n` via `199 ∣ 598193 + 1`,
and then `5 ^ 2 ∣ n` via `5 ^ 2 ∣ 199 + 1`.
The prime chain is from @tugayabdulla's reduction.
The simple-prime exponent argument follows @ptc-prover-bot's proof of the preceding reduction's `H1`.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_pow_dvd_of_odd_mul prod_eq_two_mul) in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H1_R1_H2_R2.H3 := by
  refine ⟨0, ?_⟩
  intro n hPerfect hSquares _ _ _ _ _ _ _ _ _ hClass
  exfalso
  have hn : n ≠ 0 := hPerfect.2.ne'
  have hProduct := prod_eq_two_mul hPerfect
  have dvd_of_factor {d p : ℕ} (hd2 : d.Coprime 2) (hp : p ∈ n.primeFactors)
      (hd : d ∣ 1 + p ^ n.factorization p) : d ∣ n := by
    apply hd2.dvd_of_dvd_mul_left
    rw [← hProduct]
    exact hd.trans (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp)
  have simple {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hd : p ∣ n) :
      p ∈ n.primeFactors ∧ n.factorization p = 1 := by
    refine ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩, ?_⟩
    have hpos := hp.factorization_pos_of_dvd hn hd
    have hlt : ¬ 2 ≤ n.factorization p := fun hle =>
      hp3 ((hSquares p).mp ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn).mpr hle⟩)
    omega
  rw [← Nat.factorization_def n Nat.prime_two] at hClass
  have hTwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn⟩
  have hFirstDvd : 598193 ∣ 1 + 2 ^ n.factorization 2 :=
    (by decide +kernel : 598193 ∣ 1 + (2 : ℕ) ^ 436).trans (one_add_pow_dvd_of_odd_mul hClass)
  obtain ⟨hFirst, hFirstExp⟩ := simple (p := 598193) (by norm_num) (by decide) (by decide)
    (dvd_of_factor (by decide) hTwo hFirstDvd)
  have hSecondDvd : 199 ∣ 1 + 598193 ^ n.factorization 598193 := by
    rw [hFirstExp]
    decide
  obtain ⟨hSecond, hSecondExp⟩ := simple (p := 199) (by norm_num) (by decide) (by decide)
    (dvd_of_factor (by decide) hFirst hSecondDvd)
  have hSquare : 5 ^ 2 ∣ n := dvd_of_factor (by decide) hSecond (by rw [hSecondExp]; decide)
  exact (by decide : (5 : ℕ) ≠ 3) ((hSquares 5).mp ⟨by norm_num, by decide, hSquare⟩)
