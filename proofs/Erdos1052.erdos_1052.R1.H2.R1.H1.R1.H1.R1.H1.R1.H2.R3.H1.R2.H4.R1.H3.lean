import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R2_H4_R1
import Mathlib

/-! An odd multiple of 587 forces two distinct contributions to the exponent of 7. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

namespace OMA.Erdos1052H3

private lemma prime_dvd_of_dvd_double {n p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (h : p ∣ 2 * n) : p ∣ n :=
  (hp.dvd_mul.mp h).resolve_left fun hd => (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hd)

private lemma dvd_of_dvd_unitary_factor {n p q : ℕ} (hPerfect : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : 2 < q)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  apply prime_dvd_of_dvd_double hq hq2
  rw [← prod_eq_two_mul hPerfect]
  exact hd.trans (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp)

private lemma simple_factor {n p : ℕ} (hn : n ≠ 0)
    (hSquare : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 3)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    n.factorization p = 1 := by
  have hPrime := Nat.prime_of_mem_primeFactors hp
  have hLower := (hPrime.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors hp)
  have hUpper : ¬ 2 ≤ n.factorization p := fun h =>
    hp3 ((hSquare p).mp ⟨hPrime, hp2, (hPrime.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

private lemma prime_2769467 : Nat.Prime 2769467 := by
  norm_num

private lemma pow_sq_step {b e e' m r1 r : ℕ} (he : e * 2 = e')
    (h1 : b ^ e ≡ r1 [MOD m]) (h2 : r1 ^ 2 ≡ r [MOD m]) : b ^ e' ≡ r [MOD m] := by
  subst he
  rw [pow_mul]
  exact (h1.pow 2).trans h2

private lemma pow_mul_step {b e1 e2 e' m r1 r2 r : ℕ} (he : e1 + e2 = e')
    (h1 : b ^ e1 ≡ r1 [MOD m]) (h2 : b ^ e2 ≡ r2 [MOD m]) (h3 : r1 * r2 ≡ r [MOD m]) :
    b ^ e' ≡ r [MOD m] := by
  subst he
  rw [pow_add]
  exact (h1.mul h2).trans h3

private lemma dvd_two_pow_add_one {a : ℕ} (hOdd : a % 2 = 1) (h587 : 587 ∣ a) :
    2769467 ∣ 1 + 2 ^ a := by
  obtain ⟨k, rfl⟩ := h587
  have hk : Odd k := Nat.odd_iff.mpr (by omega)
  have hBase : 2769467 ∣ (2 : ℕ) ^ 587 + 1 := by
    have h16 : 2 ^ 16 ≡ 65536 [MOD 2769467] := by decide
    have h32 : 2 ^ 32 ≡ 2293446 [MOD 2769467] :=
      pow_sq_step rfl h16 (by decide)
    have h64 : 2 ^ 64 ≡ 971968 [MOD 2769467] :=
      pow_sq_step rfl h32 (by decide)
    have h128 : 2 ^ 128 ≡ 1209984 [MOD 2769467] :=
      pow_sq_step rfl h64 (by decide)
    have h256 : 2 ^ 256 ≡ 1936975 [MOD 2769467] :=
      pow_sq_step rfl h128 (by decide)
    have h512 : 2 ^ 512 ≡ 430116 [MOD 2769467] :=
      pow_sq_step rfl h256 (by decide)
    have h576 : 2 ^ 576 ≡ 2405704 [MOD 2769467] :=
      pow_mul_step rfl h512 h64 (by decide)
    have h587 : 2 ^ 587 ≡ 2769466 [MOD 2769467] :=
      pow_mul_step rfl h576 (by decide : 2 ^ 11 ≡ 2048 [MOD 2769467]) (by decide)
    have hAdd : 2 ^ 587 + 1 ≡ 0 [MOD 2769467] :=
      (h587.add_right 1).trans (by decide)
    exact Nat.dvd_of_mod_eq_zero hAdd
  rw [pow_mul, add_comm]
  exact hBase.trans (by simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow (2 ^ 587) 1)

end OMA.Erdos1052H3

open OMA.Erdos1052H3 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R2_H4_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n hPerfect hSquare _ hLarge _ _ _ hOdd h587
  exfalso
  have hn : n ≠ 0 := hPerfect.2.ne'
  have h2 : 2 ∈ n.primeFactors := by
    have hPos : 1 ≤ n.factorization 2 := by
      rw [Nat.factorization_def n Nat.prime_two]
      omega
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn).mpr hPos, hn⟩
  have hSourceDvd : 2769467 ∣ n := by
    apply dvd_of_dvd_unitary_factor hPerfect h2 prime_2769467 (by decide)
    rw [Nat.factorization_def n Nat.prime_two]
    exact dvd_two_pow_add_one hOdd h587
  have hSource : 2769467 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime_2769467, hSourceDvd, hn⟩
  have hSourceExp := simple_factor hn hSquare hSource (by decide) (by decide)
  have h13 : 13 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨by decide, ?_, hn⟩
    apply dvd_of_dvd_unitary_factor hPerfect hSource (by decide) (by decide)
    rw [hSourceExp]
    decide
  have h41 : 41 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨by decide, ?_, hn⟩
    apply dvd_of_dvd_unitary_factor hPerfect hSource (by decide) (by decide)
    rw [hSourceExp]
    decide
  have h13Exp := simple_factor hn hSquare h13 (by decide) (by decide)
  have h41Exp := simple_factor hn hSquare h41 (by decide) (by decide)
  have hPair : ({13, 41} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact h13
    · exact h41
  have hPairDvd := Finset.prod_dvd_prod_of_subset {13, 41} n.primeFactors
    (fun p => 1 + p ^ n.factorization p) hPair
  rw [prod_eq_two_mul hPerfect] at hPairDvd
  have h49 : 7 ^ 2 ∣ 2 * n := by
    apply dvd_trans _ hPairDvd
    rw [Finset.prod_insert (by decide), Finset.prod_singleton, h13Exp, h41Exp]
    decide
  have h7sq : 7 ^ 2 ∣ n :=
    (show (7 ^ 2 : ℕ).Coprime 2 by decide).dvd_of_dvd_mul_left h49
  have h73 := (hSquare 7).mp ⟨by decide, by decide, h7sq⟩
  omega
