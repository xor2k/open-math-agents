import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R41
import Mathlib

/-!
# Unitary perfect numbers coprime to three

The product comparison follows @Hankyone's proof in
`proofs/Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H3.R1.H2.R41.H1.lean`.
The numerical bounds follow the proof of the same claim in
`proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R41.H1.lean`.
The unitary-divisor product formula and the bound on the number of odd prime factors
are from @adammcarter's reduction `Erdos1052.erdos_1052.R1`.
-/

open scoped BigOperators

private def abundancyFactor (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

private theorem abundancyFactor_le {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) :
    abundancyFactor v ≤ abundancyFactor u := by
  have hu' : (0 : ℚ) < u := by exact_mod_cast hu
  have huv' : (u : ℚ) ≤ v := by exact_mod_cast huv
  exact add_le_add (le_refl 1) (one_div_le_one_div_of_le hu' huv')

private def progressionProduct (k : ℕ) : ℚ :=
  ∏ j ∈ Finset.range k, abundancyFactor (6 * j + 7)

private theorem progressionProduct_mono {k l : ℕ} (h : k ≤ l) :
    progressionProduct k ≤ progressionProduct l := by
  apply Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono h)
  · intro j _
    unfold abundancyFactor
    positivity
  · intro j _ _
    unfold abundancyFactor
    exact le_add_of_nonneg_right (by positivity)

/-- In a set of distinct positive integers congruent to one modulo six, excluding `1`,
the successive elements are at least 7, 13, 19, and so on. -/
private theorem prod_abundancyFactor_le (s : Finset ℕ)
    (hs : ∀ q ∈ s, q % 6 = 1 ∧ 7 ≤ q) :
    ∏ q ∈ s, abundancyFactor q ≤ progressionProduct s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [progressionProduct]
  | insert q t hlt ih =>
    have hqt : q ∉ t := fun h => (hlt q h).false
    have hq := hs q (Finset.mem_insert_self q t)
    have ht (r : ℕ) (hr : r ∈ t) := hs r (Finset.mem_insert_of_mem hr)
    have hcard : t.card ≤ (Finset.range ((q - 7) / 6)).card := by
      apply Finset.card_le_card_of_injOn (fun r => (r - 7) / 6)
      · intro r hr
        have hr' := ht r hr
        have hrq := hlt r hr
        simpa only [Finset.mem_coe, Finset.mem_range] using
          (show (r - 7) / 6 < (q - 7) / 6 by omega)
      · intro r hr u hu h
        have hr' := ht r hr
        have hu' := ht u hu
        change (r - 7) / 6 = (u - 7) / 6 at h
        omega
    rw [Finset.card_range] at hcard
    have hle : 6 * t.card + 7 ≤ q := by omega
    have hfactor := abundancyFactor_le (by positivity) hle
    rw [Finset.prod_insert hqt, Finset.card_insert_of_notMem hqt,
      progressionProduct, Finset.prod_range_succ, mul_comm]
    exact mul_le_mul (ih ht) hfactor
      (by unfold abundancyFactor; positivity)
      (Finset.prod_nonneg fun j _ => by unfold abundancyFactor; positivity)

private theorem progressionProduct_one : progressionProduct 1 < 2 := by
  norm_num [progressionProduct, abundancyFactor, Finset.prod_range_succ]

private theorem progressionProduct_nine : abundancyFactor (2 ^ 2) * progressionProduct 9 < 2 := by
  norm_num [progressionProduct, abundancyFactor, Finset.prod_range_succ]

private theorem progressionProduct_fortyNine :
    abundancyFactor (2 ^ 10) * progressionProduct 49 < 2 := by
  norm_num [progressionProduct, abundancyFactor, Finset.prod_range_succ]

open OMA.R_Erdos1052_erdos_1052_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R41.H1 := by
  intro n hn h3
  have hn0 : n ≠ 0 := hn.2.ne'
  have hbalance := prod_eq_two_mul hn
  have h3mul : ¬ 3 ∣ 2 * n := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h | h
    · omega
    · exact h3 h
  have hmod (p : ℕ) (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
    have hq : ¬ 3 ∣ p ^ n.factorization p := fun h =>
      h3 ((Nat.prime_three.dvd_of_dvd_pow h).trans (Nat.dvd_of_mem_primeFactors hp))
    have hq1 : ¬ 3 ∣ 1 + p ^ n.factorization p := fun h =>
      h3mul (h.trans (hbalance ▸ Finset.dvd_prod_of_mem _ hp))
    omega
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have heven : Even (padicValNat 2 n) := by
    by_contra h
    have hodd := Nat.not_even_iff_odd.mp h
    have h2mem : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat hodd.pos, hn0⟩
    have hres := hmod 2 h2mem
    obtain ⟨k, hk⟩ := hodd
    rw [hf2, hk, pow_succ, pow_mul] at hres
    have hfour : ((2 : ℕ) ^ 2) ^ k % 3 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    rw [Nat.mul_mod, hfour] at hres
    norm_num at hres
  refine ⟨heven, ?_, fun p hp _ => hmod p hp⟩
  by_contra hlt
  let oddPrimes := n.primeFactors.erase 2
  let primePower (p : ℕ) := p ^ n.factorization p
  have hexp (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
  have hprimeFactors (p : ℕ) (hp : p ∈ n.primeFactors) : (primePower p).primeFactors = {p} :=
    Nat.primeFactors_prime_pow (hexp p hp).ne' (Nat.prime_of_mem_primeFactors hp)
  have hinj : Set.InjOn primePower (oddPrimes : Set ℕ) := by
    intro p hp r hr heq
    have h := hprimeFactors p (Finset.mem_of_mem_erase hp)
    rw [heq, hprimeFactors r (Finset.mem_of_mem_erase hr)] at h
    exact (Finset.singleton_inj.mp h).symm
  have hresidues (q : ℕ) (hq : q ∈ oddPrimes.image primePower) : q % 6 = 1 ∧ 7 ≤ q := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp2, hp⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hq2 := Nat.odd_iff.mp ((hprime.odd_of_ne_two hp2).pow (n := n.factorization p))
    have hq3 := hmod p hp
    have hge := hprime.two_le.trans (Nat.le_self_pow (hexp p hp).ne' p)
    change p ^ n.factorization p % 6 = 1 ∧ 7 ≤ p ^ n.factorization p
    omega
  have hcard : oddPrimes.card ≤ padicValNat 2 n + 1 := by
    simpa only [oddPrimes, Finset.filter_ne'] using card_odd_primeFactors_le hn
  have hbound :
      ∏ p ∈ oddPrimes, abundancyFactor (primePower p) ≤ progressionProduct oddPrimes.card := by
    have h := prod_abundancyFactor_le (oddPrimes.image primePower) hresidues
    rwa [Finset.prod_image hinj, Finset.card_image_of_injOn hinj] at h
  have habundancy : ∏ p ∈ n.primeFactors, abundancyFactor (primePower p) = 2 := by
    have hnum : ∏ p ∈ n.primeFactors, (1 + (primePower p : ℚ)) = 2 * (n : ℚ) := by
      exact_mod_cast hbalance
    have hden : ∏ p ∈ n.primeFactors, (primePower p : ℚ) = (n : ℚ) := by
      exact_mod_cast prod_primeFactors_pow_self hn0
    have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) :
        abundancyFactor (primePower p) = (1 + (primePower p : ℚ)) / (primePower p : ℚ) := by
      have hq : (primePower p : ℚ) ≠ 0 := by
        exact_mod_cast (pow_ne_zero (n.factorization p) (Nat.prime_of_mem_primeFactors hp).ne_zero)
      rw [abundancyFactor, one_add_div hq, add_comm]
    have hn0' : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    rw [Finset.prod_congr rfl hfactor, Finset.prod_div_distrib, hnum, hden,
      mul_div_cancel_right₀ _ hn0']
  by_cases h2 : 2 ∈ n.primeFactors
  · have ha : 0 < padicValNat 2 n := hf2 ▸ hexp 2 h2
    have hsplit : abundancyFactor (2 ^ padicValNat 2 n) *
        (∏ p ∈ oddPrimes, abundancyFactor (primePower p)) = 2 := by
      rw [← Finset.mul_prod_erase _ _ h2] at habundancy
      simpa only [primePower, hf2, oddPrimes] using habundancy
    have hestimate {lo hi : ℕ} (hlo : lo ≤ padicValNat 2 n) (hhi : oddPrimes.card ≤ hi) :
        2 ≤ abundancyFactor (2 ^ lo) * progressionProduct hi := by
      rw [← hsplit]
      have hfactor := abundancyFactor_le (by positivity)
        (Nat.pow_le_pow_right (by decide : 0 < 2) hlo)
      exact mul_le_mul hfactor (hbound.trans (progressionProduct_mono hhi))
        (Finset.prod_nonneg fun p _ => by unfold abundancyFactor; positivity)
        (by unfold abundancyFactor; positivity)
    obtain ⟨k, hk⟩ := heven
    by_cases hsmall : padicValNat 2 n ≤ 8
    · exact (not_lt_of_ge (hestimate (lo := 2) (hi := 9) (by omega) (by omega)))
        progressionProduct_nine
    · exact (not_lt_of_ge (hestimate (lo := 10) (hi := 49) (by omega) (by omega)))
        progressionProduct_fortyNine
  · have ha : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd fun h =>
      h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hn0⟩)
    have hodd : ∏ p ∈ oddPrimes, abundancyFactor (primePower p) = 2 := by
      simpa only [oddPrimes, Finset.erase_eq_of_notMem h2] using habundancy
    have hcard' : oddPrimes.card ≤ 1 := by omega
    have hupper := hbound.trans_lt ((progressionProduct_mono hcard').trans_lt progressionProduct_one)
    exact (lt_irrefl (2 : ℚ)) (hodd ▸ hupper)
