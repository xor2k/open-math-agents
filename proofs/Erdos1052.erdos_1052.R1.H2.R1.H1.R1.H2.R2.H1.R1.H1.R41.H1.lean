import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R41
import Mathlib

/-!
# Unitary perfect numbers coprime to 3

The lower bound for the exponent of 2 uses the product estimate from
`proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R41.H1.lean`.
-/

open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1 (card_odd_primeFactors_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul prod_primeFactors_pow_self three_dvd_two_pow_add_one two_dvd_of_isUnitaryPerfect)

private def progressionProduct (k : ℕ) : ℚ :=
  ∏ i ∈ Finset.range k, (1 + 1 / ((6 * i + 7 : ℕ) : ℚ))

private theorem progressionProduct_mono {k l : ℕ} (h : k ≤ l) :
    progressionProduct k ≤ progressionProduct l := by
  apply Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono h)
  · intro i hi
    positivity
  · intro i hi hik
    exact le_add_of_nonneg_right (by positivity)

private theorem prod_le_progressionProduct (s : Finset ℕ)
    (hs : ∀ q ∈ s, q % 6 = 1 ∧ 7 ≤ q) :
    ∏ q ∈ s, (1 + 1 / (q : ℚ)) ≤ progressionProduct s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [progressionProduct]
  | insert a s hlt ih =>
    have has : a ∉ s := fun ha => (hlt a ha).false
    have ha := hs a (Finset.mem_insert_self a s)
    have hs' (q : ℕ) (hq : q ∈ s) := hs q (Finset.mem_insert_of_mem hq)
    have hcard : s.card ≤ (a - 7) / 6 := by
      rw [← Finset.card_range ((a - 7) / 6)]
      apply Finset.card_le_card_of_injOn (fun q => (q - 7) / 6)
      · intro q hq
        have := hs' q hq
        have := hlt q hq
        change (q - 7) / 6 ∈ Finset.range ((a - 7) / 6)
        rw [Finset.mem_range]
        omega
      · intro q hq r hr heq
        have := hs' q hq
        have := hs' r hr
        change (q - 7) / 6 = (r - 7) / 6 at heq
        omega
    have hbound : ((6 * s.card + 7 : ℕ) : ℚ) ≤ (a : ℚ) := by
      exact_mod_cast (show 6 * s.card + 7 ≤ a by omega)
    have hfactor : (1 : ℚ) + 1 / (a : ℚ) ≤ 1 + 1 / ((6 * s.card + 7 : ℕ) : ℚ) :=
      add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) hbound)
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, progressionProduct,
      Finset.prod_range_succ, mul_comm (1 + 1 / (a : ℚ))]
    exact mul_le_mul (ih hs') hfactor (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)

private theorem progressionProduct_nine : (5 / 4 : ℚ) * progressionProduct 9 < 2 := by
  simp only [progressionProduct, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

private theorem progressionProduct_fortyNine :
    (1 + 1 / 1024 : ℚ) * progressionProduct 49 < 2 := by
  simp only [progressionProduct, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

private theorem unitaryAbundancy {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  calc
    _ = (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) /
        (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hp0 : ((p ^ n.factorization p : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
      rw [Nat.cast_add, Nat.cast_one, add_div, div_self hp0, add_comm]
    _ = 2 := by
      rw [← Nat.cast_prod, ← Nat.cast_prod, prod_eq_two_mul hn, prod_primeFactors_pow_self hn.2.ne']
      push_cast
      exact mul_div_cancel_right₀ _ hn0

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R41.H1 := by
  intro n hn h3
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have hbalance := prod_eq_two_mul hn
  have hdvd (p : ℕ) (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2 * n :=
    hbalance ▸ Finset.dvd_prod_of_mem _ hp
  have h3prod : ¬ 3 ∣ 2 * n := by
    rw [Nat.prime_three.dvd_mul]
    exact not_or.mpr ⟨by norm_num, h3⟩
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have heven : Even (padicValNat 2 n) := by
    by_contra h
    rw [Nat.not_even_iff_odd, Nat.odd_iff] at h
    have hseed := hdvd 2 h2mem
    rw [hf2, add_comm] at hseed
    exact h3prod ((three_dvd_two_pow_add_one h).trans hseed)
  have hres (p : ℕ) (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
    have hpow : ¬ 3 ∣ p ^ n.factorization p := fun h =>
      h3 ((Nat.prime_three.dvd_of_dvd_pow h).trans (Nat.dvd_of_mem_primeFactors hp))
    have hadd : ¬ 3 ∣ 1 + p ^ n.factorization p := fun h => h3prod (h.trans (hdvd p hp))
    omega
  refine ⟨heven, ?_, fun p hp _ => hres p hp⟩
  let oddPrimes := n.primeFactors.erase 2
  let primePower (p : ℕ) := p ^ n.factorization p
  have hexp (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 :=
    ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)).ne'
  have ha0 : 0 < padicValNat 2 n := by
    rw [← hf2]
    exact Nat.pos_of_ne_zero (hexp 2 h2mem)
  have haEven := Nat.even_iff.mp heven
  have ha2 : 2 ≤ padicValNat 2 n := by omega
  have hinj : Set.InjOn primePower (oddPrimes : Set ℕ) := by
    intro p hp q hq heq
    have hp' := Finset.mem_of_mem_erase (Finset.mem_coe.mp hp)
    have hq' := Finset.mem_of_mem_erase (Finset.mem_coe.mp hq)
    have hpp := Nat.prime_of_mem_primeFactors hp'
    have hqp := Nat.prime_of_mem_primeFactors hq'
    have hdiv : p ∣ primePower p := dvd_pow_self p (hexp p hp')
    rw [heq] at hdiv
    exact (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hdiv)
  have hbound :
      ∏ p ∈ oddPrimes, (1 + 1 / (primePower p : ℚ)) ≤ progressionProduct oddPrimes.card := by
    have hval (q : ℕ) (hq : q ∈ oddPrimes.image primePower) : q % 6 = 1 ∧ 7 ≤ q := by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hpm
      have hq3 : primePower p % 3 = 1 := hres p hpm
      have hq2 : primePower p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2).pow
      have hqge : 2 ≤ primePower p := hpp.two_le.trans (Nat.le_self_pow (hexp p hpm) p)
      exact ⟨by omega, by omega⟩
    simpa only [Finset.prod_image hinj, Finset.card_image_of_injOn hinj] using
      prod_le_progressionProduct (oddPrimes.image primePower) hval
  have hcard : oddPrimes.card ≤ padicValNat 2 n + 1 := by
    simpa only [oddPrimes, Finset.filter_ne'] using card_odd_primeFactors_le hn
  have habundancy := unitaryAbundancy hn
  rw [← Finset.mul_prod_erase _ _ h2mem, hf2, Nat.cast_pow, Nat.cast_ofNat] at habundancy
  change (1 + 1 / (2 : ℚ) ^ padicValNat 2 n) *
    (∏ p ∈ oddPrimes, (1 + 1 / (primePower p : ℚ))) = 2 at habundancy
  have hnonneg : 0 ≤ ∏ p ∈ oddPrimes, (1 + 1 / (primePower p : ℚ)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have htwo_le {k : ℕ} (hk : k ≤ padicValNat 2 n) :
      1 + 1 / (2 : ℚ) ^ padicValNat 2 n ≤ 1 + 1 / (2 : ℚ) ^ k :=
    add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hk))
  by_contra hlt
  by_cases ha10 : 10 ≤ padicValNat 2 n
  · have hk : oddPrimes.card ≤ 49 := by omega
    have htwo : 1 + 1 / (2 : ℚ) ^ padicValNat 2 n ≤ 1 + 1 / 1024 :=
      (htwo_le ha10).trans_eq (by norm_num)
    have htotal := mul_le_mul htwo (hbound.trans (progressionProduct_mono hk)) hnonneg (by positivity)
    rw [habundancy] at htotal
    exact (not_lt_of_ge htotal) progressionProduct_fortyNine
  · have hk : oddPrimes.card ≤ 9 := by omega
    have htwo : 1 + 1 / (2 : ℚ) ^ padicValNat 2 n ≤ 5 / 4 :=
      (htwo_le ha2).trans_eq (by norm_num)
    have htotal := mul_le_mul htwo (hbound.trans (progressionProduct_mono hk)) hnonneg (by positivity)
    rw [habundancy] at htotal
    exact (not_lt_of_ge htotal) progressionProduct_nine
