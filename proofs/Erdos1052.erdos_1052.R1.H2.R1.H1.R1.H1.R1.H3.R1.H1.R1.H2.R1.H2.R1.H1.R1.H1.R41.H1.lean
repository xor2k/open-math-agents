import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R41
import Mathlib

/-!
# Unitary perfect numbers coprime to 3

The estimate for the reciprocal product over distinct odd prime powers is adapted from
`proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R41.H1.lean`.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul prod_primeFactors_pow_self three_dvd_two_pow_add_one two_dvd_of_isUnitaryPerfect)

/-- The product of `1 + 1 / q` over the first `k` integers `q ≥ 7` congruent to `1` modulo `6`. -/
private def progressionProduct (k : ℕ) : ℚ :=
  ∏ j ∈ Finset.range k, (1 + 1 / ((6 * j + 7 : ℕ) : ℚ))

private theorem progressionProduct_mono : Monotone progressionProduct := by
  intro k m hkm
  unfold progressionProduct
  apply Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hkm)
  · intro j _
    positivity
  · intro j _ _
    exact le_add_of_nonneg_right (by positivity)

private theorem prod_le_progressionProduct (s : Finset ℕ)
    (hs : ∀ q ∈ s, q % 6 = 1 ∧ 7 ≤ q) :
    ∏ q ∈ s, (1 + 1 / (q : ℚ)) ≤ progressionProduct s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [progressionProduct]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => (hlt a h).false
    have ha6 := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ q ∈ s, q % 6 = 1 ∧ 7 ≤ q :=
      fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcard : s.card ≤ (a - 7) / 6 := by
      simpa only [Finset.card_range] using
        Finset.card_le_card_of_injOn (s := s) (t := Finset.range ((a - 7) / 6))
          (fun q : ℕ => (q - 7) / 6)
          (fun q hq => by
            change (q - 7) / 6 ∈ Finset.range ((a - 7) / 6)
            rw [Finset.mem_range]
            have := hs' q hq
            have := hlt q hq
            omega)
          (fun q hq r hr h => by
            have := hs' q hq
            have := hs' r hr
            change (q - 7) / 6 = (r - 7) / 6 at h
            omega)
    have hle : ((6 * s.card + 7 : ℕ) : ℚ) ≤ (a : ℚ) := by
      exact_mod_cast (show 6 * s.card + 7 ≤ a by omega)
    have hterm : 1 + 1 / (a : ℚ) ≤ 1 + 1 / ((6 * s.card + 7 : ℕ) : ℚ) :=
      add_le_add_right (one_div_le_one_div_of_le (by positivity) hle) 1
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_comm,
      progressionProduct, Finset.prod_range_succ]
    exact mul_le_mul (ih hs') hterm (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R41.H1 := by
  intro n hn h3
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := prod_eq_two_mul hn
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have hfac := Nat.factorization_def n Nat.prime_two
  have h3mul : ¬ 3 ∣ 2 * n := fun h =>
    h3 ((Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 3 2)).mp h)
  have h3add : ∀ p ∈ n.primeFactors, ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro p hp h
    apply h3mul
    rw [← hprod]
    exact h.trans (Finset.dvd_prod_of_mem _ hp)
  have hmod : ∀ p ∈ n.primeFactors, p ^ n.factorization p % 3 = 1 := by
    intro p hp
    have hd : ¬ 3 ∣ p ^ n.factorization p := fun h => h3 (h.trans (Nat.ordProj_dvd n p))
    have := h3add p hp
    omega
  have haeven : Even (padicValNat 2 n) := by
    by_contra h
    apply h3add 2 htwo
    rw [hfac, add_comm]
    exact three_dvd_two_pow_add_one (Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h))
  refine ⟨haeven, ?_, fun p hp _ => hmod p hp⟩

  let oddPrimes := n.primeFactors.erase 2
  let power (p : ℕ) := p ^ n.factorization p
  have hOdd : ∀ p ∈ oddPrimes, Odd (power p) := by
    intro p hp
    obtain ⟨hp2, hpN⟩ := Finset.mem_erase.mp hp
    exact ((Nat.prime_of_mem_primeFactors hpN).odd_of_ne_two hp2).pow
  -- Each odd prime power contributes a factor of two to the product for `2 * n`.
  have hcount : oddPrimes.card ≤ padicValNat 2 n + 1 := by
    have hdvd : 2 ^ oddPrimes.card ∣ 2 * n := by
      rw [← hprod, ← Finset.prod_const]
      refine (Finset.prod_dvd_prod_of_dvd _ _ ?_).trans
        (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _))
      intro p hp
      exact even_iff_two_dvd.mp (by simpa only [power, add_comm] using (hOdd p hp).add_one)
    have h := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero two_ne_zero hn0)).mp hdvd
    rw [Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, hfac] at h
    omega
  have hexp : ∀ p ∈ n.primeFactors, 0 < n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
  have hbound :
      ∏ p ∈ oddPrimes, (1 + 1 / (power p : ℚ)) ≤ progressionProduct oddPrimes.card := by
    have hinj : Set.InjOn power (oddPrimes : Set ℕ) := by
      intro p hp q hq heq
      have hpN := Finset.mem_of_mem_erase hp
      have hpp := Nat.prime_of_mem_primeFactors hpN
      have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
      have hpd : p ∣ power p := dvd_pow_self p (hexp p hpN).ne'
      rw [heq] at hpd
      exact (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hpd)
    have hres : ∀ q ∈ oddPrimes.image power, q % 6 = 1 ∧ 7 ≤ q := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have hpN := Finset.mem_of_mem_erase hp
      have hp2 := (Nat.prime_of_mem_primeFactors hpN).two_le
      have hmod2 := Nat.odd_iff.mp (hOdd p hp)
      have hmod3 : power p % 3 = 1 := hmod p hpN
      have hle : p ≤ power p := Nat.le_self_pow (hexp p hpN).ne' p
      omega
    simpa only [Finset.prod_image hinj, Finset.card_image_of_injOn hinj] using
      prod_le_progressionProduct (oddPrimes.image power) hres

  -- Divide the unitary-divisor product by the product of the prime powers.
  have hnormalized :
      (1 + 1 / (2 : ℚ) ^ padicValNat 2 n) *
        (∏ p ∈ oddPrimes, (1 + 1 / (power p : ℚ))) = 2 := by
    have hq : (∏ p ∈ n.primeFactors, (1 + 1 / (power p : ℚ))) = 2 := by
      have hpow : (∏ p ∈ n.primeFactors, (power p : ℚ)) = (n : ℚ) := by
        exact_mod_cast prod_primeFactors_pow_self hn0
      have hsum : (∏ p ∈ n.primeFactors, ((power p : ℚ) + 1)) = 2 * (n : ℚ) := by
        have hprod' : (∏ p ∈ n.primeFactors, (power p + 1)) = 2 * n := by
          simpa only [power, add_comm (1 : ℕ)] using hprod
        exact_mod_cast hprod'
      have hne (p : ℕ) (hp : p ∈ n.primeFactors) : (power p : ℚ) ≠ 0 := by
        exact_mod_cast pow_ne_zero (n.factorization p) (Nat.prime_of_mem_primeFactors hp).ne_zero
      rw [Finset.prod_congr rfl fun p hp => one_add_div (hne p hp),
        Finset.prod_div_distrib, hsum, hpow]
      exact mul_div_cancel_right₀ _ (by exact_mod_cast hn0)
    rw [← Finset.mul_prod_erase _ _ htwo] at hq
    simpa only [power, hfac, Nat.cast_pow, Nat.cast_ofNat] using hq

  have hupper {b k : ℕ} (hb : b ≤ padicValNat 2 n) (hk : oddPrimes.card ≤ k) :
      2 ≤ (1 + 1 / (2 : ℚ) ^ b) * progressionProduct k := by
    have hratio : 1 + 1 / (2 : ℚ) ^ padicValNat 2 n ≤ 1 + 1 / (2 : ℚ) ^ b :=
      add_le_add_right
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hb)) 1
    exact hnormalized.ge.trans (mul_le_mul hratio (hbound.trans (progressionProduct_mono hk))
      (Finset.prod_nonneg fun _ _ => by positivity) (by positivity))

  have ha0 : 0 < padicValNat 2 n := hfac ▸ hexp 2 htwo
  have ha2 := Nat.even_iff.mp haeven
  by_contra hlt
  by_cases hsmall : padicValNat 2 n ≤ 8
  · have h := hupper (b := 2) (k := 9) (by omega) (by omega)
    exact (not_lt_of_ge h) (by norm_num [progressionProduct, Finset.prod_range_succ])
  · have h := hupper (b := 10) (k := 49) (by omega) (by omega)
    exact (not_lt_of_ge h) (by norm_num [progressionProduct, Finset.prod_range_succ])
