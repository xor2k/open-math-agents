import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R41
import Mathlib

/-! The smallest odd prime factor of a unitary perfect number is a Mersenne prime if it occurs
to the first power. -/

open Finset

-- The unitary divisor sum identity follows the proof of Erdos1052.erdos_1052.R12.H3.R1.H1.
private theorem unitaryDivisorSum_eq_prod {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ Erdos1052.properUnitaryDivisors n, d) + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  classical
  have h0 := hn.ne'
  have hp : ∀ p ∈ n.primeFactors, p.Prime := fun _ => Nat.prime_of_mem_primeFactors
  have hpe : ∀ p ∈ n.primeFactors, n.factorization p ≠ 0 := fun _ h =>
    ((Nat.mem_primeFactors.mp h).1.factorization_pos_of_dvd h0 (Nat.dvd_of_mem_primeFactors h)).ne'
  have hprod : ∀ m ≠ 0, ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := fun m hm => by
    rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self hm
  have hU : ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∑ d ∈ (Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d := by
    have hins : (Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
        insert n (Erdos1052.properUnitaryDivisors n) := by
      unfold Erdos1052.properUnitaryDivisors
      rw [← Ico_insert_right hn, filter_insert, if_pos ⟨dvd_rfl, by simp [Nat.div_self hn]⟩]
    rw [hins, sum_insert (by simp [Erdos1052.properUnitaryDivisors]), add_comm]
  rw [hU, prod_one_add]
  symm
  refine sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) Nat.primeFactors ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro T hT
    have hT' := mem_powerset.mp (mem_coe.mp hT)
    have hsd := prod_sdiff (f := fun p => p ^ n.factorization p) hT'
    rw [hprod n h0] at hsd
    have ha : 0 < ∏ p ∈ T, p ^ n.factorization p := prod_pos fun p h => pow_pos (hp p (hT' h)).pos _
    have hd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := ⟨_, hsd.symm.trans (mul_comm _ _)⟩
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, Nat.le_of_dvd hn hd⟩, hd, ?_⟩)
    rw [Nat.div_eq_of_eq_mul_left ha hsd.symm]
    exact Nat.Coprime.prod_left fun p h => Nat.Coprime.prod_right fun q hq =>
      Nat.coprime_pow_primes _ _ (hp p (hT' h)) (hp q (mem_sdiff.mp hq).1) fun e => (mem_sdiff.mp hq).2 (e ▸ h)
  · intro d hd
    exact mem_coe.mpr (mem_powerset.mpr (Nat.primeFactors_mono (mem_filter.mp (mem_coe.mp hd)).2.1 h0))
  · intro T hT
    have hT' := mem_powerset.mp (mem_coe.mp hT)
    induction T using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      have ha' := hT' (mem_insert_self a s)
      have hs' := subset_trans (subset_insert a s) hT'
      rw [prod_insert ha, Nat.primeFactors_mul (pow_ne_zero _ (hp a ha').ne_zero)
        (prod_ne_zero_iff.mpr fun p h => pow_ne_zero _ (hp p (hs' h)).ne_zero),
        Nat.primeFactors_pow _ (hpe a ha'), (hp a ha').primeFactors, ih (mem_powerset.mpr hs') hs']; rfl
  · intro d hd
    obtain ⟨h1, hdn, hc⟩ := mem_filter.mp (mem_coe.mp hd)
    have hd0 : d ≠ 0 := by have := (mem_Icc.mp h1).1; omega
    have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdn) (Nat.pos_of_ne_zero hd0)).ne'
    calc ∏ p ∈ d.primeFactors, p ^ n.factorization p
      _ = ∏ p ∈ d.primeFactors, p ^ d.factorization p := prod_congr rfl fun p h => by
          have hnd : ¬ p ∣ n / d := fun h' => (Nat.prime_of_mem_primeFactors h).not_dvd_one <|
            hc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h) h'
          conv_lhs => rw [← Nat.mul_div_cancel' hdn]
          rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
      _ = d := hprod d hd0

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R41.H2 := by
  intro n p hn hp hp₂ hmin hfac
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hdiv := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp
  rw [hfac, pow_one, ← unitaryDivisorSum_eq_prod hn.2, hn.1, ← two_mul, add_comm 1 p] at hdiv
  obtain ⟨m, hm⟩ := (hpPrime.odd_of_ne_two hp₂).add_one
  have hm' : p + 1 = 2 * m := by omega
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
  intro q hq hqdiv
  by_contra hq₂
  have hn₂ : ¬ q ∣ 2 := fun hd => hq₂ (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two |>.mp hd)
  have hqn : q ∣ n := (hq.dvd_mul.mp (hqdiv.trans hdiv)).resolve_left hn₂
  have hpq := hmin q (hq.mem_primeFactors hqn hn.2.ne') hq₂
  rw [hm'] at hqdiv
  have hqm : q ∣ m := (hq.dvd_mul.mp hqdiv).resolve_left hn₂
  have hqle := Nat.le_of_dvd (by omega : 0 < m) hqm
  have := hpPrime.two_le
  omega
