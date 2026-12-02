import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R41
import Mathlib

/-! An odd prime divisor of `p + 1` would contradict the minimality of `p`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H4_R41.H2 := by
  intro n p hn hp hp₂ hmin hpow
  -- adapted from `prod_eq_two_mul` in Erdos1052.erdos_1052.R1.lean
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hdiv : p + 1 ∣ 2 * n := by
    have hd := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rwa [hprod, hpow, pow_one, add_comm 1 p] at hd
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have honly : ∀ r ∈ (p + 1).primeFactors, r = 2 := by
    intro r hr
    by_contra hr₂
    obtain ⟨hrPrime, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    have hrn : r ∣ n :=
      (hrPrime.dvd_mul.mp (hrd.trans hdiv)).resolve_left
        (fun h => hr₂ ((Nat.prime_dvd_prime_iff_eq hrPrime Nat.prime_two).mp h))
    have hpr := hmin r (Nat.mem_primeFactors.mpr ⟨hrPrime, hrn, hn.2.ne'⟩) hr₂
    have hrle := Nat.le_of_dvd (Nat.succ_pos p) hrd
    have hpo := hpPrime.odd_of_ne_two hp₂
    have hro := hrPrime.odd_of_ne_two hr₂
    rw [Nat.odd_iff] at hpo hro
    have hre : r = p := by omega
    subst r
    exact hpPrime.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hrd)
  refine ⟨(p + 1).factorization 2, Nat.eq_pow_of_factorization_eq_single (by omega) ?_⟩
  ext r
  by_cases hr : r = 2
  · subst r
    simp
  · rw [Finsupp.single_eq_of_ne hr]
    by_contra h
    exact hr (honly r (by simpa [← Nat.support_factorization] using h))
