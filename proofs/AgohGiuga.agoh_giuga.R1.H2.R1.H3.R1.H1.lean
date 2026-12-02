import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1
import Mathlib

/-! The Korselt and Giuga conditions force oddness, at least three prime factors,
and a product divisibility at every prime factor. -/

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1.H1 := by
  intro h n hn hsf hk hg
  have hn_gt : 1 < n := hn.1
  have hprod := Nat.prod_primeFactors_of_squarefree hsf
  -- adapted from `strongGiuga_props` in AgohGiuga.agoh_giuga.variants._1000_le_digits_length_of_isStrongGiuga.lean
  have hcard_two : 2 ≤ n.primeFactors.card := by
    by_contra! hlt
    interval_cases hc : n.primeFactors.card
    · have hempty := Finset.card_eq_zero.mp hc
      rw [hempty, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hs⟩ := Finset.card_eq_one.mp hc
      have hp : p ∈ n.primeFactors := by simp [hs]
      rw [hs, Finset.prod_singleton] at hprod
      exact hn.2 (hprod ▸ Nat.prime_of_mem_primeFactors hp)
  have hcard : 3 ≤ n.primeFactors.card := by
    by_contra! hlt
    obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.mp (show n.primeFactors.card = 2 by omega)
    have hp : p ∈ n.primeFactors := by simp [hs]
    have hq : q ∈ n.primeFactors := by simp [hs]
    rw [hs, Finset.prod_insert (by simpa using hpq), Finset.prod_singleton] at hprod
    -- For a semiprime the larger prime cannot divide the smaller prime minus one.
    have exclude_pair (a b : ℕ) (ha : a ∈ n.primeFactors) (hb : b ∈ n.primeFactors)
        (hab : a < b) (heq : a * b = n) : False := by
      have ha_two := (Nat.prime_of_mem_primeFactors ha).two_le
      have hb_pos := (Nat.prime_of_mem_primeFactors hb).pos
      have hquot : n / b = a := by rw [← heq, Nat.mul_div_cancel _ hb_pos]
      have hdiv := hg b hb
      rw [hquot] at hdiv
      have hle := Nat.le_of_dvd (show 0 < a - 1 by omega) hdiv
      omega
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact exclude_pair p q hp hq hlt hprod
    · exact exclude_pair q p hq hp hgt ((mul_comm q p).trans hprod)
  have hodd : Odd n := by
    obtain ⟨p, hp, hp_ne⟩ :=
      Finset.exists_mem_ne (show 1 < n.primeFactors.card by omega) 2
    have htwo : 2 ∣ n - 1 :=
      (even_iff_two_dvd.mp ((Nat.prime_of_mem_primeFactors hp).even_sub_one hp_ne)).trans
        (hk p hp)
    exact Nat.odd_iff.mpr (by omega)
  apply h n hodd hsf hcard
  intro p hp
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  have hquot : 1 ≤ n / p :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' hp_dvd
  have hsplit : n - 1 = (p - 1) * (n / p) + (n / p - 1) := by
    have hle := Nat.div_le_self n p
    rw [Nat.sub_mul, one_mul, hmul]
    omega
  have hdiff := Nat.dvd_sub (hk p hp) (dvd_mul_right (p - 1) (n / p))
  rw [hsplit, Nat.add_sub_cancel_left] at hdiff
  have hcop : Nat.Coprime p (p - 1) :=
    (Nat.coprime_self_sub_right hp_prime.one_le).mpr (by simp)
  exact hcop.mul_dvd_of_dvd_of_dvd (hg p hp) hdiff
