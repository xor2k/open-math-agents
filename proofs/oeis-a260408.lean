import OMAStatements.S_oeis_a260408
import Mathlib

open Finset

namespace OMA.S_oeis_a260408

lemma L (n p q : ℕ) (hn : n ≠ 0) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p ≠ q) :
    q ≤ n / p := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hq' := Nat.prime_of_mem_primeFactors hq
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have hqn := Nat.dvd_of_mem_primeFactors hq
  obtain ⟨m, hm⟩ := hpn
  have hpos : 0 < p := hp'.pos
  have hmn : n / p = m := by rw [hm]; exact Nat.mul_div_cancel_left m hpos
  rw [hmn]
  have hcop : Nat.Coprime q p := (Nat.coprime_primes hq' hp').2 (Ne.symm hpq)
  have : q ∣ m := by
    rw [hm] at hqn
    exact hcop.dvd_of_dvd_mul_left hqn
  apply Nat.le_of_dvd _ this
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp at hm; exact absurd hm hn
  · exact h0

lemma comp_le (n : ℕ) (h1 : 1 < n) (hnp : ¬ n.Prime) : primeSum n ≤ inverseSum n := by
  unfold primeSum inverseSum
  have hn0 : n ≠ 0 := by omega
  have hne : n.primeFactors.Nonempty := by
    rw [Nat.nonempty_primeFactors]; exact h1
  by_cases hc : 2 ≤ n.primeFactors.card
  · set S := n.primeFactors with hS
    obtain ⟨P, hP, hPmax⟩ := Finset.exists_max_image S id hne
    have : 1 < (S.erase P).card + 1 := by rw [Finset.card_erase_add_one hP]; omega
    obtain ⟨p0, hp0⟩ : (S.erase P).Nonempty := by
      rw [← Finset.card_pos]; rw [Finset.card_erase_of_mem hP]; omega
    have hp0P : p0 ≠ P := Finset.ne_of_mem_erase hp0
    have hp0S : p0 ∈ S := Finset.mem_of_mem_erase hp0
    have hp0' : p0 ∈ (S.erase P) := hp0
    rw [← Finset.add_sum_erase S _ hP, ← Finset.add_sum_erase S (fun p => n / p) hP,
      ← Finset.add_sum_erase _ _ hp0', ← Finset.add_sum_erase _ (fun p => n / p) hp0']
    have e1 : p0 ≤ n / P := L n P p0 hn0 hP hp0S (Ne.symm hp0P)
    have e2 : P ≤ n / p0 := L n p0 P hn0 hp0S hP hp0P
    have e3 : ∑ x ∈ (S.erase P).erase p0, x ≤ ∑ x ∈ (S.erase P).erase p0, n / x := by
      apply Finset.sum_le_sum
      intro x hx
      have hxP : x ≠ P := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hxS : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      have := L n x P hn0 hxS hP hxP
      have := hPmax x hxS
      simp at *
      omega
    omega
  · have hcard : n.primeFactors.card = 1 := by
      have := Finset.card_pos.2 hne; omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hcard
    rw [hp]
    simp only [Finset.sum_singleton]
    have hpm : p ∈ n.primeFactors := by rw [hp]; simp
    have hp' := Nat.prime_of_mem_primeFactors hpm
    obtain ⟨m, hm⟩ := Nat.dvd_of_mem_primeFactors hpm
    have hmn : n / p = m := by rw [hm]; exact Nat.mul_div_cancel_left m hp'.pos
    rw [hmn]
    have hm1 : m ≠ 1 := by
      rintro rfl; apply hnp; rw [hm]; simpa using hp'
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
    have : m.minFac ∈ n.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨Nat.minFac_prime hm1, (Nat.minFac_dvd m).trans ⟨p, by rw [hm]; ring⟩, hn0⟩
    rw [hp] at this
    simp at this
    have hd := Nat.minFac_dvd m
    rw [this] at hd
    exact Nat.le_of_dvd (by omega) hd

lemma prime_val (p : ℕ) (hp : p.Prime) : primeSum p = p ∧ inverseSum p = 1 := by
  unfold primeSum inverseSum
  rw [Nat.Prime.primeFactors hp]
  simp [Nat.div_self hp.pos]

end OMA.S_oeis_a260408

theorem OMA.solution : type_of% @OMA.S_oeis_a260408.main := by
  intro x y ⟨h1, h2, h3, h4⟩
  open OMA.S_oeis_a260408 in
  by_cases hx : x.Prime <;> by_cases hy : y.Prime
  · exfalso
    obtain ⟨a, b⟩ := prime_val x hx
    obtain ⟨c, d⟩ := prime_val y hy
    omega
  · simp [hx, hy]
  · simp [hx, hy]
  · exfalso
    have a := comp_le x h1 hx
    have c := comp_le y (by omega) hy
    omega
