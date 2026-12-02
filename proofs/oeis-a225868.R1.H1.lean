import OMAReductions.R_oeis_a225868_R1
import Mathlib

open OMA.S_oeis_a225868

/-- At (k=2), every divisor greater than one of (m+2) is counted when (m) is odd. -/
private theorem nontrivial_divisors_card_le_three {m : ℕ} (hm : InSeq m) (hp : m.Prime)
    {s : Finset ℕ} (hs : ∀ d ∈ s, 1 < d ∧ d ∣ m + 2) : s.card ≤ 3 := by
  change f m = 3 at hm
  have hk : 2 ∈ Finset.Icc 2 ((m - 2) / 2) := by
    by_contra h
    have hlt : (m - 2) / 2 < 2 := by simpa [Finset.mem_Icc] using h
    simp [f, Finset.Icc_eq_empty_of_lt hlt] at hm
  have hm6 : 6 ≤ m := by
    have := (Finset.mem_Icc.mp hk).2
    omega
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hsub : s ⊆ (m + 2).divisors.filter (fun d => 1 < d ∧ 2 ∣ m + d) := by
    intro d hd
    obtain ⟨hd1, hdvd⟩ := hs d hd
    have hd2 : ¬ 2 ∣ d := fun h => by
      have := h.trans hdvd
      omega
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hd1, by omega⟩
  calc
    s.card ≤ cnt m 2 := Finset.card_le_card hsub
    _ ≤ f m := Finset.le_sup (f := cnt m) hk
    _ = 3 := hm

theorem OMA.solution : OMA.R_oeis_a225868_R1.H1 := by
  intro m hm hp
  let p := (m + 2).minFac
  have hne : m + 2 ≠ 0 := by omega
  have hprime : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ m + 2 := Nat.minFac_dvd _
  by_cases hunique : ∀ q : ℕ, q.Prime → q ∣ m + 2 → q = p
  · let k := (m + 2).primeFactorsList.length
    have heq : m + 2 = p ^ k := Nat.eq_prime_pow_of_unique_prime_dvd hne (fun {q} => hunique q)
    have hk0 : k ≠ 0 := by
      intro hk
      rw [hk, pow_zero] at heq
      omega
    have hmono : StrictMono (fun i : ℕ => p ^ i) := fun _ _ h =>
      Nat.pow_lt_pow_right hprime.one_lt h
    let s := (Finset.Icc 1 k).map ⟨_, hmono.injective⟩
    have hbound := nontrivial_divisors_card_le_three hm hp (s := s) (by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hd
      obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
      exact ⟨by simpa using hmono (show 0 < i by omega), heq.symm ▸ pow_dvd_pow p hik⟩)
    have hk3 : k ≤ 3 := by simpa [s] using hbound
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with hk | hk | hk
    · exact Or.inl (by simpa [heq, hk] using hprime)
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr ⟨p, hprime, by simpa [hk] using heq⟩)
  · push Not at hunique
    obtain ⟨q, hq, hqd, hqp⟩ := hunique
    have hpqd : p * q ∣ m + 2 := Nat.Prime.dvd_mul_of_dvd_ne hqp.symm hprime hq hpd hqd
    obtain ⟨r, hr⟩ := hpqd
    have hrpos : 0 < r := by
      by_contra! h
      have : r = 0 := by omega
      simp [this] at hr
    have hppq : p < p * q := by
      simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hprime.pos
    have hqpq : q < p * q := by
      simpa using Nat.mul_lt_mul_of_pos_right hprime.one_lt hq.pos
    have hr1 : r = 1 := by
      by_contra hr1
      have hpqn : p * q < m + 2 := by
        rw [hr]
        simpa using Nat.mul_lt_mul_of_pos_left (show 1 < r by omega)
          (Nat.mul_pos hprime.pos hq.pos)
      let s : Finset ℕ := {p, q, p * q, m + 2}
      have hcard : s.card = 4 := by
        simp [s, hqp.symm, hppq.ne, hqpq.ne, hpqn.ne, (hppq.trans hpqn).ne, (hqpq.trans hpqn).ne]
      have hbound := nontrivial_divisors_card_le_three hm hp (s := s) (by
        intro d hd
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact ⟨hprime.one_lt, hpd⟩
        · exact ⟨hq.one_lt, hqd⟩
        · exact ⟨hprime.one_lt.trans hppq, ⟨r, hr⟩⟩
        · exact ⟨by omega, dvd_rfl⟩)
      omega
    have hprod : m + 2 = p * q := by simpa [hr1] using hr
    right
    left
    rw [hprod]
    simpa [Nat.primeFactorsList_prime hprime, Nat.primeFactorsList_prime hq] using
      (Nat.perm_primeFactorsList_mul hprime.ne_zero hq.ne_zero).length_eq
