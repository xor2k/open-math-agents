import OMAStatements.S_mo_413105

namespace OMA.S_mo_413105

private theorem exists_pow_of_primeFactors {n p : ℕ} (hn : n ≠ 0)
    (h : n.primeFactors = {p}) : ∃ a : ℕ, n = p ^ a := by
  refine ⟨n.factorization p, ?_⟩
  simpa only [h, Finset.prod_singleton] using Nat.prod_primeFactors_pow_factorization hn

private theorem three_pow_mod_eight (k r : ℕ) :
    (3 : ZMod 8) ^ (2 * k + r) = 3 ^ r := by
  rw [pow_add, pow_mul, show (3 : ZMod 8) ^ 2 = 1 by decide, one_pow, one_mul]

private theorem three_pow_residues (b : ℕ) :
    ((3 : ZMod 8) ^ b = 1 ∧ ∃ k : ℕ, b = 2 * k) ∨ (3 : ZMod 8) ^ b = 3 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' b
  · exact Or.inl ⟨by simpa using three_pow_mod_eight k 0, k, rfl⟩
  · exact Or.inr (by simpa using three_pow_mod_eight k 1)

private theorem two_pow_mod_eight {a : ℕ} (ha : 3 ≤ a) : (2 : ZMod 8) ^ a = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [pow_add, show (2 : ZMod 8) ^ 3 = 0 by decide, zero_mul]

private theorem odd_dvd_two_pow {d a : ℕ} (hd : d ∣ 2 ^ a) (ho : ¬ 2 ∣ d) : d = 1 := by
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  cases j with
  | zero => simp
  | succ j => exact (ho (dvd_pow_self 2 (Nat.succ_ne_zero j))).elim

-- Halving the two factors of the difference of squares gives consecutive divisors of a power of two.
private theorem two_pow_of_square {a k : ℕ} (h : 2 ^ a + 1 = 3 ^ (2 * k)) :
    (2 : ℕ) ^ a = 8 := by
  obtain ⟨t, ht⟩ := (show Odd (3 : ℕ) by decide).pow (n := k)
  rw [Nat.mul_comm 2 k, pow_mul, ht] at h
  have hprod : 4 * (t * (t + 1)) = 2 ^ a := by nlinarith only [h]
  have hd : t * (t + 1) ∣ 2 ^ a := ⟨4, by rw [← hprod, Nat.mul_comm 4]⟩
  have hpos : 0 < (2 : ℕ) ^ a := by positivity
  have ht_one : t = 1 := by
    by_cases he : 2 ∣ t
    · have hnext := odd_dvd_two_pow ((dvd_mul_left (t + 1) t).trans hd) (by omega)
      have ht_zero : t = 0 := by omega
      simp [ht_zero] at hprod
      omega
    · exact odd_dvd_two_pow ((dvd_mul_right t (t + 1)).trans hd) he
  simpa [ht_one] using hprod.symm

private theorem two_to_three {a b : ℕ} (h : 2 ^ a + 1 = 3 ^ b) (ha : 1 < (2 : ℕ) ^ a) :
    (2 : ℕ) ^ a = 2 ∨ (2 : ℕ) ^ a = 8 := by
  have hmod : (2 : ZMod 8) ^ a + 1 = 3 ^ b := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ZMod 8)) h
  rcases three_pow_residues b with ⟨_, k, rfl⟩ | hb
  · exact Or.inr (two_pow_of_square h)
  · rw [hb] at hmod
    have ha_lt : a < 3 := by
      by_contra! ha_ge
      rw [two_pow_mod_eight ha_ge, zero_add] at hmod
      exact (by decide : (1 : ZMod 8) ≠ 3) hmod
    interval_cases a
    · norm_num at ha
    · exact Or.inl (by norm_num)
    · exact ((by decide : (2 : ZMod 8) ^ 2 + 1 ≠ 3) hmod).elim

private theorem three_to_two {a b : ℕ} (h : 3 ^ b + 1 = 2 ^ a) (hb : 1 < (3 : ℕ) ^ b) :
    (3 : ℕ) ^ b = 3 := by
  have ha_lt : a < 3 := by
    by_contra! ha_ge
    have hmod : (3 : ZMod 8) ^ b + 1 = 0 := by
      rw [← two_pow_mod_eight ha_ge]
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
        congrArg (fun n : ℕ => (n : ZMod 8)) h
    rcases three_pow_residues b with ⟨hr, _⟩ | hr
    · exact (by decide : (1 : ZMod 8) + 1 ≠ 0) (by simpa only [hr] using hmod)
    · exact (by decide : (3 : ZMod 8) + 1 ≠ 0) (by simpa only [hr] using hmod)
  interval_cases a <;> norm_num at h <;> omega

end OMA.S_mo_413105

open OMA.S_mo_413105 in
theorem OMA.solution : type_of% @OMA.S_mo_413105.main := by
  refine ⟨?_, ?_, ?_⟩
  · ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn, h₂, h₃⟩
      obtain ⟨a, rfl⟩ := exists_pow_of_primeFactors (by omega) h₂
      obtain ⟨b, hb⟩ := exists_pow_of_primeFactors (by omega) h₃
      exact two_to_three hb hn
    · rintro (rfl | rfl)
      · exact ⟨by decide, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors⟩
      · exact ⟨by decide, Nat.primeFactors_prime_pow (k := 3) (by decide) Nat.prime_two,
          Nat.primeFactors_prime_pow (k := 2) (by decide) Nat.prime_three⟩
  · ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn, h₃, h₂⟩
      obtain ⟨b, rfl⟩ := exists_pow_of_primeFactors (by omega) h₃
      obtain ⟨a, ha⟩ := exists_pow_of_primeFactors (by omega) h₂
      exact three_to_two ha hn
    · rintro rfl
      exact ⟨by decide, Nat.prime_three.primeFactors,
        Nat.primeFactors_prime_pow (k := 2) (by decide) Nat.prime_two⟩
  · intro n hn
    simp only [Nat.mem_primeFactors_of_ne_zero (show n ≠ 0 by omega),
      Nat.mem_primeFactors_of_ne_zero (show n + 1 ≠ 0 by omega), Nat.prime_two, true_and]
    omega
