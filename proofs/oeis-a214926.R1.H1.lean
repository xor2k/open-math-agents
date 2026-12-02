import OMAReductions.R_oeis_a214926_R1
import Mathlib

/-! The number of primes in `(n, 2n]` tends to infinity.

Erdős' argument with the central binomial coefficient: the primes `p ≤ √(2n)` contribute at
most `2n` each, the primes in `(√(2n), 2n/3]` contribute at most `4^(2n/3)` in total, the primes
in `(2n/3, n]` do not divide it, and each prime in `(n, 2n]` contributes at most `2n`.  Hence
`4^n < n * C(2n, n) ≤ (2n)^(√(2n)) * 4^(2n/3) * (2n)^c` if `c` primes lie in `(n, 2n]`, and for
`c < k` this contradicts a size estimate once `n` is large. -/

namespace PrimesInHalf

open Nat Finset

/-- Upper bound for the central binomial coefficient in terms of the number of primes in `(n, 2n]`. -/
lemma centralBinom_le (n : ℕ) (hn : 2 < n) :
    centralBinom n ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ (((Finset.Ioc n (2 * n)).filter Nat.Prime).card) := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2 * n := by omega
  set f : ℕ → ℕ := fun x => x ^ n.centralBinom.factorization x with hf
  set S := (Finset.Ioc n (2 * n)).filter Nat.Prime with hS
  have hsplit : centralBinom n =
      (∏ p ∈ (range (2 * n + 1)).filter (· ≤ 2 * n / 3), f p) *
      ∏ p ∈ (range (2 * n + 1)).filter (fun p => ¬ p ≤ 2 * n / 3), f p := by
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (prod_pow_factorization_centralBinom n).symm
  -- the small part
  have hsmall : ∏ p ∈ (range (2 * n + 1)).filter (· ≤ 2 * n / 3), f p ≤
      (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    have hsub : (range (2 * n + 1)).filter (· ≤ 2 * n / 3) = range (2 * n / 3 + 1) := by
      ext x
      simp only [mem_filter, mem_range]
      omega
    rw [hsub]
    let S' := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
    have : ∏ x ∈ S', f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
    rw [← this, ← Finset.prod_filter_mul_prod_filter_not S' (· ≤ sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by
        rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  -- the large part
  have hlarge : ∏ p ∈ (range (2 * n + 1)).filter (fun p => ¬ p ≤ 2 * n / 3), f p ≤
      (2 * n) ^ S.card := by
    have hsub : S ⊆ (range (2 * n + 1)).filter (fun p => ¬ p ≤ 2 * n / 3) := by
      intro p hp
      simp only [hS, mem_filter, mem_Ioc] at hp
      simp only [mem_filter, mem_range]
      omega
    have hone : ∀ p ∈ (range (2 * n + 1)).filter (fun p => ¬ p ≤ 2 * n / 3), p ∉ S → f p = 1 := by
      intro p hp hpS
      simp only [mem_filter, mem_range] at hp
      by_cases hpp : p.Prime
      · have hpn : p ≤ n := by
          by_contra hlt
          exact hpS (by simp only [hS, mem_filter, mem_Ioc]; exact ⟨⟨by omega, by omega⟩, hpp⟩)
        have := factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn (by omega)
        simp [hf, this]
      · simp [hf, factorization_eq_zero_of_not_prime _ hpp]
    rw [← Finset.prod_subset hsub (fun p hp hpS => hone p hp hpS)]
    calc ∏ p ∈ S, f p ≤ ∏ p ∈ S, (2 * n) :=
          Finset.prod_le_prod' fun p _ => pow_factorization_choose_le (mul_pos two_pos n_pos)
      _ = (2 * n) ^ S.card := by rw [Finset.prod_const]
  rw [hsplit]
  exact Nat.mul_le_mul hsmall hlarge

lemma card_eq (n : ℕ) :
    ((Finset.Ioc n (2 * n)).filter Nat.Prime).card = Nat.primeCounting (2 * n) - Nat.primeCounting n := by
  rw [← primesLE_card_eq_primeCounting, ← primesLE_card_eq_primeCounting]
  have hsub : primesLE n ⊆ primesLE (2 * n) := primesLE_mono (by omega)
  rw [← Finset.card_sdiff_of_subset hsub]
  congr 1
  ext p
  simp only [mem_filter, mem_Ioc, mem_sdiff, mem_primesLE]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h2, h3⟩, fun h => by omega⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by by_contra h; exact h3 ⟨by omega, h2⟩, h1⟩, h2⟩

lemma four_pow_le_two_pow (q : ℕ) (hq : 16 ≤ q) : q ^ 4 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    rw [pow_succ 2 q]
    have : (q + 1) ^ 4 ≤ 2 * q ^ 4 := by
      have a1 : 16 * q ≤ q * q := Nat.mul_le_mul_right q hq
      have a2 : 16 * (q * q) ≤ q * (q * q) := Nat.mul_le_mul_right _ hq
      have a3 : 16 * (q * (q * q)) ≤ q * (q * (q * q)) := Nat.mul_le_mul_right _ hq
      ring_nf at a1 a2 a3 ⊢
      omega
    omega

lemma exists_log_bound (n : ℕ) (hn : 16384 ≤ n) :
    ∃ q : ℕ, 2 * n < 2 ^ q ∧ q ^ 4 ≤ 4 * n := by
  refine ⟨Nat.log 2 (2 * n) + 1, Nat.lt_pow_succ_log_self (by norm_num) _, ?_⟩
  set q := Nat.log 2 (2 * n) + 1 with hq
  have h2 : 2 ^ q ≤ 4 * n := by
    have := Nat.pow_log_le_self 2 (show 2 * n ≠ 0 by omega)
    rw [hq, pow_succ]; omega
  by_cases h16 : 16 ≤ q
  · exact (four_pow_le_two_pow q h16).trans h2
  · have : q ^ 4 ≤ 15 ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega

/-- For large `n` there are at least `k` primes in `(n, 2n]`. -/
lemma many_primes (k : ℕ) (n : ℕ) (hn : 100000 * (k + 1) ^ 4 ≤ n) :
    k ≤ Nat.primeCounting (2 * n) - Nat.primeCounting n := by
  rw [← card_eq]
  by_contra hlt
  push_neg at hlt
  have hk1 : 1 ≤ k := by omega
  have hk4 : 1 ≤ (k + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hnbig : 100000 ≤ n := by nlinarith
  have hcb := centralBinom_le n (by omega)
  have h4 := Nat.four_pow_lt_mul_centralBinom n (by omega)
  obtain ⟨q, hq1, hq2⟩ := exists_log_bound n (by omega)
  set s := sqrt (2 * n) with hs
  set c := ((Finset.Ioc n (2 * n)).filter Nat.Prime).card with hc
  have hs2 : s * s ≤ 2 * n := Nat.sqrt_le (2 * n)
  -- 6 q s ≤ n
  have h6s : 6 * (q * s) ≤ n := by
    by_contra hcon
    push_neg at hcon
    have h1 : n ^ 4 < (6 * (q * s)) ^ 4 := Nat.pow_lt_pow_left hcon (by norm_num)
    have h2 : (6 * (q * s)) ^ 4 ≤ 1296 * (4 * n) * (2 * n) ^ 2 := by
      calc (6 * (q * s)) ^ 4 = 1296 * q ^ 4 * (s * s) ^ 2 := by ring
        _ ≤ 1296 * (4 * n) * (2 * n) ^ 2 := by gcongr
    have h3 : 1296 * (4 * n) * (2 * n) ^ 2 ≤ n ^ 4 := by
      have : 1296 * (4 * n) * (2 * n) ^ 2 = 20736 * n * n ^ 2 := by ring
      rw [this]
      calc 20736 * n * n ^ 2 ≤ n * n * n ^ 2 := by gcongr; omega
        _ = n ^ 4 := by ring
    omega
  have h6k : 6 * (q * k) ≤ n := by
    by_contra hcon
    push_neg at hcon
    have h1 : n ^ 4 < (6 * (q * k)) ^ 4 := Nat.pow_lt_pow_left hcon (by norm_num)
    have h2 : (6 * (q * k)) ^ 4 ≤ 1296 * (4 * n) * k ^ 4 := by
      calc (6 * (q * k)) ^ 4 = 1296 * q ^ 4 * k ^ 4 := by ring
        _ ≤ 1296 * (4 * n) * k ^ 4 := by gcongr
    have h3 : 1296 * (4 * n) * k ^ 4 ≤ n ^ 4 := by
      have hk : 5184 * k ^ 4 ≤ n ^ 3 := by
        have : k ^ 4 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        have : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
        nlinarith
      calc 1296 * (4 * n) * k ^ 4 = n * (5184 * k ^ 4) := by ring
        _ ≤ n * n ^ 3 := by gcongr
        _ = n ^ 4 := by ring
    omega
  have hqk : q * (s + k) ≤ 2 * (n / 3) := by
    have : q * (s + k) = q * s + q * k := by ring
    omega
  -- assemble
  have hc' : c + 1 ≤ k := by omega
  have e1 : 4 ^ n < (2 * n) ^ (s + k) * 4 ^ (2 * n / 3) := by
    calc 4 ^ n < n * centralBinom n := h4
      _ ≤ n * ((2 * n) ^ s * 4 ^ (2 * n / 3) * (2 * n) ^ c) := Nat.mul_le_mul_left _ hcb
      _ = (n * (2 * n) ^ c) * (2 * n) ^ s * 4 ^ (2 * n / 3) := by ring
      _ ≤ (2 * n) ^ (c + 1) * (2 * n) ^ s * 4 ^ (2 * n / 3) := by
          gcongr
          rw [pow_succ, mul_comm ((2 * n) ^ c)]
          gcongr
          omega
      _ ≤ (2 * n) ^ k * (2 * n) ^ s * 4 ^ (2 * n / 3) := by
          gcongr
          omega
      _ = (2 * n) ^ (s + k) * 4 ^ (2 * n / 3) := by rw [← pow_add]; ring
  have e2 : (2 * n) ^ (s + k) ≤ 4 ^ (n / 3) := by
    have hpos : 0 < s + k := by omega
    calc (2 * n) ^ (s + k) ≤ (2 ^ q) ^ (s + k) := Nat.pow_le_pow_left hq1.le _
      _ = 2 ^ (q * (s + k)) := by rw [← pow_mul]
      _ ≤ 2 ^ (2 * (n / 3)) := Nat.pow_le_pow_right (by norm_num) hqk
      _ = 4 ^ (n / 3) := by rw [pow_mul]; norm_num
  have e3 : 4 ^ (n / 3) * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have : (2 * n) ^ (s + k) * 4 ^ (2 * n / 3) ≤ 4 ^ (n / 3) * 4 ^ (2 * n / 3) :=
    Nat.mul_le_mul_right _ e2
  omega

theorem main : OMA.R_oeis_a214926_R1.H1 := by
  intro k
  refine ⟨2 * (100000 * (k + 1) ^ 4), fun x hx => ?_⟩
  have h := many_primes k (x / 2) (by omega)
  have h1 : Nat.primeCounting (2 * (x / 2)) ≤ Nat.primeCounting x := Nat.monotone_primeCounting (by omega)
  omega

end PrimesInHalf

theorem OMA.solution : OMA.R_oeis_a214926_R1.H1 := PrimesInHalf.main
