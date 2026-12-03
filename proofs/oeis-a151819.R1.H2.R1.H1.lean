import OMAReductions.R_oeis_a151819_R1_H2_R1
import Mathlib

open Finset in
/-- In the Erdős bound for the central binomial coefficient, the primes up to
`(2 * n).sqrt` start at `2`, leaving room for the possible extra factor `n + 1`. -/
private lemma centralBinom_le_of_gap (n : ℕ) (hn : 2 < n)
    (hgap : ∀ q : ℕ, q.Prime → n + 1 < q → 2 * n < q) :
    n.centralBinom ≤ (2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3) := by
  let factors := insert (n + 1) (Nat.primesLE (2 * n / 3))
  let contribution (q : ℕ) := q ^ n.centralBinom.factorization q
  let small (q : ℕ) : Prop := q ≤ (2 * n).sqrt ∨ q = n + 1
  have hprod : (∏ q ∈ factors, contribution q) = n.centralBinom := by
    refine (prod_subset ?_ ?_).trans n.prod_pow_factorization_centralBinom
    · intro q hq
      apply mem_range.mpr
      rcases mem_insert.mp hq with rfl | hq
      · omega
      · have := (Nat.mem_primesLE.mp hq).1
        omega
    · intro q hq hnot
      simp only [factors, mem_insert, Nat.mem_primesLE, not_or] at hnot
      by_cases hqPrime : q.Prime
      · have hqRange := mem_range.mp hq
        have hqn : q ≤ n := by
          by_contra! hgt
          have := hgap q hqPrime (by omega)
          omega
        have hqCutoff : 2 * n < 3 * q := by
          have hnotSmall : ¬ q ≤ 2 * n / 3 := fun hle => hnot.2 ⟨hle, hqPrime⟩
          omega
        simp [contribution,
          Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hqn hqCutoff]
      · simp [contribution, Nat.factorization_eq_zero_of_not_prime _ hqPrime]
  rw [← hprod, ← prod_filter_mul_prod_filter_not factors small]
  apply mul_le_mul'
  · have hsubset : factors.filter small ⊆ insert (n + 1) (Icc 2 (2 * n).sqrt) := by
      intro q hq
      obtain ⟨hq, hsmall⟩ := mem_filter.mp hq
      by_cases hendpoint : q = n + 1
      · exact mem_insert.mpr (Or.inl hendpoint)
      have hprime := (Nat.mem_primesLE.mp ((mem_insert.mp hq).resolve_left hendpoint)).2
      exact mem_insert_of_mem (mem_Icc.mpr ⟨hprime.two_le, hsmall.resolve_right hendpoint⟩)
    have hcard := (card_le_card hsubset).trans (card_insert_le _ _)
    rw [Nat.card_Icc] at hcard
    have hpos : 0 < (2 * n).sqrt := Nat.sqrt_pos.mpr (by omega)
    calc
      (∏ q ∈ factors.filter small, contribution q) ≤ ∏ _q ∈ factors.filter small, 2 * n :=
        prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le (by omega)
      _ ≤ (2 * n) ^ (2 * n).sqrt := by
        rw [prod_const]
        exact Nat.pow_le_pow_right (by omega) (by omega)
  · calc
      (∏ q ∈ factors.filter (fun q => ¬ small q), contribution q)
          ≤ ∏ q ∈ factors.filter (fun q => ¬ small q), q := by
        apply prod_le_prod'
        intro q hq
        have hlarge : (2 * n).sqrt < q :=
          lt_of_not_ge fun hle => (mem_filter.mp hq).2 (Or.inl hle)
        have hpow := Nat.factorization_choose_le_one (k := n) (Nat.sqrt_lt'.mp hlarge)
        simpa only [contribution, Nat.centralBinom_eq_two_mul_choose, pow_one] using
          Nat.pow_le_pow_right (by omega : 0 < q) hpow
      _ ≤ primorial (2 * n / 3) := by
        rw [primorial_eq_prod_primesLE]
        refine prod_le_prod_of_subset_of_one_le' ?_ (fun _ hq _ => (Nat.mem_primesLE.mp hq).2.one_le)
        intro q hq
        obtain ⟨hmem, hnsmall⟩ := mem_filter.mp hq
        exact (mem_insert.mp hmem).resolve_left fun heq => hnsmall (Or.inr heq)
      _ ≤ 4 ^ (2 * n / 3) := primorial_le_four_pow _

theorem OMA.solution : OMA.R_oeis_a151819_R1_H2_R1.H1 := by
  intro p _ hp5
  by_cases hlarge : 513 ≤ p
  · let n := p - 1
    have hn : 512 ≤ n := by omega
    by_contra! hgap
    have hupper := centralBinom_le_of_gap n (by omega) (by
      intro q hq hqn
      have h := hgap q hq (by omega)
      omega)
    have hlower := Nat.four_pow_lt_mul_centralBinom n (by omega)
    exact hlower.not_ge ((Nat.mul_le_mul_left n hupper).trans (by
      simpa only [mul_assoc] using bertrand_main_inequality hn))
  · by_cases h7 : p < 7
    · exact ⟨7, by norm_num, h7, by omega⟩
    by_cases h11 : p < 11
    · exact ⟨11, by norm_num, h11, by omega⟩
    by_cases h19 : p < 19
    · exact ⟨19, by norm_num, h19, by omega⟩
    by_cases h31 : p < 31
    · exact ⟨31, by norm_num, h31, by omega⟩
    by_cases h59 : p < 59
    · exact ⟨59, by norm_num, h59, by omega⟩
    by_cases h113 : p < 113
    · exact ⟨113, by norm_num, h113, by omega⟩
    by_cases h223 : p < 223
    · exact ⟨223, by norm_num, h223, by omega⟩
    by_cases h443 : p < 443
    · exact ⟨443, by norm_num, h443, by omega⟩
    exact ⟨521, by norm_num, by omega, by omega⟩
