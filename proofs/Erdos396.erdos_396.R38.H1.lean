import OMAReductions.R_Erdos396_erdos_396_R38
import Mathlib

/-! A carry-free block boundary lets Kummer's carry count split into two sums. -/

open Finset Nat

-- adapted from `OMA.solution` in Erdos396.erdos_396.R3.H1.lean
private lemma centralBinom_carry_sum {p n b : ℕ} (hp : p.Prime)
    (hb : 2 * n < p ^ b) :
    n.centralBinom.factorization p =
      ∑ i ∈ range b, if p ^ (i + 1) ≤ 2 * (n % p ^ (i + 1)) then 1 else 0 := by
  have hlog : Nat.log p (n + n) < b + 1 := by
    apply Nat.log_lt_of_lt_pow' (by omega)
    rw [← two_mul]
    exact hb.trans_le (Nat.pow_le_pow_right hp.pos (by omega))
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog,
    Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_Ico_eq_sum_range]
  simp [two_mul, Nat.add_comm]

private lemma centralBinom_block_split (p r q t : ℕ) (hp : p.Prime)
    (ht : 2 * t < p ^ r) :
    (p ^ r * q + t).centralBinom.factorization p =
      q.centralBinom.factorization p + t.centralBinom.factorization p := by
  let b := Nat.log p (2 * q) + 1
  have hq : 2 * q < p ^ b := Nat.lt_pow_succ_log_self hp.one_lt _
  have hn : 2 * (p ^ r * q + t) < p ^ (r + b) := by
    rw [pow_add, show 2 * (p ^ r * q + t) = p ^ r * (2 * q) + 2 * t by ring]
    calc
      p ^ r * (2 * q) + 2 * t < p ^ r * (2 * q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ p ^ r * p ^ b := Nat.mul_le_mul_left _ hq
  rw [centralBinom_carry_sum hp hn, centralBinom_carry_sum hp hq, centralBinom_carry_sum hp ht,
    Finset.sum_range_add]
  refine Eq.trans ?_ (Nat.add_comm _ _)
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hd : p ^ (i + 1) ∣ p ^ r * q :=
      (pow_dvd_pow p (by simpa using Finset.mem_range.mp hi)).trans (dvd_mul_right _ _)
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod]
  · apply Finset.sum_congr rfl
    intro i _
    have ht' : t < p ^ r := by omega
    -- adapted from `OMA.E396R6H1.upper_le` in Erdos396.erdos_396.R6.H1.lean
    have hmod : (p ^ r * q + t) % p ^ (r + i + 1) = t + p ^ r * (q % p ^ (i + 1)) := by
      rw [show r + i + 1 = r + (i + 1) by omega, pow_add, Nat.mod_mul,
        Nat.add_comm (p ^ r * q) t, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht',
        Nat.add_mul_div_left _ _ (pow_pos hp.pos r), Nat.div_eq_of_lt ht', Nat.zero_add]
    have hcarry : p ^ (r + i + 1) ≤ 2 * ((p ^ r * q + t) % p ^ (r + i + 1)) ↔
        p ^ (i + 1) ≤ 2 * (q % p ^ (i + 1)) := by
      rw [hmod, show r + i + 1 = r + (i + 1) by omega, pow_add,
        show 2 * (t + p ^ r * (q % p ^ (i + 1))) =
          p ^ r * (2 * (q % p ^ (i + 1))) + 2 * t by ring]
      constructor
      · contrapose!
        intro h
        calc
          p ^ r * (2 * (q % p ^ (i + 1))) + 2 * t
              < p ^ r * (2 * (q % p ^ (i + 1)) + 1) := by
                rw [Nat.mul_add, Nat.mul_one]
                omega
          _ ≤ p ^ r * p ^ (i + 1) := Nat.mul_le_mul_left _ h
      · intro h
        exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)
    simp only [hcarry]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R38.H1 := by
  refine ⟨centralBinom_block_split, ?_, ?_⟩
  · intro p r q hp
    simpa using centralBinom_block_split p r q 0 hp (by simpa using pow_pos hp.pos r)
  · intro k n hkn h
    -- adapted from `OMA.solution` in Erdos396.erdos_396.R3.H1.lean
    apply (Nat.factorization_prime_le_iff_dvd
      (Nat.descFactorial_pos.mpr (by omega)).ne' (Nat.centralBinom_ne_zero n)).mp
    intro p hp
    by_cases hd : p ∣ n.descFactorial (k + 1)
    · rcases h p hp hd with ⟨r, hr, hval⟩ | hval
      · have hsplit := centralBinom_block_split p r (n / p ^ r) (n % p ^ r) hp hr
        rw [Nat.div_add_mod] at hsplit
        exact hval.trans (hsplit.symm ▸ Nat.le_add_left _ _)
      · exact hval
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
