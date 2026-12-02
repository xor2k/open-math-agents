import OMAReductions.R_Erdos396_erdos_396_R43
import Mathlib

/-!
# Small digits and carries in the central binomial coefficient

The small-digit hypothesis excludes carries through the first `L` places, leaving at most
`Nat.log p (2 * n) - L` places that can contribute to the valuation.
The comparison of carry-set cardinalities uses the method of
`proofs/Erdos396.erdos_396.R33.H1.lean`.
-/

private theorem doubled_mod_pow_lt {p n L : ℕ}
    (hdigits : ∀ m < L, 2 * ((n / p ^ m) % p) < p) {j : ℕ} (hj : j ≤ L) :
    2 * (n % p ^ j) < p ^ j := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    have hjL : j < L := hj
    have hlower := ih hjL.le
    have hdigit := hdigits j hjL
    calc
      2 * (n % p ^ (j + 1)) = 2 * (n % p ^ j) + p ^ j * (2 * ((n / p ^ j) % p)) := by
        rw [Nat.mod_pow_succ, Nat.mul_add, Nat.mul_left_comm 2 (p ^ j)]
      _ < p ^ j + p ^ j * (2 * ((n / p ^ j) % p)) := Nat.add_lt_add_right hlower _
      _ = p ^ j * (2 * ((n / p ^ j) % p) + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ p ^ (j + 1) := by
        rw [Nat.pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hdigit)

private theorem factorization_centralBinom_le_log_sub {p n L : ℕ} (hp : p.Prime)
    (hdigits : ∀ m < L, 2 * ((n / p ^ m) % p) < p) :
    n.centralBinom.factorization p ≤ Nat.log p (2 * n) - L := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
  have hsubset : (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
      (fun j => p ^ j ≤ n % p ^ j + n % p ^ j) ⊆
      Finset.Ico (L + 1) (Nat.log p (n + n) + 1) := by
    intro j hj
    obtain ⟨hjRange, hjCarry⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_Ico.mpr ⟨?_, (Finset.mem_Ico.mp hjRange).2⟩
    apply Nat.succ_le_of_lt
    exact lt_of_not_ge fun hjL => by
      have hsmall := doubled_mod_pow_lt hdigits hjL
      rw [two_mul] at hsmall
      exact (not_le_of_gt hsmall) hjCarry
  exact (Finset.card_le_card hsubset).trans_eq (by simp)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R43.H1 := by
  constructor
  · intro p n L hp hdigits
    have hfactor := factorization_centralBinom_le_log_sub hp hdigits
    refine ⟨?_, hfactor, ?_⟩
    · intro j hj
      exact doubled_mod_pow_lt hdigits (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)
    · intro hscale hpdvd
      have hlog : Nat.log p (2 * n) ≤ L := by
        by_cases hn : 2 * n = 0
        · simp [hn]
        · exact (Nat.log_lt_of_lt_pow hn hscale).le
      have hpos := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero n) hpdvd
      omega
  · intro k n hkn
    constructor
    · intro hdvd
      refine ⟨?_, hdvd⟩
      intro p L hp hpdvd hdigits
      have hdesc : n.descFactorial (k + 1) ≠ 0 :=
        (Nat.descFactorial_pos.mpr (Nat.succ_le_of_lt hkn)).ne'
      have hfactor := Nat.factorization_le_factorization_of_dvd_right
        (a := p) hdvd hdesc (Nat.centralBinom_ne_zero n)
      have hpos := hp.factorization_pos_of_dvd hdesc hpdvd
      have hbound := factorization_centralBinom_le_log_sub hp hdigits
      exact Nat.pow_le_of_le_log (by omega) (by omega)
    · exact And.right
