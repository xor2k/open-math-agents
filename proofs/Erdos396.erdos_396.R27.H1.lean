import OMAReductions.R_Erdos396_erdos_396_R27
import Mathlib

/-!
# Prime exclusion for the central binomial coefficient
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R27.H1 := by
  have middle_third (n p : ℕ) (hn : 3 ≤ n) (hp : p.Prime)
      (hlarge : 2 * n < 3 * p) (hpn : p ≤ n) :
      n.centralBinom.factorization p = 0 ∧ ¬ p ∣ n.centralBinom := by
    have hzero := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
      (by omega) hpn hlarge
    refine ⟨hzero, ?_⟩
    simp [hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne', hzero]
  have dvd_iff_mem (k n p : ℕ) (hkn : k < n) (hp : p.Prime) (hlarge : 2 * n < 3 * p) :
      p ∣ n.descFactorial (k + 1) ↔ p ∈ Finset.Icc (n - k) n := by
    -- As in `Erdos396.erdos_396.R16.H1`, prime divisibility of a descending factorial
    -- is tested on its factors.
    rw [Nat.descFactorial_eq_prod_range, Prime.dvd_finsetProd_iff hp.prime, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, hdiv⟩
      rw [Finset.mem_range] at hi
      have hle : p ≤ n - i := Nat.le_of_dvd (by omega) hdiv
      have heq : p = n - i :=
        Nat.eq_of_dvd_of_div_eq_one hdiv (Nat.div_eq_of_lt_le (by simpa using hle) (by omega))
      omega
    · rintro ⟨hl, hu⟩
      refine ⟨n - p, Finset.mem_range.mpr (by omega), ?_⟩
      simp [Nat.sub_sub_self hu]
  refine ⟨middle_third, dvd_iff_mem, ?_⟩
  intro k n hn hkn hshort hdvd m hm hp
  obtain ⟨hm_low, hm_high⟩ := Finset.mem_Icc.mp hm
  have hm_large : 2 * n < 3 * m := by omega
  have hm_dvd := (dvd_iff_mem k n m hkn hp hm_large).mpr hm
  exact (middle_third n m hn hp hm_large hm_high).2 (hm_dvd.trans hdvd)
