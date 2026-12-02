import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H3_R3
import Mathlib

/-! A prime power has at most one proper unitary divisor. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H3_R3.H3 := by
  rintro n hn p k hp rfl
  have hsum := hn.1
  by_cases hk : k = 0
  · subst k
    simp [Erdos1052.properUnitaryDivisors] at hsum
  have hpow : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk
  have hdivisors : Erdos1052.properUnitaryDivisors (p ^ k) = {1} := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hlt⟩, hdvd, hcop⟩
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      by_cases hj0 : j = 0
      · simp [hj0]
      have hjk : j < k := lt_of_le_of_ne hj (by rintro rfl; exact (lt_irrefl _) hlt)
      have hquot : p ^ k / p ^ j = p ^ (k - j) := by
        calc
          p ^ k / p ^ j = (p ^ j * p ^ (k - j)) / p ^ j := by
            rw [← pow_add, Nat.add_sub_of_le hj]
          _ = p ^ (k - j) := Nat.mul_div_cancel_left _ (pow_pos hp.pos _)
      rw [hquot, Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hj0),
        Nat.coprime_pow_right_iff (Nat.sub_pos_of_lt hjk)] at hcop
      exact False.elim (hp.ne_one (by simpa [Nat.Coprime] using hcop))
    · rintro rfl
      simp [hpow]
  rw [hdivisors, Finset.sum_singleton] at hsum
  exact hpow.ne hsum
