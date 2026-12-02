import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H1_R3
import Mathlib

/-! A prime power has no proper unitary divisor greater than one. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H1_R3.H3 := by
  intro n hn p k hp hpow
  subst n
  rcases k with _ | k
  · simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  · have hlt : 1 < p ^ (k + 1) := Nat.one_lt_pow (Nat.succ_ne_zero k) hp.one_lt
    have hdivisors : Erdos1052.properUnitaryDivisors (p ^ (k + 1)) = {1} := by
      ext d
      simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨-, hdlt⟩, hdvd, hcop⟩
        obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
        by_cases hjzero : j = 0
        · simp [hjzero]
        · have hjlt := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hdlt
          rw [Nat.pow_div hj hp.pos, Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hjzero),
            Nat.coprime_pow_right_iff (Nat.sub_pos_of_lt hjlt), Nat.coprime_self] at hcop
          exact (hp.ne_one hcop).elim
      · rintro rfl
        simp [hlt]
    have hsum := hn.1
    rw [hdivisors, Finset.sum_singleton] at hsum
    exact (ne_of_lt hlt) hsum
