import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3_H2_R2.H3 := by
  intro n p L hp _ hdiv j hj
  rw [Finset.mem_Icc] at hj
  have hq_ge : 2 ≤ p ^ j := by
    calc 2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
  have hq_dvd : p ^ j ∣ n + 1 := dvd_trans (Nat.pow_dvd_pow p hj.2) hdiv
  obtain ⟨k, hk⟩ := hq_dvd
  rcases k with _ | k
  · simp at hk
  · have hn : n = (p ^ j - 1) + p ^ j * k := by
      rw [Nat.mul_succ] at hk
      omega
    rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
