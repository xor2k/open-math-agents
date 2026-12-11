import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro n p j hp
  have hm : 0 < p ^ j := pow_pos hp j
  have h1 : n < p ^ j * (n / p ^ j + 1) := Nat.lt_mul_div_succ n hm
  have h2 : 2 * n < p ^ j * (2 * (n / p ^ j) + 2) := by nlinarith
  have h3 : 2 * n / p ^ j < 2 * (n / p ^ j) + 2 := Nat.div_lt_of_lt_mul h2
  omega
