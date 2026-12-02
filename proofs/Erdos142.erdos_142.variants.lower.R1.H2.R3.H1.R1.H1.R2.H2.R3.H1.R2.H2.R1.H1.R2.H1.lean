import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R2
import Mathlib

/-! The density penalty is at least four, which bounds the ambient length below
and absorbs the logarithmic loss from division by three. -/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R2.H1 := by
  intro N s C B hC hB hs hsN hlog
  have hs_pos : 0 < (s : ℝ) := by exact_mod_cast hs
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hs.trans_le hsN
  have hratio : 1 ≤ (N : ℝ) / (s : ℝ) :=
    (one_le_div hs_pos).2 (by exact_mod_cast hsN)
  have hbase : 2 ≤ 2 + Real.log ((N : ℝ) / (s : ℝ)) :=
    le_add_of_nonneg_right (Real.log_nonneg hratio)
  have hpow : 2 ≤ (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B :=
    hbase.trans (le_self_pow₀ (by linarith) hB.ne')
  have hpenalty : 4 ≤ C * (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B := by
    calc
      4 = (2 : ℝ) * 2 := by norm_num
      _ ≤ C * (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B :=
        mul_le_mul hC hpow (by norm_num) (by linarith)
  have hexp : (48 : ℝ) ≤ Real.exp 4 := by
    have he : (8 : ℝ) / 3 ≤ Real.exp 1 := by
      linarith [Real.exp_one_gt_d9]
    calc
      (48 : ℝ) ≤ (8 / 3) ^ (4 : ℕ) := by norm_num
      _ ≤ Real.exp 1 ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) he 4
      _ = Real.exp 4 := by
        norm_num [← Real.exp_nat_mul]
  have hN48 : 48 ≤ N := by
    exact_mod_cast hexp.trans ((Real.le_log_iff_exp_le hN_pos).mp (hpenalty.trans hlog))
  refine ⟨hN48, ?_⟩
  have hquot_pos : 0 < ((N / 3 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < N / 3 by omega)
  have hquot : (N : ℝ) ≤ 4 * ((N / 3 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ 4 * (N / 3) by omega)
  have hlog_four := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  have hlog_quot := Real.log_le_log hN_pos hquot
  rw [Real.log_mul (by norm_num) hquot_pos.ne'] at hlog_quot
  linarith
