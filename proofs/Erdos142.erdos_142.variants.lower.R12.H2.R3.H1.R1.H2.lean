import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1
import Mathlib

open OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1.H2 := by
  unfold H2
  refine ⟨3, by norm_num, ?_⟩
  intro j n hj hn
  have hpow : 0 < (2 : ℝ) ^ j := by positivity
  have hleft : (2 : ℝ) ^ j ≤ (n : ℝ) := by exact_mod_cast hj
  have hn_pos : 0 < (n : ℝ) := hpow.trans_le hleft
  have hnext_nat : n + 1 ≤ 2 ^ (j + 1) := Nat.succ_le_of_lt hn
  have hnext : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by
    exact_mod_cast hnext_nat
  have hnext_pos : 0 < (n : ℝ) + 1 := by positivity
  rw [Nat.cast_add, Nat.cast_one]
  let a := Real.log (n : ℝ)
  let b := Real.log ((n : ℝ) + 1)
  let m : ℝ := (j : ℝ) + 1
  change b ^ 3 - a ^ 3 ≤ 3 * (m ^ 2 / (2 : ℝ) ^ j)
  have ha : 0 ≤ a := Real.log_natCast_nonneg n
  have hab : a ≤ b :=
    Real.log_le_log hn_pos (le_add_of_nonneg_right (by norm_num))
  have hb : 0 ≤ b := ha.trans hab
  have hm : 0 ≤ m := by
    dsimp [m]
    positivity
  have hlog_two : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      (Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num))
  have hbm : b ≤ m := calc
    b ≤ Real.log ((2 : ℝ) ^ (j + 1)) := Real.log_le_log hnext_pos hnext
    _ = m * Real.log 2 := by simp only [Real.log_pow, Nat.cast_add, Nat.cast_one, m]
    _ ≤ m := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog_two hm
  have ham : a ≤ m := hab.trans hbm
  have hratio : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
    rw [add_div, div_self hn_pos.ne']
  have hfrac : 0 ≤ (1 : ℝ) / (n : ℝ) := div_nonneg (by norm_num) hn_pos.le
  have hgap : b - a ≤ 1 / (2 : ℝ) ^ j := calc
    b - a = Real.log (((n : ℝ) + 1) / (n : ℝ)) :=
      (Real.log_div hnext_pos.ne' hn_pos.ne').symm
    _ = Real.log (1 + 1 / (n : ℝ)) := by rw [hratio]
    _ ≤ 1 / (n : ℝ) := by
      have hpos : 0 < 1 + 1 / (n : ℝ) := by linarith only [hfrac]
      have hlog := Real.log_le_sub_one_of_pos hpos
      linarith only [hlog]
    _ ≤ 1 / (2 : ℝ) ^ j := div_le_div_of_nonneg_left (by norm_num) hpow hleft
  have hfactor : b ^ 2 + b * a + a ^ 2 ≤ 3 * m ^ 2 := by
    have hbb := mul_le_mul hbm hbm hb hm
    have hba := mul_le_mul hbm ham ha hm
    have haa := mul_le_mul ham ham ha hm
    nlinarith only [hbb, hba, haa]
  have hfactor_nonneg : 0 ≤ b ^ 2 + b * a + a ^ 2 :=
    add_nonneg (add_nonneg (sq_nonneg b) (mul_nonneg hb ha)) (sq_nonneg a)
  calc
    b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + b * a + a ^ 2) := by ring
    _ ≤ (1 / (2 : ℝ) ^ j) * (3 * m ^ 2) :=
      mul_le_mul hgap hfactor hfactor_nonneg (div_nonneg (by norm_num) hpow.le)
    _ = 3 * (m ^ 2 / (2 : ℝ) ^ j) := by ring
