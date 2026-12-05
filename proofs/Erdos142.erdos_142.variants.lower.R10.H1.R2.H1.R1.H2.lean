import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R1
import Mathlib

open OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R1.H2 := by
  intro x
  by_cases hx : x = 0
  · subst x
    norm_num [Nat.log2_zero, Real.log_zero, Real.log_one]
  rw [Nat.cast_add, Nat.cast_one]
  have hxpos : 0 < (x : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero hx)
  have hnextpos : 0 < (x : ℝ) + 1 := by positivity
  have hpowpos : 0 < (2 : ℝ) ^ x.log2 := by positivity
  have hlower : (2 : ℝ) ^ x.log2 ≤ (x : ℝ) := by
    exact_mod_cast (Nat.log2_self_le hx)
  have hupper : (x : ℝ) + 1 ≤ (2 : ℝ) ^ (x.log2 + 1) := by
    have h : x + 1 ≤ 2 ^ (x.log2 + 1) :=
      Nat.succ_le_of_lt Nat.lt_log2_self
    exact_mod_cast h
  let a : ℝ := Real.log (x : ℝ)
  let b : ℝ := Real.log ((x : ℝ) + 1)
  let bound : ℝ := (x.log2 : ℝ) + 1
  change b ^ 3 - a ^ 3 ≤ 10 * bound ^ 2 / (2 : ℝ) ^ x.log2
  have ha : 0 ≤ a := Real.log_natCast_nonneg x
  have hab : a ≤ b := Real.log_le_log hxpos (by linarith)
  have hb : 0 ≤ b := ha.trans hab
  have hlogtwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hb_bound : b ≤ bound := by
    calc
      b ≤ Real.log ((2 : ℝ) ^ (x.log2 + 1)) :=
        Real.log_le_log hnextpos hupper
      _ = ((x.log2 : ℝ) + 1) * Real.log 2 := by
        rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
      _ ≤ ((x.log2 : ℝ) + 1) * 1 :=
        mul_le_mul_of_nonneg_left hlogtwo (by positivity)
      _ = bound := mul_one _
  have ha_bound : a ≤ bound := hab.trans hb_bound
  have hbound : 0 ≤ bound := hb.trans hb_bound
  have hdiff : b - a ≤ 1 / (2 : ℝ) ^ x.log2 := by
    change Real.log ((x : ℝ) + 1) - Real.log (x : ℝ) ≤
      1 / (2 : ℝ) ^ x.log2
    calc
      _ = Real.log (1 + 1 / (x : ℝ)) := by
        rw [← Real.log_div (ne_of_gt hnextpos) (ne_of_gt hxpos),
          add_div, div_self (ne_of_gt hxpos)]
      _ ≤ 1 / (x : ℝ) := by
        have hpos : 0 < 1 + 1 / (x : ℝ) := by positivity
        have h := Real.log_le_sub_one_of_pos hpos
        linarith only [h]
      _ ≤ 1 / (2 : ℝ) ^ x.log2 :=
        one_div_le_one_div_of_le hpowpos hlower
  have hsum : b ^ 2 + b * a + a ^ 2 ≤ 10 * bound ^ 2 := by
    have hbb := mul_le_mul hb_bound hb_bound hb hbound
    have hba := mul_le_mul hb_bound ha_bound ha hbound
    have haa := mul_le_mul ha_bound ha_bound ha hbound
    nlinarith only [hbb, hba, haa, sq_nonneg bound]
  have hsum_nonneg : 0 ≤ b ^ 2 + b * a + a ^ 2 :=
    add_nonneg (add_nonneg (sq_nonneg b) (mul_nonneg hb ha)) (sq_nonneg a)
  calc
    b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + b * a + a ^ 2) := by ring
    _ ≤ (1 / (2 : ℝ) ^ x.log2) * (10 * bound ^ 2) :=
      mul_le_mul hdiff hsum hsum_nonneg (by positivity)
    _ = 10 * bound ^ 2 / (2 : ℝ) ^ x.log2 := by
      simp only [div_eq_mul_inv, one_mul, mul_comm]
