import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R1
open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R1.H2 := by
  intro b C hb _hC
  have hpow : Tendsto (fun j : ℕ => (j : ℝ) ^ b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  have hratio : ∀ᶠ j : ℕ in atTop,
      C < Real.exp ((j : ℝ) ^ b) / (((j : ℝ) ^ b) ^ (2 / b)) :=
    ((tendsto_exp_div_rpow_atTop (2 / b)).comp hpow).eventually_gt_atTop C
  have hexponent : b * (2 / b) = 2 := by
    field_simp [ne_of_gt hb] <;> ring
  filter_upwards [hratio, eventually_gt_atTop (0 : ℕ)] with j hj hjpos
  have hsquare : ((j : ℝ) ^ b) ^ (2 / b) = (j : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg j), hexponent, Real.rpow_two]
  have hj' : C < Real.exp ((j : ℝ) ^ b) / (j : ℝ) ^ (2 : ℕ) := by
    simpa only [hsquare] using hj
  have hjpos' : 0 < (j : ℝ) := Nat.cast_pos.mpr hjpos
  exact (lt_div_iff₀ (pow_pos hjpos' 2)).mp hj'
