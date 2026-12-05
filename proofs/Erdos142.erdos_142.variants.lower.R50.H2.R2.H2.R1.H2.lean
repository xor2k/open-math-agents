import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1
open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1.H2 := by
  intro C c e hC hc he m
  have hlim :
      Tendsto (fun x : ℝ => (x ^ e) ^ ((m : ℝ) / e) * Real.exp (-c * x ^ e))
        atTop (nhds 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m : ℝ) / e) c hc).comp
      (tendsto_rpow_atTop he)
  have hbound :
      ∀ᶠ x : ℝ in atTop,
        (x ^ e) ^ ((m : ℝ) / e) * Real.exp (-c * x ^ e) < 1 / C :=
    hlim.eventually (Iio_mem_nhds (div_pos zero_lt_one hC))
  filter_upwards [eventually_ge_atTop (0 : ℝ), hbound] with x hx hsmall
  rw [← Real.rpow_mul hx, mul_comm e, div_mul_cancel₀ _ he.ne', Real.rpow_natCast] at hsmall
  calc
    x ^ m * (C * Real.exp (-c * x ^ e)) =
        (x ^ m * Real.exp (-c * x ^ e)) * C := by ac_rfl
    _ < 1 := (lt_div_iff₀ hC).mp hsmall
