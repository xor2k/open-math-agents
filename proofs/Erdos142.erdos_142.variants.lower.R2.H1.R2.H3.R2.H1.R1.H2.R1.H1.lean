import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1_H2_R1.H1 := by
  intro C
  have h : Filter.Tendsto (fun p : ℕ => Real.log (p : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (max C 1)] with p hp
  have hC : C ≤ Real.log p := (le_max_left _ _).trans hp
  have h1 : 1 ≤ Real.log p := (le_max_right _ _).trans hp
  have hL : 0 < Real.log p := by linarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have e : (p : ℝ) / Real.log p ^ 5 = (p : ℝ) * Real.log p / Real.log p ^ 6 := by
    field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith
