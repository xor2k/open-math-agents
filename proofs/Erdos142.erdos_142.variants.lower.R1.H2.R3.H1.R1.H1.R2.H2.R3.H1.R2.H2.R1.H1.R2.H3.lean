import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R2
import Mathlib

/-! The density bound gives a positive gap from density one. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R2.H3 := by
  intro k N s hk hs hbound
  have hN : 0 < N := by
    by_contra! h
    have hzero : N = 0 := by omega
    rw [hzero, Nat.mul_zero] at hbound
    exact (not_le_of_gt (by positivity : 0 < 2 * k * s)) hbound
  have hk_real : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hN_real : 0 < (N : ℝ) := by exact_mod_cast hN
  have hs_real : 0 < (s : ℝ) := by exact_mod_cast hs
  have hfactor : 0 < 2 * (k : ℝ) := by positivity
  have hsub : 1 ≤ 2 * k := by omega
  have hbound_real : 2 * (k : ℝ) * (s : ℝ) ≤ (2 * (k : ℝ) - 1) * (N : ℝ) := by
    exact_mod_cast hbound
  have hdensity : (s : ℝ) / (N : ℝ) ≤ 1 - 1 / (2 * (k : ℝ)) := by
    calc
      (s : ℝ) / (N : ℝ) ≤ (2 * (k : ℝ) - 1) / (2 * (k : ℝ)) :=
        (div_le_div_iff₀ hN_real hfactor).2 (by simpa [mul_comm] using hbound_real)
      _ = 1 - 1 / (2 * (k : ℝ)) := by rw [sub_div, div_self hfactor.ne']
  have hgap : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 - (s : ℝ) / (N : ℝ) := by
    linarith only [hdensity]
  have hlt : (s : ℝ) < (N : ℝ) := (div_lt_one hN_real).mp <|
    hdensity.trans_lt (sub_lt_self _ (one_div_pos.mpr hfactor))
  exact ⟨by exact_mod_cast hlt, hgap, Real.log_pos ((one_lt_div hs_real).2 hlt)⟩
