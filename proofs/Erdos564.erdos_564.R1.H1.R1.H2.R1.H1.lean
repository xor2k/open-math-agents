import OMAReductions.R_Erdos564_erdos_564_R1_H1_R1_H2_R1
import Mathlib

/-! The natural-number Ramsey bound gives a positive real constant by reciprocation. -/

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R1.H1
  rintro ⟨D, K, hD, hRamsey⟩
  have hDpos : 0 < (D : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hD)
  refine ⟨1 / (D : ℝ), one_div_pos.mpr hDpos, Filter.eventually_atTop.mpr ⟨K, ?_⟩⟩
  intro k hk m hThree
  obtain ⟨r, hr, hFour⟩ := hRamsey k hk m hThree
  refine ⟨r, ?_, hFour⟩
  have hrReal : (k : ℝ) ≤ (D : ℝ) * (r : ℝ) := by exact_mod_cast hr
  rw [one_div_mul_eq_div]
  exact (div_le_iff₀' hDpos).mpr hrReal
