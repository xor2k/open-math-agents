import OMAReductions.R_Erdos564_erdos_564_R2_H2_R1_H2_R1
import Mathlib

/-! The reciprocal of the positive natural factor converts the clique-size bound to a real one. -/

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R1.H1
  rintro ⟨C, K, hC, h⟩
  have hCpos : (0 : ℝ) < C := by exact_mod_cast (Nat.succ_le_iff.mp hC)
  refine ⟨(C : ℝ)⁻¹, inv_pos.mpr hCpos, Filter.eventually_atTop.mpr ⟨K, ?_⟩⟩
  intro k hk m hthree
  obtain ⟨l, hl, hfour⟩ := h k hk m hthree
  refine ⟨l, (inv_mul_le_iff₀ hCpos).mpr ?_, hfour⟩
  exact_mod_cast hl
