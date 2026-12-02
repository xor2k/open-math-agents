import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3
import Mathlib

open Erdos142 Filter Real

lemma r_le_self (k N : ℕ) : r k N ≤ N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨S, hS, _, rfl⟩
  have := Finset.card_le_card hS
  simpa using this

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3.H2 := by
  intro k C c ε hC hc hε h
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  refine ⟨max C (exp (c * log (M : ℝ) ^ ε)), lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  intro N hN
  by_cases hNM : M ≤ N
  · have := hM N hNM
    have hpos : 0 ≤ (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) := by positivity
    calc (r k N : ℝ) ≤ C * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) := this
      _ ≤ _ := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
  · push_neg at hNM
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hlog0 : 0 ≤ log (N : ℝ) := Real.log_nonneg hN1
    have hlogle : log (N : ℝ) ≤ log (M : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hNM.le)
    have hrp : log (N : ℝ) ^ ε ≤ log (M : ℝ) ^ ε :=
      Real.rpow_le_rpow hlog0 hlogle hε.le
    have hexp : exp (c * log (N : ℝ) ^ ε) ≤ exp (c * log (M : ℝ) ^ ε) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hrN : (r k N : ℝ) ≤ N := by exact_mod_cast r_le_self k N
    have hmul : exp (c * log (N : ℝ) ^ ε) * exp (-c * log (N : ℝ) ^ ε) = 1 := by
      rw [← Real.exp_add]; simp
    have hpos : 0 < (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) := by positivity
    have hge : exp (c * log (N : ℝ) ^ ε) ≤ max C (exp (c * log (M : ℝ) ^ ε)) :=
      hexp.trans (le_max_right _ _)
    calc (r k N : ℝ) ≤ N := hrN
      _ = exp (c * log (N : ℝ) ^ ε) * ((N : ℝ) * exp (-c * log (N : ℝ) ^ ε)) := by
        rw [← mul_assoc, mul_comm _ (N : ℝ), mul_assoc, hmul, mul_one]
      _ ≤ max C (exp (c * log (M : ℝ) ^ ε)) * ((N : ℝ) * exp (-c * log (N : ℝ) ^ ε)) :=
        mul_le_mul_of_nonneg_right hge hpos.le
      _ = _ := by ring
