import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1
import Mathlib

/-! The squared cop-number bound with constant `K` gives the real bound with constant `√K`. -/

open MeynielConjecture

theorem OMA.solution : OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1.H1 := by
  intro h
  obtain ⟨K, hK, hbound⟩ := h
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans_le hK)
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hKpos, ?_⟩
  intro N V inst G hG hcard hdeg
  have hdegSq (v : V) : (G.neighborSet v).ncard ^ 2 < N := by
    have hd : 0 ≤ ((G.neighborSet v).ncard : ℝ) := Nat.cast_nonneg _
    have hs : Real.sqrt (((G.neighborSet v).ncard : ℝ) ^ 2) < Real.sqrt (N : ℝ) := by
      simpa only [Real.sqrt_sq hd] using hdeg v
    exact_mod_cast (Real.sqrt_lt_sqrt_iff (sq_nonneg _)).mp hs
  have hcopSq : (copNumber G : ℝ) ^ 2 ≤ (K : ℝ) * (N : ℝ) := by
    exact_mod_cast hbound N V G hG hcard hdegSq
  calc
    (copNumber G : ℝ) ≤ Real.sqrt ((K : ℝ) * (N : ℝ)) := Real.le_sqrt_of_sq_le hcopSq
    _ = Real.sqrt K * Real.sqrt N := Real.sqrt_mul hKpos.le _
