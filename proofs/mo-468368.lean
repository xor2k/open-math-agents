import OMAStatements.S_mo_468368
import Mathlib

namespace MO468368
lemma key {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (m : ℕ) :
    spectralRadius ℂ A ≤ ((‖A ^ (m+1)‖₊ : NNReal) : ENNReal) ^ (1 / ((m:ℝ) + 1)) := by
  have h := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ A m
  have h1 : ((‖(1 : H →L[ℂ] H)‖₊ : NNReal) : ENNReal) ^ (1 / ((m:ℝ) + 1)) ≤ 1 := by
    apply ENNReal.rpow_le_one _ (by positivity)
    exact_mod_cast (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℂ H‖ ≤ 1)
  calc _ ≤ _ := h
    _ ≤ _ := by simpa using mul_le_mul_right h1 (((‖A ^ (m+1)‖₊ : NNReal) : ENNReal) ^ (1 / ((m:ℝ) + 1)))

lemma rt (x : ENNReal) (n : ℕ) (hn : 0 < n) : (x ^ (1 / (n:ℝ))) ^ n = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  field_simp
  simp
end MO468368

theorem OMA.solution : type_of% @OMA.S_mo_468368.main := by
  intro H _ _ _ A
  have hle : spectralRadius ℂ A ≤ ((‖A‖₊ : NNReal) : ENNReal) := by
    simpa using MO468368.key A 0
  have hne : spectralRadius ℂ A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  have iff1 : 0 < ‖A‖ - (spectralRadius ℂ A).toReal ↔ spectralRadius ℂ A < ((‖A‖₊ : NNReal) : ENNReal) := by
    rw [sub_pos, ← ENNReal.toReal_lt_toReal hne ENNReal.coe_ne_top]
    simp
  rw [iff1]
  constructor
  · intro hlt
    have ev := (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius A).eventually (gt_mem_nhds hlt)
    obtain ⟨n, hn⟩ := (ev.and (Filter.eventually_ge_atTop 1)).exists
    refine ⟨n, hn.2, ?_⟩
    have h2 := ENNReal.pow_lt_pow_left (show n ≠ 0 by omega) hn.1
    rw [MO468368.rt _ n hn.2] at h2
    have h3 : (‖A ^ n‖₊ : NNReal) < ‖A‖₊ ^ n := by exact_mod_cast h2
    exact_mod_cast h3
  · rintro ⟨n, hn, hlt⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hlt' : ((‖A ^ (m+1)‖₊ : NNReal) : ENNReal) < ((‖A‖₊ ^ (m+1) : NNReal) : ENNReal) := by
      exact_mod_cast hlt
    have h4 := ENNReal.rpow_lt_rpow hlt' (z := 1 / ((m:ℝ) + 1)) (by positivity)
    have h5 : (((‖A‖₊ ^ (m+1) : NNReal) : ENNReal)) ^ (1 / ((m:ℝ) + 1)) = ((‖A‖₊ : NNReal) : ENNReal) := by
      rw [ENNReal.coe_pow]
      have := MO468368.rt (((‖A‖₊ : NNReal) : ENNReal) ^ (m+1)) (m+1) (by omega)
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      push_cast
      field_simp
      simp
    rw [h5] at h4
    exact lt_of_le_of_lt (MO468368.key A m) h4
