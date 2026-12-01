import OMAStatements.S_arxiv_2511_16208

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_16208.main := by
  intro Ω _ μ Y hY a ha haFinite p hp
  have hp' : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have hscale : a ^ (1 - p) * a ^ (p - 1) = 1 := by
    rw [← ENNReal.rpow_add _ _ ha.ne' haFinite,
      show 1 - p + (p - 1) = 0 by linarith, ENNReal.rpow_zero]
  have hmeas : Measurable (fun ω => Y ω ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp hY
  rw [← lintegral_const_mul _ hmeas]
  apply lintegral_mono
  intro ω
  by_cases hω : a ≤ Y ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω | a ≤ Y ω} from hω)]
    have hpow : Y ω ^ p = Y ω ^ (p - 1) * Y ω := by
      simpa only [sub_add_cancel, ENNReal.rpow_one] using
        ENNReal.rpow_add_of_nonneg (x := Y ω) (p - 1) 1 hp' zero_le_one
    calc
      Y ω = (a ^ (1 - p) * a ^ (p - 1)) * Y ω := by rw [hscale, one_mul]
      _ ≤ (a ^ (1 - p) * Y ω ^ (p - 1)) * Y ω :=
        mul_le_mul_left (mul_le_mul_right (ENNReal.rpow_le_rpow hω hp') _) _
      _ = a ^ (1 - p) * Y ω ^ p := by rw [mul_assoc, ← hpow]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | a ≤ Y ω} from hω)]
    exact zero_le
