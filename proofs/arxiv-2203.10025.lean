import OMAStatements.S_arxiv_2203_10025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10025.main := by
  intro k u a hk hu ha
  have hA : 1 ≤ 1 + a * u := by nlinarith
  have hApos : 0 < 1 + a * u := by linarith
  have hB : 0 < 1 + (1 + u) * a := by nlinarith
  have hAB : 1 + a * u ≤ 1 + (1 + u) * a := by nlinarith
  have eq : (1 + u) / (1 + a * u) ^ k * (1 + (1 + u) * a) ^ (k - 1)
      = (1 + u) / (1 + (1 + u) * a) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k := by
    rw [Real.div_rpow hB.le hApos.le, Real.rpow_sub_one hB.ne']
    field_simp
  rw [eq]
  have hr1 : 1 ≤ ((1 + (1 + u) * a) / (1 + a * u)) ^ k :=
    Real.one_le_rpow ((one_le_div hApos).2 hAB) hk
  have hr2 : ((1 + (1 + u) * a) / (1 + a * u)) ^ k ≤ (1 + a) ^ k := by
    apply Real.rpow_le_rpow (by positivity) _ hk
    rw [div_le_iff₀ hApos]; nlinarith
  have hl : 1 / (1 + a) ≤ (1 + u) / (1 + (1 + u) * a) := by
    rw [div_le_div_iff₀ (by linarith) hB]; nlinarith
  have hu' : (1 + u) / (1 + (1 + u) * a) ≤ 1 / a := by
    rw [div_le_div_iff₀ hB ha]; nlinarith
  have hp : 0 < (1 + u) / (1 + (1 + u) * a) := by positivity
  constructor
  · calc 1 / (1 + a) ≤ (1 + u) / (1 + (1 + u) * a) := hl
      _ = (1 + u) / (1 + (1 + u) * a) * 1 := by ring
      _ ≤ _ := by gcongr
  · calc _ ≤ 1 / a * (1 + a) ^ k := by gcongr
      _ = _ := by ring
