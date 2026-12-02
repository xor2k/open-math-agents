import OMAReductions.R_oeis_a035486_R1_H3_R1
import Mathlib

/-! Each witness is checked by tracing its diagonal column back to the first row. -/

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a035486_R1_H3_R1.H1 := by
  intro n hn₁ hn₁₈
  interval_cases n
  · exact ⟨1, by decide, by decide, by rfl⟩
  · exact ⟨25, by decide, by decide, by rfl⟩
  · exact ⟨2, by decide, by decide, by rfl⟩
  · exact ⟨4, by decide, by decide, by rfl⟩
  · exact ⟨3, by decide, by decide, by rfl⟩
  · exact ⟨22, by decide, by decide, by rfl⟩
  · exact ⟨6, by decide, by decide, by rfl⟩
  · exact ⟨8, by decide, by decide, by rfl⟩
  · exact ⟨10, by decide, by decide, by rfl⟩
  · exact ⟨5, by decide, by decide, by rfl⟩
  · exact ⟨32, by decide, by decide, by rfl⟩
  · exact ⟨83, by decide, by decide, by rfl⟩
  · exact ⟨44, by decide, by decide, by rfl⟩
  · exact ⟨14, by decide, by decide, by rfl⟩
  · exact ⟨7, by decide, by decide, by rfl⟩
  · exact ⟨66, by decide, by decide, by rfl⟩
  · exact ⟨169, by decide, by decide, by rfl⟩
  · exact ⟨11, by decide, by decide, by rfl⟩
