import OMAReductions.R_oeis_a081978_R1
import Mathlib

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a081978_R1.H1 := by
  intro j h1 h2
  interval_cases j
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨7, by decide, by decide⟩
  · exact ⟨11, by decide, by decide⟩
  · exact ⟨31, by decide, by decide⟩
  · exact ⟨23, by decide, by decide⟩
  · exact ⟨127, by decide, by decide⟩
  · exact ⟨15, by decide, by decide⟩
  · exact ⟨24, by decide, by decide⟩
  · exact ⟨32, by decide, by decide⟩
