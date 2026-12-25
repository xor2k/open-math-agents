import OMAStatements.S_mo_352569
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352569.main := by
  intro G H I _ _ _ _ s t f r δ hf hr hall
  obtain ⟨x, y, hxy⟩ := hf
  have key := hall (fun p => f p.1) r ⟨(x, 1), (y, 1), hxy⟩ (fun p => by
    have h := hr p.1
    simpa [OMA.S_mo_352569.walk] using h)
  linarith
