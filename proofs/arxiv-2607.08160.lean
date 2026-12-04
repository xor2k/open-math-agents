import OMAStatements.S_arxiv_2607_08160

open OMA.S_arxiv_2607_08160
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08160.main := by
  intro α β _ _ T hT initial target _ _ B ε h
  obtain ⟨witness, hw, hle, htv⟩ := h
  refine ⟨witness.map T, ?_, ?_, ?_⟩
  · constructor
    rw [Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ]
    exact hw.measure_univ
  · rw [← Measure.map_smul]
    exact Measure.map_mono hle hT
  · intro s hs
    simpa [Measure.real, Measure.map_apply hT hs] using htv (T ⁻¹' s) (hT hs)
