import OMAStatements.S_mo_485300

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_485300.main := by
  intro X Y Z _ _ _
  refine ⟨Measure.measurable_dirac, Measure.measurable_join, ?_, ?_, ?_, ?_, ?_⟩
  · intro M s hs
    exact Measure.join_apply hs
  · intro f hf
    exact Measure.measurable_bind' hf
  · intro f hf x
    exact Measure.dirac_bind hf x
  · intro μ
    exact Measure.bind_dirac
  · intro μ f g hf hg
    exact Measure.bind_bind hf.aemeasurable hg.aemeasurable
