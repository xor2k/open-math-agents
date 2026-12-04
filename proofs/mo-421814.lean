import OMAStatements.S_mo_421814
open OMA.S_mo_421814
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_421814.main := by
  intro n f hf hn hp hex
  obtain ⟨g, hg⟩ := hex
  have he := congrArg (fun μ : Measure ℝ => μ ({0} : Set ℝ)) (hg 0)
  rw [Measure.map_apply (by simp : Measurable (fun x : EuclideanSpace ℝ (Fin n) => inner ℝ x (0 : EuclideanSpace ℝ (Fin n)))) (MeasurableSet.singleton 0),
    withDensity_apply _ (MeasurableSet.singleton 0)] at he
  simpa using he
