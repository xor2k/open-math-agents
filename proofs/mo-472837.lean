import OMAStatements.S_mo_472837

open Set MeasureTheory

/-- An analytic set is the first projection of a closed set obtained by taking
the graph of a continuous map from Baire space. -/
private theorem exists_closed_projection {X : Type*} [TopologicalSpace X] [T2Space X]
    {A : Set X} (hA : AnalyticSet A) :
    ∃ C : Set (X × (ℕ → ℕ)), IsClosed C ∧ Prod.fst '' C = A := by
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f, hf, rfl⟩
  · exact ⟨∅, isClosed_empty, image_empty _⟩
  · refine ⟨{p | p.1 = f p.2}, isClosed_eq continuous_fst (hf.comp continuous_snd), ?_⟩
    ext x
    constructor
    · rintro ⟨⟨y, a⟩, hy : y = f a, rfl⟩
      exact ⟨a, hy.symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(f a, a), rfl, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_472837.main := by
  intro X Y _ _ _ _ _ _ _ _ B hB
  constructor
  · intro h
    exact exists_closed_projection h.compl.analyticSet
  · rintro ⟨C, hC, hproj⟩
    apply (hB.analyticSet.image_of_continuous continuous_fst).measurableSet_of_compl
    rw [← hproj]
    exact hC.analyticSet.image_of_continuous continuous_fst
