import OMAStatements.S_mo_200822

open OMA.S_mo_200822
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_200822.main := by
  intro m n q hn d h
  have probability_eq :
      (PMF.uniformOfFinset (colorings m n q) hn).toOuterMeasure {c | agrees d h c} =
        ((colorings m n q).filter (agrees d h)).card / ((colorings m n q).card : ℝ≥0∞) := by
    rw [PMF.toOuterMeasure_uniformOfFinset_apply]
    refine congrArg (fun s : Finset _ => (s.card : ℝ≥0∞) / (colorings m n q).card) ?_
    ext c
    simp only [Finset.mem_filter, Set.mem_ofPred_eq]
  refine ⟨probability_eq, ?_⟩
  rw [probability_eq]
  simp [ENNReal.div_pos_iff, colorings]
