import OMAStatements.S_mo_78405

open OMA.S_mo_78405

private def flipAdjacent (d : End 1) : End 1 :=
  (d.1, d.2 + (if d.2.val % 2 = 0 then 1 else 3))

-- The outside arcs join ports 0–1 and 2–3 of a single crossing.
private def kink : Diagram where
  n := 1
  outside := Function.Involutive.toPerm flipAdjacent (by unfold Function.Involutive; decide)
  incoming d := d.2 == 0 || d.2 == 3
  overInfo _ := false
  resolution _ := none

-- The incoming ports form the strand orbit (0 3), and the face cycles are (0 2), (1), (3).
private lemma kink_planarKnot : kink.planarKnot := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · unfold Diagram.oriented
    decide
  · unfold Diagram.knot
    decide
  · decide

private lemma kink_smooth_oriented : (kink.smooth (0 : Fin 1) true).oriented := by
  unfold Diagram.oriented
  decide

-- The smoothing pairs the same ports as the outside arcs, so every strand successor is fixed.
private lemma kink_smooth_not_knot : ¬ (kink.smooth (0 : Fin 1) true).knot := by
  unfold Diagram.knot
  decide

theorem OMA.solution : type_of% @OMA.S_mo_78405.main := by
  rintro ⟨C, category, diagram, hKnot, hObjects, hSmooth⟩
  obtain ⟨X, hX⟩ := hObjects kink kink_planarKnot
  specialize hSmooth X
  rw [hX] at hSmooth
  obtain ⟨Y, hY, _⟩ := hSmooth (0 : Fin 1) true rfl kink_smooth_oriented
  exact kink_smooth_not_knot (hY ▸ hKnot Y)
