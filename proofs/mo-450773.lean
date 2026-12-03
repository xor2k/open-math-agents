import OMAStatements.S_mo_450773

theorem OMA.solution : type_of% @OMA.S_mo_450773.main := by
  intro A _ _ a b c hL hR
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have hbx : b x ≠ 0 := fun h => hx (b.injective (h.trans (map_zero b).symm))
    exact (a.bijective.comp (hL (b x) hbx)).comp c.bijective
  · have hcy : c y ≠ 0 := fun h => hy (c.injective (h.trans (map_zero c).symm))
    exact (a.bijective.comp (hR (c y) hcy)).comp b.bijective
