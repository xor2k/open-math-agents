import OMAStatements.S_mo_105943

theorem OMA.solution : type_of% @OMA.S_mo_105943.main := by
  intro a b f g c
  have hc : BoundedVariationOn (fun _ => c) (Set.Icc a b) := by
    simp [BoundedVariationOn, eVariationOn]
  refine ⟨hc, fun hf hg => ⟨?_, hc.mul hf, hf.mul hg⟩⟩
  apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩)
  apply iSup_le
  rintro ⟨n, u, hu, hs⟩
  refine le_trans ?_ (add_le_add (eVariationOn.sum_le (f := f) (n := n) hu hs)
    (eVariationOn.sum_le (f := g) (n := n) hu hs))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _
