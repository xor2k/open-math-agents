import OMAStatements.S_arxiv_2508_10470

open Set OMA.S_arxiv_2508_10470
open scoped ENNReal BigOperators

private theorem edist_le_internalDist {X : Type*} [MetricSpace X]
    (U : Set X) (x y : X) : edist x y ≤ internalDist U x y := by
  unfold internalDist
  refine le_iInf fun a => le_iInf fun b => le_iInf fun p => le_iInf ?_
  rintro ⟨hab, _, _, rfl, rfl⟩
  exact eVariationOn.edist_le p (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_10470.main := by
  intro X _ U p a b hp hU
  unfold internalLength
  apply le_antisymm
  · refine iSup_le ?_
    rintro ⟨n, ⟨t, ht, hmem⟩⟩
    calc
      ∑ i ∈ Finset.range n, internalDist U (p (t i)) (p (t (i + 1)))
          ≤ ∑ i ∈ Finset.range n, eVariationOn p (Icc (t i) (t (i + 1))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hsub := Icc_subset_Icc (hmem i).1 (hmem (i + 1)).2
            unfold internalDist
            exact iInf_le_of_le (t i) (iInf_le_of_le (t (i + 1)) (iInf_le_of_le p
              (iInf_le _ ⟨ht i.le_succ, hp.mono hsub, hU.mono_left hsub, rfl, rfl⟩)))
      _ = eVariationOn p (Icc (t 0) (t n)) := eVariationOn.sum' p ht
      _ ≤ eVariationOn p (Icc a b) :=
        eVariationOn.mono p (Icc_subset_Icc (hmem 0).1 (hmem n).2)
  · unfold eVariationOn
    refine iSup_le fun q => le_iSup_of_le q ?_
    refine Finset.sum_le_sum fun i _ => ?_
    rw [edist_comm]
    exact edist_le_internalDist U _ _
