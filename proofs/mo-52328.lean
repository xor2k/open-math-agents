import OMAStatements.S_mo_52328

open FirstOrder FirstOrder.Language OMA.S_mo_52328

theorem OMA.solution : type_of% @OMA.S_mo_52328.main := by
  classical
  intro L _ T _ _
  constructor
  · rintro ⟨A, hTA, hA, e, rfl⟩
    refine ⟨{e}, fun F W hFT => ?_⟩
    exact ⟨e, Finset.mem_singleton_self e, hFT.trans hTA, hA.mono Set.inter_subset_left⟩
  · rintro ⟨C, hC⟩
    by_contra hNoExtension
    -- Every code has a finite witness to a failure of coverage or satisfiability.
    have hFailure (e : Nat.Partrec.Code) :
        ∃ F W : Finset L.Sentence, (↑F : L.Theory) ⊆ T ∧
          ¬ ((↑F : L.Theory) ⊆ listed e ∧ ((listed e : L.Theory) ∩ ↑W).IsSatisfiable) := by
      by_cases hCover : T ⊆ listed e
      · have hUnsat : ¬ (listed e : L.Theory).IsSatisfiable :=
          fun hSat => hNoExtension ⟨listed e, hCover, hSat, e, rfl⟩
        have hFinite : ¬ (listed e : L.Theory).IsFinitelySatisfiable :=
          fun hSat => hUnsat (Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hSat)
        unfold Theory.IsFinitelySatisfiable at hFinite
        obtain ⟨W, hW⟩ := not_forall.mp hFinite
        obtain ⟨hSubset, hUnsatW⟩ := Classical.not_imp.mp hW
        exact ⟨∅, W, by simp, fun h => hUnsatW (h.2.mono fun _ hp => ⟨hSubset hp, hp⟩)⟩
      · obtain ⟨p, hpT, hp⟩ := Set.not_subset.mp hCover
        exact ⟨{p}, ∅, by simpa [Finset.coe_singleton] using hpT,
          fun h => hp (h.1 (Finset.mem_singleton_self p))⟩
    choose F W hFT hBad using hFailure
    -- The unions of the individual witnesses rule out the entire finite list.
    have hUnionT : (↑(C.biUnion F) : L.Theory) ⊆ T := by
      intro p hp
      obtain ⟨e, _, hpe⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hp)
      exact hFT e hpe
    obtain ⟨e, he, hCover, hSat⟩ := hC (C.biUnion F) (C.biUnion W) hUnionT
    exact hBad e
      ⟨fun _ hp => hCover (Finset.subset_biUnion_of_mem F he hp),
        hSat.mono fun _ hp => ⟨hp.1, Finset.subset_biUnion_of_mem W he hp.2⟩⟩
