import OMAStatements.S_mo_406065

open Set
open OMA.S_mo_406065

-- adapted from `exists_minimal` in proofs/Erdos1199.erdos_1199.lean
theorem OMA.solution : type_of% @OMA.S_mo_406065.main := by
  intro E _ _ _ C T hCne hCclosed hCconv _ hT hTb
  let D : Set E := closure (T '' C)
  have hD : IsCompact D := hTb.closure.isCompact_of_isComplete isClosed_closure.isComplete
  let F : Set (Set E) := {K | invariantMember C T K}
  have hCF : C ∈ F := ⟨Subset.rfl, hCne, hCclosed, hCconv, hT⟩
  have hLower : ∀ S ⊆ F, IsChain (· ⊆ ·) S → S.Nonempty →
      ∃ L ∈ F, ∀ K ∈ S, L ⊆ K := by
    intro S hSF hChain hSne
    have hMember (K : S) : invariantMember C T (K : Set E) := hSF K.property
    refine ⟨⋂₀ S, ⟨?_, ?_, isClosed_sInter (fun K hK => (hSF hK).2.2.1),
      convex_sInter (fun K hK => (hSF hK).2.2.2.1), ?_⟩,
      fun K hK => sInter_subset_of_mem hK⟩
    · obtain ⟨K, hK⟩ := hSne
      exact (sInter_subset_of_mem hK).trans (hSF hK).1
    · -- Each invariant set meets the compact closure of the image.
      have : Nonempty S := hSne.to_subtype
      let A : S → Set E := fun K => D ∩ K
      have hDir : Directed (· ⊇ ·) A := by
        intro K L
        rcases hChain.total K.property L.property with h | h
        · exact ⟨K, Subset.rfl, inter_subset_inter_right D h⟩
        · exact ⟨L, inter_subset_inter_right D h, Subset.rfl⟩
      have hNonempty (K : S) : (A K).Nonempty := by
        obtain ⟨x, hx⟩ := (hMember K).2.1
        exact ⟨T x, subset_closure (mem_image_of_mem T ((hMember K).1 hx)),
          (hMember K).2.2.2.2 hx⟩
      have hClosed (K : S) : IsClosed (A K) := isClosed_closure.inter (hMember K).2.2.1
      have hCompact (K : S) : IsCompact (A K) := hD.inter_right (hMember K).2.2.1
      rw [sInter_eq_iInter]
      exact (IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        A hDir hNonempty hCompact hClosed).mono (iInter_mono fun _ => inter_subset_right)
    · intro x hx
      exact mem_sInter.2 fun K hK => (hSF hK).2.2.2.2 (mem_sInter.1 hx K hK)
  obtain ⟨K, -, hK⟩ := zorn_superset_nonempty F hLower C hCF
  exact ⟨K, hK⟩
