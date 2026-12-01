import OMAStatements.S_arxiv_2606_26802

open OMA.S_arxiv_2606_26802

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_26802.main := by
  classical
  intro r d u hu hnd
  let fiber (a : Fin r) := Finset.univ.filter (fun i => u i = a)
  have fiber_nonempty (a : Fin r) : (fiber a).Nonempty := by
    obtain ⟨i, hi⟩ := hu a
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let first (a : Fin r) := (fiber a).min' (fiber_nonempty a)
  have first_eq (a : Fin r) : u (first a) = a :=
    (Finset.mem_filter.mp (Finset.min'_mem (fiber a) (fiber_nonempty a))).2
  have first_le (a : Fin r) (i : Fin (r + d)) (hi : u i = a) : first a ≤ i :=
    Finset.min'_le (fiber a) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have first_inj : Function.Injective first := by
    intro a b hab
    rw [← first_eq a, ← first_eq b, hab]
  let positions := Finset.univ.image first
  have card_positions : positions.card = r := by
    simp [positions, Finset.card_image_of_injective _ first_inj]
  let sorted := positions.orderEmbOfFin card_positions
  have first_sorted (a : Fin r) : first (u (sorted a)) = sorted a := by
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (positions.orderEmbOfFin_mem card_positions a)
    rw [← hb, first_eq]
  -- The labels at the sorted first occurrences give the inverse relabelling.
  have labels_inj : Function.Injective (u ∘ sorted) := by
    intro a b hab
    apply sorted.injective
    rw [← first_sorted a, ← first_sorted b]
    exact congrArg first hab
  let labels : Equiv.Perm (Fin r) := Equiv.ofBijective _ labels_inj.bijective_of_finite
  let σ := labels.symm
  have relabel_sorted (a : Fin r) : (σ ∘ u) (sorted a) = a := labels.symm_apply_apply a
  refine ⟨σ, ⟨⟨sorted, sorted.strictMono, relabel_sorted, ?_⟩, ?_⟩, ?_⟩
  · intro a i hi
    rw [← first_sorted a]
    exact first_le _ _ (σ.injective (hi.trans (relabel_sorted a).symm))
  · intro i j hij heq
    exact hnd i j hij (σ.injective heq)
  · rintro τ ⟨⟨f, hf_mono, hf_eq, hf_le⟩, _⟩
    have hf_mem (a : Fin r) : f a ∈ positions := by
      have h : first (u (f a)) = f a := by
        apply le_antisymm (first_le _ _ rfl)
        apply hf_le a
        exact (congrArg τ (first_eq (u (f a)))).trans (hf_eq a)
      exact Finset.mem_image.mpr ⟨u (f a), Finset.mem_univ _, h⟩
    have hf : f = ⇑sorted := Finset.orderEmbOfFin_unique card_positions hf_mem hf_mono
    apply Equiv.ext
    intro a
    obtain ⟨b, rfl⟩ := labels.surjective a
    calc
      τ (labels b) = (τ ∘ u) (f b) := by rw [hf]; rfl
      _ = b := hf_eq b
      _ = σ (labels b) := (relabel_sorted b).symm
