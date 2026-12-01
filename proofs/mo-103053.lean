import OMAStatements.S_mo_103053

open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_103053.main := by
  classical
  intro X _ K hK stations _ D hD
  -- The refinement proposed by Ramsay on MathOverflow (question 103053) adds points
  -- beyond the target radius. A maximal separated set of uncovered points suffices.
  let r : ℝ≥0 := ⟨D / 4, by positivity⟩
  let uncovered : Set X := {x ∈ K | ∀ s ∈ (stations : Set X), D / 2 < dist x s}
  have hUncovered : uncovered ⊆ K := fun _ hx => hx.1
  have hr : 0 < r := by
    change 0 < D / 4
    positivity
  obtain ⟨net, _, hNetFinite, hNetCover⟩ :=
    Metric.exists_finite_isCover_of_totallyBounded hr.ne' (hK.totallyBounded.subset hUncovered)
  have hPacking : Metric.packingNumber (2 * r) uncovered ≠ ⊤ :=
    ne_of_lt ((Metric.packingNumber_two_mul_le_externalCoveringNumber r uncovered).trans_lt
      (hNetCover.externalCoveringNumber_le_encard.trans_lt hNetFinite.encard_lt_top))
  let added := Metric.maximalSeparatedSet (2 * r) uncovered
  have hAddedFinite : added.Finite := Set.encard_ne_top_iff.mp
    ((Metric.encard_maximalSeparatedSet hPacking).trans_ne hPacking)
  have hAddedUncovered : added ⊆ uncovered := Metric.maximalSeparatedSet_subset
  have hAddedCover : Metric.IsCover (2 * r) uncovered added :=
    Metric.isCover_maximalSeparatedSet hPacking
  let extra := hAddedFinite.toFinset
  have hExtra : (extra : Set X) = added := hAddedFinite.coe_toFinset
  have hExtraK : (extra : Set X) ⊆ K := by
    rw [hExtra]
    exact hAddedUncovered.trans hUncovered
  have hDisjoint : Disjoint (stations : Set X) (extra : Set X) := by
    rw [hExtra]
    refine Set.disjoint_left.mpr fun s hs ha => ?_
    have h := (hAddedUncovered ha).2 s hs
    rw [dist_self] at h
    exact (not_lt_of_ge (half_pos hD).le) h
  refine ⟨extra, hExtraK, hDisjoint, ?_⟩
  let sites : Set X := (stations : Set X) ∪ (extra : Set X)
  let cell (s : X) := {x ∈ K | ∀ t ∈ sites, dist x s ≤ dist x t}
  change (∀ x ∈ K, ∃ s ∈ sites, x ∈ cell s) ∧
    (∀ s ∈ sites, ∀ x ∈ cell s, dist x s ≤ D / 2) ∧
    (∀ s ∈ sites, ∀ x ∈ cell s, ∀ y ∈ cell s, dist x y ≤ D)
  have hCover (x : X) (hx : x ∈ K) : ∃ t ∈ sites, dist x t ≤ D / 2 := by
    by_cases h : ∃ s ∈ (stations : Set X), dist x s ≤ D / 2
    · obtain ⟨s, hs, hxs⟩ := h
      exact ⟨s, Or.inl hs, hxs⟩
    · have hxu : x ∈ uncovered :=
        ⟨hx, fun s hs => lt_of_not_ge fun hxs => h ⟨s, hs, hxs⟩⟩
      obtain ⟨s, hs, hxs⟩ := hAddedCover hxu
      refine ⟨s, Or.inr (hExtra.symm ▸ hs), ?_⟩
      have hdist : dist x s ≤ ((2 * r : ℝ≥0) : ℝ) :=
        dist_le_coe.mpr (edist_le_coe.mp hxs)
      change dist x s ≤ 2 * (D / 4) at hdist
      linarith
  have hRadius (s x : X) (hx : x ∈ cell s) : dist x s ≤ D / 2 := by
    obtain ⟨t, ht, hxt⟩ := hCover x hx.1
    exact (hx.2 t ht).trans hxt
  refine ⟨?_, fun s _ x hx => hRadius s x hx, ?_⟩
  · intro x hx
    obtain ⟨t, ht, _⟩ := hCover x hx
    have hFinite : sites.Finite := stations.finite_toSet.union extra.finite_toSet
    obtain ⟨s, hs, hmin⟩ := sites.exists_min_image (dist x) hFinite ⟨t, ht⟩
    exact ⟨s, hs, hx, hmin⟩
  · intro s _ x hx y hy
    have hxy := dist_triangle_right x y s
    linarith [hRadius s x hx, hRadius s y hy]
