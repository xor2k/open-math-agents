import OMAStatements.S_mo_172409

open scoped BigOperators
open MeasureTheory ProbabilityTheory Set
open OMA.S_mo_172409 (sampleHull)

-- adapted from `finiteHull_eq_canonicalVertices` in mo-178849.R1.H1.lean
private lemma convexHull_extremePoints_eq_of_finite {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A.Finite) :
    convexHull ℝ ((convexHull ℝ A).extremePoints ℝ) = convexHull ℝ A := by
  have hfin := hA.subset (extremePoints_convexHull_subset (𝕜 := ℝ) (A := A))
  have h := closure_convexHull_extremePoints (hA.isCompact_convexHull ℝ) (convex_convexHull ℝ A)
  rwa [(hfin.isClosed_convexHull ℝ).closure_eq] at h

theorem OMA.solution : type_of% @OMA.S_mo_172409.main := by
  classical
  intro V Ω _ _ loc hloc μ _ draw p hdraw hindep hp S
  let H := convexHull ℝ (loc '' (S : Set V))
  change μ.real {ω | sampleHull loc draw ω = H} =
    ∏ i : V, if loc i ∈ H.extremePoints ℝ then p else if loc i ∉ H then 1 - p else 1
  let allowed (i : V) : Set Bool :=
    if loc i ∈ H.extremePoints ℝ then {true} else if loc i ∈ H then univ else {true}ᶜ
  have hH : convexHull ℝ (H.extremePoints ℝ) = H :=
    convexHull_extremePoints_eq_of_finite (S.finite_toSet.image loc)
  -- The hull event is an intersection of constraints on individual draws.
  have hevent : {ω | sampleHull loc draw ω = H} = ⋂ i ∈ Finset.univ, draw i ⁻¹' allowed i := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, Finset.mem_univ, true_implies, mem_preimage]
    constructor
    · intro h i
      have hselected : loc '' {j | draw j ω = true} ⊆ H :=
        h ▸ subset_convexHull ℝ _
      by_cases he : loc i ∈ H.extremePoints ℝ
      · have hm : loc i ∈ (sampleHull loc draw ω).extremePoints ℝ := h.symm ▸ he
        obtain ⟨j, hj, hji⟩ := extremePoints_convexHull_subset hm
        have hi : draw i ω = true := hloc hji ▸ hj
        simpa [allowed, he] using hi
      · by_cases hi : loc i ∈ H
        · simp [allowed, he, hi]
        · simp only [allowed, if_neg he, if_neg hi, mem_compl_iff, mem_singleton_iff]
          exact fun hb => hi (hselected ⟨i, hb, rfl⟩)
    · intro h
      apply Subset.antisymm
      · apply convexHull_min _ (convex_convexHull ℝ _)
        rintro _ ⟨i, hi, rfl⟩
        by_cases hin : loc i ∈ H
        · exact hin
        · have he : loc i ∉ H.extremePoints ℝ := fun he => hin (extremePoints_subset he)
          have hf := h i
          simp only [allowed, if_neg he, if_neg hin, mem_compl_iff, mem_singleton_iff] at hf
          exact (hf hi).elim
      · rw [← hH]
        apply convexHull_mono
        intro x hx
        obtain ⟨i, _, rfl⟩ := extremePoints_convexHull_subset
          (show x ∈ (convexHull ℝ (loc '' (S : Set V))).extremePoints ℝ from hx)
        exact ⟨i, by simpa [allowed, hx] using h i, rfl⟩
  rw [hevent, measureReal_def, hindep.measure_inter_preimage_eq_mul Finset.univ
    (sets := allowed) (fun i _ => (Set.toFinite (allowed i)).measurableSet), ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  change μ.real (draw i ⁻¹' allowed i) = _
  by_cases he : loc i ∈ H.extremePoints ℝ
  · simp [allowed, he, hp i]
  · by_cases hi : loc i ∈ H
    · simp only [allowed, if_neg he, if_pos hi, if_neg (not_not_intro hi), preimage_univ,
        probReal_univ]
    · simp only [allowed, if_neg he, if_neg hi, if_pos hi, preimage_compl]
      rw [measureReal_compl ((hdraw i) (measurableSet_singleton true)), probReal_univ, hp i]
