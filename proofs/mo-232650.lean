import OMAStatements.S_mo_232650
import Mathlib

open OMA.S_mo_232650 in
theorem OMA.nlc : ¬ LocallyCompactSpace S := by
  intro hlc
  have h0 : ((0 : ℂ), (0 : ℂ)) ∈ S := Or.inr rfl
  obtain ⟨K, hK, -, hKc⟩ := local_compact_nhds (X := S) (x := ⟨(0, 0), h0⟩) (n := Set.univ)
    Filter.univ_mem
  obtain ⟨u, hu, hsub⟩ := mem_nhds_subtype _ _ _ |>.mp hK
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
  have hcl : IsClosed (((↑) : S → ℂ × ℂ) '' K) :=
    (hKc.image continuous_subtype_val).isClosed
  let δ : ℂ := (ε / 2 : ℝ)
  have hδ : δ ≠ 0 := by
    simp only [δ, ne_eq, Complex.ofReal_eq_zero]; positivity
  have hnorm : ‖δ‖ < ε := by
    simp only [δ, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]; linarith
  have hmem : ((0 : ℂ), δ) ∈ ((↑) : S → ℂ × ℂ) '' K := by
    refine hcl.mem_of_tendsto (f := fun t : ℂ => (t, δ)) (b := nhdsWithin 0 {0}ᶜ) ?_ ?_
    · exact (Continuous.tendsto (by fun_prop) 0)
        |>.mono_left nhdsWithin_le_nhds
    · have : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, ‖t‖ < ε := by
        have := Metric.ball_mem_nhds (0 : ℂ) hε
        exact eventually_nhdsWithin_of_eventually_nhds
          (Filter.mem_of_superset this (fun t ht => by simpa using ht))
      filter_upwards [this, self_mem_nhdsWithin] with t ht ht0
      have hS : (t, δ) ∈ S := Or.inl ht0
      refine ⟨⟨(t, δ), hS⟩, hsub ?_, rfl⟩
      show (t, δ) ∈ u
      apply hball
      show dist (t, δ) ((0 : ℂ), (0 : ℂ)) < ε
      rw [Prod.dist_eq]
      simp only [dist_zero_right]
      exact max_lt ht hnorm
  obtain ⟨⟨p, hp⟩, -, hpe⟩ := hmem
  have : p = (0, δ) := hpe
  subst this
  rcases hp with h | h
  · exact h rfl
  · exact hδ h

open OMA.S_mo_232650 in
theorem OMA.solution : type_of% @OMA.S_mo_232650.main := by
  refine ⟨fun h => OMA.nlc h.locallyCompactSpace, OMA.nlc⟩
