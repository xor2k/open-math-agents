import OMAStatements.S_mo_444125

theorem OMA.solution : type_of% @OMA.S_mo_444125.main := by
  refine ⟨?_, ?_⟩
  · intro M K _ _ _ _ P π γ ℓ hP hπ hγ hL
    have hb : ∀ r : ℝ, BddAbove (Set.range (fun k : K => dist (π k) (P (γ k (ℓ + r))))) :=
      fun r => (isCompact_range (hπ.dist (hP.continuous.comp (hγ (ℓ + r))))).bddAbove
    apply LipschitzWith.of_le_add_mul
    intro x y
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k, rfl⟩
    have h1 : dist (P (γ k (ℓ + x))) (P (γ k (ℓ + y))) ≤ dist x y := by
      calc _ ≤ dist (γ k (ℓ + x)) (γ k (ℓ + y)) := by
              simpa using hP.dist_le_mul (γ k (ℓ + x)) (γ k (ℓ + y))
        _ ≤ dist (ℓ + x) (ℓ + y) := by simpa using (hL k).dist_le_mul (ℓ + x) (ℓ + y)
        _ = dist x y := by simp [Real.dist_eq]
    have h2 : dist (π k) (P (γ k (ℓ + y))) ≤
        sSup (Set.range (fun k : K => dist (π k) (P (γ k (ℓ + y))))) := le_csSup (hb y) ⟨k, rfl⟩
    have h3 := dist_triangle (π k) (P (γ k (ℓ + y))) (P (γ k (ℓ + x)))
    rw [dist_comm (P (γ k (ℓ + y)))] at h3
    simp only [NNReal.coe_one, one_mul]
    linarith
  · intro Q h0 hC hext t0 ht0
    by_contra hQ
    set A := {l : ℝ | 0 ≤ l ∧ ∀ t, 0 ≤ t → t ≤ l → Q t} with hAdef
    have hA0 : (0:ℝ) ∈ A := ⟨le_rfl, fun t h1 h2 => by rwa [le_antisymm h2 h1]⟩
    have hAb : BddAbove A := ⟨t0, fun l hl => by
      by_contra h; exact hQ (hl.2 t0 ht0 (lt_of_not_ge h).le)⟩
    set s := sSup A with hsdef
    have hs0 : 0 ≤ s := le_csSup hAb hA0
    have hlt : ∀ t, 0 ≤ t → t < s → Q t := by
      intro t ht hts
      obtain ⟨l, hl, htl⟩ := exists_lt_of_lt_csSup ⟨0, hA0⟩ hts
      exact hl.2 t ht htl.le
    have hQs : Q s := by
      rcases hs0.eq_or_lt with h | h
      · rw [← h]; exact h0
      · have hsub : Set.Ico 0 s ⊆ {t : ℝ | 0 ≤ t ∧ Q t} :=
          fun t ht => ⟨ht.1, hlt t ht.1 ht.2⟩
        have := hC.closure_subset_iff.mpr hsub
        rw [closure_Ico h.ne] at this
        exact (this ⟨hs0, le_rfl⟩).2
    have hsA : s ∈ A := ⟨hs0, fun t ht hts => by
      rcases hts.lt_or_eq with h | h
      · exact hlt t ht h
      · rw [h]; exact hQs⟩
    obtain ⟨ε, hε, hQε⟩ := hext s hs0 hsA.2
    have hmem : s + ε ∈ A := ⟨by linarith, hQε⟩
    have := le_csSup hAb hmem
    linarith
