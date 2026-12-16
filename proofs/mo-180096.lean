import OMAStatements.S_mo_180096

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_180096.main := by
  intro I R _ V _ _ D g
  constructor
  · rintro ⟨hunit, harrow, htimes⟩
    refine ⟨?_, ?_⟩
    · intro i s hs
      rw [harrow _ _ s hs (D.eps 1), hunit]
    · intro i j h v
      obtain ⟨e, he_arr, he_eq⟩ := D.eval i j
      rw [← he_eq, ← htimes, ← harrow _ _ e he_arr, he_eq]
  · rintro ⟨hsec, hread⟩
    have hunit : g D.unit (D.eps 1) = D.eps 1 := by
      obtain ⟨s, hs_arr, hs_eq⟩ := D.identitySection
      have h := hsec D.unit s hs_arr
      rwa [hs_eq] at h
    have harrow : ∀ i j (f : V i →ₗ[R] V j), D.arrow i j f → ∀ v, g j (f v) = f (g i v) := by
      intro i j f hf v
      obtain ⟨s, hs_arr, hs_read⟩ := D.sectionOf i j f hf
      have hs_fix : g (D.hom i j) (s (D.eps 1)) = s (D.eps 1) := hsec _ s hs_arr
      have h := hread i j (s (D.eps 1)) v
      rw [hs_fix, hs_read] at h
      exact h.symm
    refine ⟨hunit, harrow, ?_⟩
    intro i j v w
    obtain ⟨c, hc_arr, hc_eq⟩ := D.curry i j
    have hc_nat : g (D.hom j (D.prod i j)) (c v) = c (g i v) := harrow _ _ c hc_arr v
    have h := hread j (D.prod i j) (c v) w
    rw [hc_nat, hc_eq, hc_eq] at h
    exact h.symm
