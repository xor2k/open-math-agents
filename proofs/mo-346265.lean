import OMAStatements.S_mo_346265

/-!
Source: https://mathoverflow.net/questions/346265
Credit: @Kay0k1

Scoped discrete step: for a finite set X and a field k, every k-algebra map from the function
algebra on X to k is evaluation at a unique point, so X is recovered as the algebra maps out of
its cochain algebra. This is the degree zero discrete shadow of recovering a space from its
cochain ring; no statement about spectra, Hopf structures or Koszul duality is proved.
-/

theorem OMA.solution : type_of% @OMA.S_mo_346265.main := by
  classical
  intro X _ k _ φ
  have hs : (∑ x, Pi.single x (1 : k)) = (1 : X → k) := by
    ext y
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : ∑ x, φ (Pi.single x 1) = 1 := by
    rw [← map_sum, hs, map_one]
  obtain ⟨x, hx⟩ : ∃ x, φ (Pi.single x 1) ≠ 0 := by
    by_contra h
    push_neg at h
    simp [h] at h1
  have hid : φ (Pi.single x 1) = 1 := by
    have h2 : φ (Pi.single x 1) * φ (Pi.single x 1) = φ (Pi.single x 1) := by
      rw [← map_mul, ← Pi.single_mul, mul_one]
    exact (mul_eq_left₀ hx).mp h2
  refine ⟨x, fun f => ?_, fun y hy => ?_⟩
  · have hf : f * Pi.single x 1 = f x • Pi.single x (1 : k) := by
      ext z
      by_cases hz : z = x <;> simp [Pi.single_apply, hz]
    have h3 := congrArg φ hf
    rw [map_mul, map_smul, hid] at h3
    simpa using h3
  · have h4 := hy (Pi.single x 1)
    rw [hid] at h4
    by_contra hne
    simp [Pi.single_apply, hne] at h4
