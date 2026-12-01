import OMAStatements.S_arxiv_2309_01594

open OMA.S_arxiv_2309_01594

/-- The diagonal coefficients at orders zero, one and two force the first three weights.
With these weights, the coefficient of the undifferentiated contact form in the image of
the twice-differentiated contact form in direction one is `-1/3` at the origin. -/
private theorem noHomotopyWeights (a : ℕ → ℚ) : ¬ IsHomotopyOnContactGenerators a := by
  intro h
  have c0 : coefficient (0, 0) (0, 0) 0 = 2 := by decide +kernel
  have c10 : coefficient (1, 0) (1, 0) 0 = 3 := by decide +kernel
  have c11 : coefficient (1, 0) (1, 0) 1 = 6 := by decide +kernel
  have c20 : coefficient (2, 0) (2, 0) 0 = 4 := by decide +kernel
  have c21 : coefficient (2, 0) (2, 0) 1 = 16 := by decide +kernel
  have c22 : coefficient (2, 0) (2, 0) 2 = 48 := by decide +kernel
  have b0 : coefficient (0, 2) (0, 0) 0 = 1 / 3 := by decide +kernel
  have b1 : coefficient (0, 2) (0, 0) 1 = 10 := by decide +kernel
  have b2 : coefficient (0, 2) (0, 0) 2 = 48 := by decide +kernel
  have h0 := h (0, 0) (0, 0)
  change a 0 * coefficient (0, 0) (0, 0) 0 + 0 = 1 at h0
  rw [c0, add_zero] at h0
  have h1 := h (1, 0) (1, 0)
  change a 0 * coefficient (1, 0) (1, 0) 0 +
    (a 1 * coefficient (1, 0) (1, 0) 1 + 0) = 1 at h1
  rw [c10, c11, add_zero] at h1
  have h2 := h (2, 0) (2, 0)
  change a 0 * coefficient (2, 0) (2, 0) 0 +
    (a 1 * coefficient (2, 0) (2, 0) 1 + (a 2 * coefficient (2, 0) (2, 0) 2 + 0)) = 1 at h2
  rw [c20, c21, c22, add_zero] at h2
  have hOff := h (0, 2) (0, 0)
  change a 0 * coefficient (0, 2) (0, 0) 0 +
    (a 1 * coefficient (0, 2) (0, 0) 1 + (a 2 * coefficient (0, 2) (0, 0) 2 + 0)) = 0 at hOff
  rw [b0, b1, b2, add_zero] at hOff
  linarith only [h0, h1, h2, hOff]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_01594.main) :=
  noHomotopyWeights proposedWeight
