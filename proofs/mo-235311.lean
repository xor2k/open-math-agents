import OMAStatements.S_mo_235311

/-!
Source: https://mathoverflow.net/questions/235311
Credit: @Kay0k1
-/

theorem OMA.solution : type_of% @OMA.S_mo_235311.main := by
  have hJ2 : ∀ v : ℝ × ℝ, OMA.S_mo_235311.stdJ (OMA.S_mo_235311.stdJ v) = -v := by
    intro v
    ext <;> simp [OMA.S_mo_235311.stdJ]
  have hL : ∀ v w : ℝ × ℝ, OMA.S_mo_235311.stdLevi v w = v.1 * w.1 + v.2 * w.2 := by
    intro v w
    simp [OMA.S_mo_235311.stdLevi, OMA.S_mo_235311.stdOmega, OMA.S_mo_235311.stdJ]
  have hLpos : ∀ v : ℝ × ℝ, v ≠ 0 → 0 < OMA.S_mo_235311.stdLevi v v := by
    intro v hv
    rw [hL]
    by_contra h
    push_neg at h
    have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact hv (Prod.ext h1 h2)
  have hscale : ∀ (φ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (c : ℝ),
      (∀ v, φ (OMA.S_mo_235311.stdJ v) = OMA.S_mo_235311.stdJ (φ v)) →
      (∀ v w, OMA.S_mo_235311.stdOmega (φ v) (φ w) = c * OMA.S_mo_235311.stdOmega v w) →
      (∀ v w, OMA.S_mo_235311.stdLevi (φ v) (φ w) = c * OMA.S_mo_235311.stdLevi v w) ∧
      (φ ≠ 0 → 0 < c) := by
    intro φ c hCR hΩ
    have hLscale : ∀ v w, OMA.S_mo_235311.stdLevi (φ v) (φ w) = c * OMA.S_mo_235311.stdLevi v w := by
      intro v w
      unfold OMA.S_mo_235311.stdLevi
      rw [← hCR w, hΩ]
    refine ⟨hLscale, ?_⟩
    intro hne
    have hex : ∃ v : ℝ × ℝ, φ v ≠ 0 := by
      by_contra h
      push_neg at h
      exact hne (LinearMap.ext h)
    rcases hex with ⟨v, hfv⟩
    have hv : v ≠ 0 := by
      intro hv0
      rw [hv0, map_zero] at hfv
      exact hfv rfl
    have h1 : 0 < OMA.S_mo_235311.stdLevi (φ v) (φ v) := hLpos (φ v) hfv
    have h2 : 0 < OMA.S_mo_235311.stdLevi v v := hLpos v hv
    rw [hLscale v v] at h1
    nlinarith
  have hrefl : ∀ v w : ℝ × ℝ,
      OMA.S_mo_235311.stdOmega (OMA.S_mo_235311.refl v) (OMA.S_mo_235311.refl w) =
        -OMA.S_mo_235311.stdOmega v w := by
    intro v w
    simp [OMA.S_mo_235311.stdOmega, OMA.S_mo_235311.refl]
    ring
  have hobs : ¬ ∃ (φ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)),
      (∀ v, φ (OMA.S_mo_235311.stdJ v) = OMA.S_mo_235311.stdJ (φ v)) ∧
      (∀ v w, OMA.S_mo_235311.stdOmega (φ v) (φ w) = -OMA.S_mo_235311.stdOmega v w) := by
    rintro ⟨φ, hCR, hΩ⟩
    have hΩ' : ∀ v w, OMA.S_mo_235311.stdOmega (φ v) (φ w) = (-1 : ℝ) * OMA.S_mo_235311.stdOmega v w := by
      intro v w
      linarith [hΩ v w]
    have hne : φ ≠ 0 := by
      intro h0
      have := hΩ (1, 0) (0, 1)
      simp [h0, OMA.S_mo_235311.stdOmega] at this
    have hc : (0 : ℝ) < -1 := (hscale φ (-1) hCR hΩ').2 hne
    linarith
  exact ⟨hJ2, hL, hLpos, hscale, hrefl, hobs⟩
