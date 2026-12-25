import OMAStatements.S_mo_342805

/-!
# Rescaling equivariance and obstruction for the 1/r-modified Siegel-Jacobi action

Source: https://mathoverflow.net/questions/342805
Credit: @Kay0k1

Proof that rescaling sigma |-> r * sigma intertwines the 1/r-modified SL_2 and Heisenberg
actions with the standard Siegel-Jacobi action, that the 1/r-modified SL_2 transformation
satisfies the exact group action law, that the dropped central phase is integral on r*Z x Z,
and that the unrescaled action differs from the standard action whenever r != 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_342805.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r a b c d p hr
    simp only [OMA.S_mo_342805.rescale, OMA.S_mo_342805.actSL]
    ext
    · rfl
    · rfl
    · field_simp [hr]
  · intro r lam mu p hr
    simp only [OMA.S_mo_342805.rescale, OMA.S_mo_342805.actHeis]
    ext
    · rfl
    · rfl
    · field_simp [hr]
  · intro r a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ p hr hdet1 hdet2 hd2 hd12
    simp only [OMA.S_mo_342805.actSL]
    have hdenom : c₁ * ((a₂ * p.1 + b₂) / (c₂ * p.1 + d₂)) + d₁ =
        ((c₁ * a₂ + d₁ * c₂) * p.1 + (c₁ * b₂ + d₁ * d₂)) / (c₂ * p.1 + d₂) := by
      rw [eq_div_iff hd2, add_mul, mul_assoc, div_mul_cancel₀ _ hd2]
      ring
    have hd1 : c₁ * ((a₂ * p.1 + b₂) / (c₂ * p.1 + d₂)) + d₁ ≠ 0 := by
      rw [hdenom]
      exact div_ne_zero hd12 hd2
    ext
    · dsimp only
      rw [hdenom]
      have htop : a₁ * ((a₂ * p.1 + b₂) / (c₂ * p.1 + d₂)) + b₁ =
          ((a₁ * a₂ + b₁ * c₂) * p.1 + (a₁ * b₂ + b₁ * d₂)) / (c₂ * p.1 + d₂) := by
        rw [eq_div_iff hd2, add_mul, mul_assoc, div_mul_cancel₀ _ hd2]
        ring
      rw [htop, div_div_div_cancel_right₀ hd2]
    · dsimp only
      rw [hdenom, div_div_div_cancel_right₀ hd2]
    · dsimp only
      rw [hdenom]
      set D2 : ℂ := c₂ * p.1 + d₂
      set D12 : ℂ := (c₁ * a₂ + d₁ * c₂) * p.1 + (c₁ * b₂ + d₁ * d₂)
      have hnum : c₂ * D12 + c₁ = (c₁ * a₂ + d₁ * c₂) * D2 := by
        dsimp only [D2, D12]
        linear_combination -c₁ * hdet2
      have hterm :
          c₂ * p.2.1 ^ 2 / (r * D2) +
          c₁ * (p.2.1 / D2) ^ 2 / (r * (D12 / D2)) =
          (c₁ * a₂ + d₁ * c₂) * p.2.1 ^ 2 / (r * D12) := by
        have h1 : c₁ * (p.2.1 / D2) ^ 2 / (r * (D12 / D2)) =
            c₁ * p.2.1 ^ 2 / (r * D2 * D12) := by
          field_simp [hr, hd2, hd12]
        rw [h1]
        have h2 : c₂ * p.2.1 ^ 2 / (r * D2) =
            c₂ * p.2.1 ^ 2 * D12 / (r * D2 * D12) := by
          field_simp [hr, hd2, hd12]
        rw [h2, ← add_div]
        have h3 : c₂ * p.2.1 ^ 2 * D12 + c₁ * p.2.1 ^ 2 =
            (c₁ * a₂ + d₁ * c₂) * p.2.1 ^ 2 * D2 := by
          linear_combination p.2.1 ^ 2 * hnum
        rw [h3]
        field_simp [hr, hd2, hd12]
      linear_combination -hterm
  · intro r k mu hr
    refine ⟨k * mu, ?_⟩
    have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    push_cast
    field_simp [hrC]
  · intro r a b c d p hr hr1 hc hz hd heq
    have h3 := congrArg (fun q : ℂ × ℂ × ℂ => q.2.2) heq
    simp only [OMA.S_mo_342805.actSL] at h3
    have hfrac : c * p.2.1 ^ 2 / (r * (c * p.1 + d)) = c * p.2.1 ^ 2 / (1 * (c * p.1 + d)) := by
      linear_combination -h3
    have hnum : c * p.2.1 ^ 2 ≠ 0 := mul_ne_zero hc (pow_ne_zero 2 hz)
    have hden1 : r * (c * p.1 + d) ≠ 0 := mul_ne_zero hr hd
    have hden2 : 1 * (c * p.1 + d) ≠ 0 := by simpa using hd
    have hcross : c * p.2.1 ^ 2 * (1 * (c * p.1 + d)) = c * p.2.1 ^ 2 * (r * (c * p.1 + d)) := by
      exact (div_eq_div_iff hden1 hden2).mp hfrac
    have hcancel : 1 * (c * p.1 + d) = r * (c * p.1 + d) :=
      mul_left_cancel₀ hnum hcross
    have hr_eq : (1 : ℂ) = r := mul_right_cancel₀ hd hcancel
    exact hr1 hr_eq.symm
