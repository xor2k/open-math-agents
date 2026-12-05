import OMAStatements.S_mo_291758

theorem OMA.solution : type_of% @OMA.S_mo_291758.main := by
  intro X₁ Y₁ CX CY pull push hleft m hm L D hD
  constructor
  · rintro ⟨E, rfl⟩
    rw [hleft E]
    exact E.property
  · intro hmem
    let E : CX := ⟨push (L : Y₁ →₀ ℤ), hmem⟩
    have hpush : m • push (L : Y₁ →₀ ℤ) = (D : X₁ →₀ ℤ) := by
      rw [← map_nsmul]
      change push ((m • L : CY) : Y₁ →₀ ℤ) = (D : X₁ →₀ ℤ)
      rw [hD, hleft D]
    have hmE : m • E = D := Subtype.ext hpush
    refine ⟨E, nsmul_right_injective (Nat.ne_of_gt hm) ?_⟩
    calc
      m • pull E = pull (m • E) := (pull.map_nsmul m E).symm
      _ = pull D := congrArg pull hmE
      _ = m • L := hD.symm
