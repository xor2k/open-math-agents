import OMAStatements.S_mo_351244

/-!
# Proof for mo-351244
-/

open OMA.S_mo_351244 PowerSeries MvPolynomial

private lemma coeff_evenPart (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (evenPart f) = (2 : ℚ)⁻¹ * (coeff n f + (-1 : ℚ) ^ n * coeff n f) := by
  simp [evenPart, map_smul, map_add, PowerSeries.coeff_rescale]
  ring

private lemma coeff_oddPart (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (oddPart f) = (2 : ℚ)⁻¹ * (coeff n f - (-1 : ℚ) ^ n * coeff n f) := by
  simp [oddPart, map_smul, map_sub, PowerSeries.coeff_rescale]

theorem OMA.solution : type_of% @OMA.S_mo_351244.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Odd Bernoulli numbers vanish for k >= 1
    intro k hk
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hne : 1 < 2 * k + 1 := by omega
    exact bernoulli_eq_zero_of_odd hodd hne
  · -- (2) Parity projection on Q⟦X⟧
    intro f
    have hadd : evenPart f + oddPart f = f := by
      ext n
      rw [map_add, coeff_evenPart, coeff_oddPart]
      ring
    have heven_odd : ∀ k : ℕ, coeff (2 * k + 1) (evenPart f) = 0 := by
      intro k
      rw [coeff_evenPart, pow_add, pow_mul]
      norm_num
    have heven_even : ∀ k : ℕ, coeff (2 * k) (evenPart f) = coeff (2 * k) f := by
      intro k
      rw [coeff_evenPart, pow_mul]
      norm_num
      ring
    have hodd_even : ∀ k : ℕ, coeff (2 * k) (oddPart f) = 0 := by
      intro k
      rw [coeff_oddPart, pow_mul]
      norm_num
    have hodd_odd : ∀ k : ℕ, coeff (2 * k + 1) (oddPart f) = coeff (2 * k + 1) f := by
      intro k
      rw [coeff_oddPart, pow_add, pow_mul]
      norm_num
      ring
    have hidem : evenPart (evenPart f) = evenPart f := by
      ext n
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h2k : k + k = 2 * k := by ring
        rw [h2k, coeff_evenPart, pow_mul]
        norm_num
        ring
      · rw [coeff_evenPart, pow_add, pow_mul]
        norm_num
        exact (heven_odd k).symm
    exact ⟨hadd, hidem, heven_odd, heven_even, hodd_even, hodd_odd⟩
  · -- (3) Complementary idempotent Q-algebra retractions on Q[z_2, z_3, z_5, ...]
    let πAT : MvPolynomial (Option ℕ) ℚ →ₐ[ℚ] MvPolynomial (Option ℕ) ℚ :=
      MvPolynomial.aeval (fun o => match o with | none => MvPolynomial.X none | some _ => 0)
    let πsv : MvPolynomial (Option ℕ) ℚ →ₐ[ℚ] MvPolynomial (Option ℕ) ℚ :=
      MvPolynomial.aeval (fun o => match o with | none => 0 | some k => MvPolynomial.X (some k))
    have hAT_none : πAT (MvPolynomial.X none) = MvPolynomial.X none := by simp [πAT]
    have hAT_some : ∀ k : ℕ, πAT (MvPolynomial.X (some k)) = 0 := by intro k; simp [πAT]
    have hsv_none : πsv (MvPolynomial.X none) = 0 := by simp [πsv]
    have hsv_some : ∀ k : ℕ, πsv (MvPolynomial.X (some k)) = MvPolynomial.X (some k) := by
      intro k; simp [πsv]
    have hAT_idem : πAT.comp πAT = πAT := by
      apply MvPolynomial.algHom_ext
      intro o
      cases o <;> simp [πAT]
    have hsv_idem : πsv.comp πsv = πsv := by
      apply MvPolynomial.algHom_ext
      intro o
      cases o <;> simp [πsv]
    let eps : MvPolynomial (Option ℕ) ℚ →ₐ[ℚ] ℚ := MvPolynomial.aeval (fun _ => (0 : ℚ))
    have heps : ∀ g : MvPolynomial (Option ℕ) ℚ, eps g = MvPolynomial.constantCoeff g := by
      intro g
      have h : eps.toRingHom = MvPolynomial.constantCoeff := by
        apply MvPolynomial.ringHom_ext
        · intro c
          change MvPolynomial.aeval (fun _ : Option ℕ => (0 : ℚ)) (MvPolynomial.C c) =
            MvPolynomial.constantCoeff (MvPolynomial.C c)
          simp [MvPolynomial.constantCoeff_C]
        · intro o
          change MvPolynomial.aeval (fun _ : Option ℕ => (0 : ℚ)) (MvPolynomial.X o) =
            MvPolynomial.constantCoeff (MvPolynomial.X o)
          simp [MvPolynomial.constantCoeff_X]
      exact congrArg (fun φ => φ g) h
    have haug : πAT.comp πsv = (Algebra.ofId ℚ (MvPolynomial (Option ℕ) ℚ)).comp eps := by
      apply MvPolynomial.algHom_ext
      intro o
      cases o <;> simp [πAT, πsv, eps]
    have haug2 : πsv.comp πAT = (Algebra.ofId ℚ (MvPolynomial (Option ℕ) ℚ)).comp eps := by
      apply MvPolynomial.algHom_ext
      intro o
      cases o <;> simp [πAT, πsv, eps]
    refine ⟨πAT, πsv, hAT_idem, hsv_idem, hAT_none, hAT_some, hsv_none, hsv_some, ?_, ?_⟩
    · intro g
      rw [← heps g]
      exact congrArg (fun f => f g) haug
    · intro g
      rw [← heps g]
      exact congrArg (fun f => f g) haug2
