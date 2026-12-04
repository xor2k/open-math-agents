import OMAStatements.S_arxiv_2403_17906

open OMA.S_arxiv_2403_17906

lemma OMA.spectral_expansion (A : Matrix (Fin 2) (Fin 2) ℂ) (u v w μ : ℂ) :
    spectral A u v w μ =
      (Complex.I * u - (w / (2 * (Real.pi : ℂ) * Complex.I)) * A 0 0 - μ) *
      (Complex.I * v - (w / (2 * (Real.pi : ℂ) * Complex.I)) * A 1 1 - μ) -
      (-(w / (2 * (Real.pi : ℂ) * Complex.I) * A 0 1)) *
      (-(w / (2 * (Real.pi : ℂ) * Complex.I) * A 1 0)) := by
  rw [spectral, Matrix.det_fin_two]
  simp [Matrix.sub_apply, Matrix.smul_apply]

lemma OMA.spectral_rescale (A : Matrix (Fin 2) (Fin 2) ℂ) (u v w μ : ℂ)
    (h : v - u ≠ 0) :
    spectral A u v w μ =
      (v - u)^2 * spectral A 0 1 (w / (v - u)) ((μ - Complex.I * u) / (v - u)) := by
  simp only [OMA.spectral_expansion, mul_zero, mul_one, div_eq_mul_inv]
  generalize (2 * (Real.pi : ℂ) * Complex.I)⁻¹ = c
  field_simp [h]
  ring

lemma OMA.spectral_affine (u d : ℂ) (hd : d ≠ 0) :
    ∃ φ : (ℂ × ℂ) ≃ᵃ[ℂ] (ℂ × ℂ),
      ∀ p, φ p = (p.1 / d, (p.2 - Complex.I * u) / d) := by
  let φ : (ℂ × ℂ) ≃ᵃ[ℂ] (ℂ × ℂ) := {
    toEquiv := {
      toFun := fun p => (p.1 / d, (p.2 - Complex.I * u) / d)
      invFun := fun p => (p.1 * d, p.2 * d + Complex.I * u)
      left_inv := by
        intro p
        apply Prod.ext
        · exact div_mul_cancel₀ p.1 hd
        · change (p.2 - Complex.I * u) / d * d + Complex.I * u = p.2
          rw [div_mul_cancel₀ _ hd, sub_add_cancel]
      right_inv := by
        intro p
        apply Prod.ext
        · exact mul_div_cancel_right₀ p.1 hd
        · change (p.2 * d + Complex.I * u - Complex.I * u) / d = p.2
          rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hd] }
    linear := {
      toFun := fun p => (p.1 / d, p.2 / d)
      invFun := fun p => (p.1 * d, p.2 * d)
      left_inv := by
        intro p
        exact Prod.ext (div_mul_cancel₀ p.1 hd) (div_mul_cancel₀ p.2 hd)
      right_inv := by
        intro p
        exact Prod.ext (mul_div_cancel_right₀ p.1 hd) (mul_div_cancel_right₀ p.2 hd)
      map_add' := by
        intro p q
        exact Prod.ext (add_div p.1 q.1 d) (add_div p.2 q.2 d)
      map_smul' := by
        intro c p
        apply Prod.ext <;> simp [smul_eq_mul, div_eq_mul_inv, mul_assoc] }
    map_vadd' := by
      intro q p
      change ((p.1 + q.1) / d, (p.2 + q.2 - Complex.I * u) / d) =
        (p.1 / d + q.1 / d, p.2 / d + (q.2 - Complex.I * u) / d)
      simp only [add_sub_assoc, add_div] }
  exact ⟨φ, fun _ => rfl⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_17906.main := by
  intro A u v huv
  have hd : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  obtain ⟨φ, hφ⟩ := OMA.spectral_affine u (v - u) hd
  have hmem (p : ℂ × ℂ) : φ p ∈ curve A 0 1 ↔ p ∈ curve A u v := by
    change (φ p).1 ≠ 0 ∧ spectral A 0 1 (φ p).1 (φ p).2 = 0 ↔
      p.1 ≠ 0 ∧ spectral A u v p.1 p.2 = 0
    rw [hφ, OMA.spectral_rescale A u v p.1 p.2 hd]
    simp [hd]
  refine ⟨φ, hφ, ?_⟩
  refine ⟨fun p hp => (hmem p).2 hp, φ.injective.injOn, ?_⟩
  intro q hq
  obtain ⟨p, hp⟩ := φ.surjective q
  exact ⟨p, (hmem p).1 (hp ▸ hq), hp⟩
