import OMAStatements.S_mo_143633

open AlgebraicGeometry CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143633.main) := by
  intro h
  obtain ⟨Y, g, hg, i, hi, heq⟩ := h ℚ (MvPolynomial ℕ ℚ) (fun M _ _ _ => by
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (MvPolynomial ℕ ℚ) M
    exact ⟨n, f, hf⟩)
  have h1 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial ℕ ℚ)))) := by
    rw [← heq]; infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h1
  have h2 : Algebra.FiniteType ℚ (MvPolynomial ℕ ℚ) := by
    rw [← RingHom.finiteType_algebraMap]; exact h1
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h2
  have h3 := ringKrullDim_le_of_surjective f.toRingHom hf
  have h4 := ringKrullDim_add_enatCard_le_ringKrullDim_mvPolynomial (R := ℚ) ℕ
  have h5 := MvPolynomial.ringKrullDim_of_isNoetherianRing (R := ℚ) (ι := Fin n)
  rw [ringKrullDim_eq_zero_of_field] at h4 h5
  rw [h5] at h3
  have h6 : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) := by
    have := h4.trans h3
    simpa using this
  exact ENat.natCast_ne_top n (top_le_iff.mp (WithBot.coe_le_coe.mp h6))
