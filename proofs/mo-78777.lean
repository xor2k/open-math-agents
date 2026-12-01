import OMAStatements.S_mo_78777

/-!
The two coordinate functions identify conjugate pairs with the real plane.
The Nullstellensatz turns a finite set of values in each coordinate into two products
in the radical, and the roots of those products bound the zero locus by a finite grid.
-/

open MvPolynomial OMA.S_mo_78777

-- adapted from `vanishes_iff` in mo-440660.lean
private theorem realFactorProduct_mem_radical_iff
    (J : Ideal (MvPolynomial (Fin 2) ℂ)) (q : MvPolynomial (Fin 2) ℂ) (s : Finset ℝ) :
    realFactorProduct q s ∈ J.radical ↔
      ∀ z ∈ zeroLocus ℂ J, ∃ r ∈ s, aeval z q = (r : ℂ) := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
  simp only [realFactorProduct, map_prod, map_sub, aeval_C, Algebra.algebraMap_self_apply,
    Finset.prod_eq_zero_iff, sub_eq_zero]

private theorem coordinates_of_conjugate {z : Fin 2 → ℂ} (h : z 0 = star (z 1)) :
    aeval z symmetricCoordinate = ((z 0).re : ℂ) ∧
      aeval z antisymmetricCoordinate = ((z 0).im : ℂ) := by
  have h' : z 1 = star (z 0) := by rw [h, star_star]
  constructor
  · simp [symmetricCoordinate, h', Complex.add_conj]
  · simp [antisymmetricCoordinate, h', Complex.sub_conj]
    field_simp [Complex.I_ne_zero]
    simp [Complex.I_sq]

private theorem reconstruct_point (z : Fin 2 → ℂ) :
    z = ![aeval z symmetricCoordinate + aeval z antisymmetricCoordinate * Complex.I,
          aeval z symmetricCoordinate - aeval z antisymmetricCoordinate * Complex.I] := by
  funext i
  fin_cases i <;>
    simp only [symmetricCoordinate, antisymmetricCoordinate, map_mul, map_add, map_sub, aeval_C, aeval_X,
      Algebra.algebraMap_self_apply] <;>
    field_simp [Complex.I_ne_zero] <;> ring_nf <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_78777.main := by
  classical
  intro p
  constructor
  · rintro ⟨hfinite, hconj⟩
    refine ⟨hfinite.toFinset.image (fun z => (z 0).re),
      hfinite.toFinset.image (fun z => (z 0).im),
      (realFactorProduct_mem_radical_iff _ _ _).mpr ?_,
      (realFactorProduct_mem_radical_iff _ _ _).mpr ?_⟩
    · intro z hz
      exact ⟨(z 0).re, Finset.mem_image_of_mem _ (hfinite.mem_toFinset.mpr hz),
        (coordinates_of_conjugate (hconj z hz)).1⟩
    · intro z hz
      exact ⟨(z 0).im, Finset.mem_image_of_mem _ (hfinite.mem_toFinset.mpr hz),
        (coordinates_of_conjugate (hconj z hz)).2⟩
  · rintro ⟨s, t, hs, ht⟩
    have hgrid : ∀ z ∈ zeroLocus ℂ (swappedIdeal p), ∃ a ∈ s, ∃ b ∈ t,
        z = ![(a : ℂ) + b * Complex.I, (a : ℂ) - b * Complex.I] := by
      intro z hz
      obtain ⟨a, ha, ha'⟩ := (realFactorProduct_mem_radical_iff _ _ _).mp hs z hz
      obtain ⟨b, hb, hb'⟩ := (realFactorProduct_mem_radical_iff _ _ _).mp ht z hz
      exact ⟨a, ha, b, hb, by simpa only [ha', hb'] using reconstruct_point z⟩
    constructor
    · apply (Set.Finite.image2
        (fun a b : ℝ => ![(a : ℂ) + b * Complex.I, (a : ℂ) - b * Complex.I])
        s.finite_toSet t.finite_toSet).subset
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := hgrid z hz
      exact ⟨a, ha, b, hb, rfl⟩
    · intro z hz
      obtain ⟨a, _, b, _, rfl⟩ := hgrid z hz
      simp
