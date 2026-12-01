import OMAStatements.S_mo_510062

open MvPolynomial OMA.S_mo_510062

private theorem rescale_surjective {K : Type*} [Field K] {n : ℕ} (W : Fin n → Kˣ) :
    Function.Surjective (rescale W) := by
  have h : (rescale W).comp (rescale fun i => (W i)⁻¹) =
      AlgHom.id K (MvPolynomial (Fin n) K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [rescale, ← mul_assoc, ← C_mul]
  intro f
  exact ⟨rescale (fun i => (W i)⁻¹) f, DFunLike.congr_fun h f⟩

/-- The initial forms are the reductions of the integral polynomials in the rescaled ideal.
Normalizing preserves ideal membership, and a polynomial with nonzero reduction is already
normalized. -/
theorem OMA.solution : type_of% @OMA.S_mo_510062.main := by
  intro K _ n v s hs _ _ W _ I
  let a := (rescale W).toRingHom
  let b := MvPolynomial.map (σ := Fin n) v.valuationSubring.subtype
  let r := MvPolynomial.map (σ := Fin n) (IsLocalRing.residue v.valuationSubring)
  let J := (I.map a).comap b
  have hr : Function.Surjective r :=
    MvPolynomial.map_surjective _ IsLocalRing.residue_surjective
  have hset : initialForms v s W I = (J.map r : Set _) := by
    ext p
    change (p = 0 ∨ _) ↔ p ∈ J.map r
    constructor
    · rintro (rfl | ⟨f, hf, c, F, _, hF, _, hred⟩)
      · exact (J.map r).zero_mem
      · apply (Ideal.mem_map_iff_of_surjective r hr).2
        refine ⟨F, ?_, hred⟩
        change b F ∈ I.map a
        rw [show b F = C c * a f from hF]
        exact (I.map a).mul_mem_left _ (Ideal.mem_map_of_mem a hf)
    · intro hp
      by_cases hp₀ : p = 0
      · exact Or.inl hp₀
      obtain ⟨F, hF, hred⟩ := (Ideal.mem_map_iff_of_surjective r hr).1 hp
      change b F ∈ I.map a at hF
      obtain ⟨f, hf, hfb⟩ :=
        (Ideal.mem_map_iff_of_surjective a (rescale_surjective W)).1 hF
      refine Or.inr ⟨f, hf, 1, F, ?_, ?_, ?_, hred⟩
      · rw [map_one, hs]
      · change b F = C (1 : K) * a f
        rw [map_one, one_mul, hfb]
      · obtain ⟨m, hm⟩ : p.support.Nonempty := by simpa using hp₀
        rw [mem_support_iff, ← hred] at hm
        change coeff m (MvPolynomial.map (IsLocalRing.residue v.valuationSubring) F) ≠ 0 at hm
        rw [coeff_map, ne_eq, IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff,
          not_lt] at hm
        exact ⟨m, le_antisymm (coeff m F).property hm⟩
  rw [hset, Ideal.span_eq]
