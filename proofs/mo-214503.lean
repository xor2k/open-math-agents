import OMAStatements.S_mo_214503

open CategoryTheory AlgebraicGeometry Set
open OMA.S_mo_214503

private lemma generic_dense : DenseRange generic := by
  change DenseRange (PrimeSpectrum.comap (Int.castRingHom ℚ))
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot (Int.castRingHom ℚ)).mp
      (Int.cast_injective (α := ℚ))]
  exact bot_le

private lemma line_hom_eq_of_generic {f g : base ⟶ line}
    (h : generic ≫ f = generic ≫ g) : f = g := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective g
  let i := CommRingCat.ofHom (Int.castRingHom ℚ)
  have : Mono i := ConcreteCategory.mono_of_injective i (Int.cast_injective (α := ℚ))
  have hcomp : φ ≫ i = ψ ≫ i :=
    Spec.map_injective (by simpa only [Spec.map_comp, i, generic] using h)
  exact congrArg Spec.map ((cancel_mono i).mp hcomp)

theorem OMA.solution : type_of% @OMA.S_mo_214503.main := by
  intro X p j₀ j₁ hj₀ hj₁ hp hcover hdisjoint
  refine ⟨origin ≫ j₀, ⟨?_, rfl⟩, ?_⟩
  · rw [Category.assoc, hp, origin, lineProjection, ← Spec.map_comp, Spec.map_eq_id]
    apply CommRingCat.hom_ext
    exact Subsingleton.elim _ _
  · intro s hs
    have havoid (x : base) : s x ∉ range j₁ := by
      intro hx
      have hopen : IsOpen (s ⁻¹' range j₁) :=
        (IsOpenImmersion.isOpen_range j₁).preimage s.continuous
      obtain ⟨q, hq⟩ := generic_dense.exists_mem_open hopen ⟨x, hx⟩
      apply Set.disjoint_left.mp hdisjoint (mem_range_self q)
      simpa only [mem_preimage, ← Scheme.Hom.comp_apply, hs.2] using hq
    have hfactor : range s ⊆ range j₀ := by
      rintro _ ⟨x, rfl⟩
      have hx : s x ∈ range j₀ ∪ range j₁ := by rw [hcover]; trivial
      exact hx.resolve_right (havoid x)
    let t : base ⟶ line := IsOpenImmersion.lift j₀ s hfactor
    have ht : t ≫ j₀ = s := IsOpenImmersion.lift_fac _ _ _
    have ht₀ : generic ≫ t = generic ≫ origin := by
      rw [← cancel_mono j₀, Category.assoc, ht, Category.assoc]
      exact hs.2
    rw [← ht, line_hom_eq_of_generic ht₀]
