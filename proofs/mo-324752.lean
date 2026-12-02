import OMAStatements.S_mo_324752
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.PowerSeries.Inverse

open CategoryTheory CategoryTheory.Abelian
open scoped PowerSeries

universe u

/-- The free summand contributes the zero associated prime, while the first Ext
group is killed by the nonzero element defining the cyclic summand. -/
private theorem counterexample (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (a : R) (ha : a ≠ 0) (hna : ¬ IsUnit a) :
    let M := (R ⧸ Ideal.span {a}) × R
    projectiveDimension (ModuleCat.of R M) = (1 : WithBot ℕ∞) ∧
      ¬ associatedPrimes R M ⊆
        associatedPrimes R (Ext (ModuleCat.of R M) (ModuleCat.of R R) 1) := by
  let I : Ideal R := Ideal.span {a}
  let M := (R ⧸ I) × R
  let q : R →ₗ[R] R ⧸ I := (Ideal.Quotient.mkₐ R I).toLinearMap
  let f : R →ₗ[R] R × R := (a • LinearMap.id).prod 0
  let g : R × R →ₗ[R] M := q.prodMap LinearMap.id
  have hq (x : R) : q x = 0 ↔ x ∈ I := Ideal.Quotient.eq_zero_iff_mem
  have hf : Function.Injective f := by
    intro x y h
    exact mul_left_cancel₀ ha (congrArg Prod.fst h)
  have hg : Function.Surjective g := by
    rintro ⟨x, y⟩
    obtain ⟨r, hr⟩ := Ideal.Quotient.mkₐ_surjective R I x
    exact ⟨(r, y), Prod.ext hr rfl⟩
  have hex : Function.Exact f g := by
    rintro ⟨x, y⟩
    change (q x, y) = (0, 0) ↔ ∃ r, (a * r, 0) = (x, y)
    simp only [Prod.mk.injEq, hq, I, Ideal.mem_span_singleton, dvd_def]
    constructor
    · rintro ⟨⟨r, hr⟩, rfl⟩
      exact ⟨r, hr.symm, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨r, hr.symm⟩, rfl⟩
  let S := ModuleCat.shortComplexOfCompEqZero f g hex.linearMap_comp_eq_zero
  have hs : S.ShortExact := ModuleCat.shortComplex_shortExact S hex hf hg
  have h₁ : Projective S.X₁ := inferInstanceAs (Projective (ModuleCat.of R R))
  have h₂ : Projective S.X₂ := inferInstanceAs (Projective (ModuleCat.of R (R × R)))
  constructor
  · change projectiveDimension S.X₃ = (1 : WithBot ℕ∞)
    apply le_antisymm
    · exact (projectiveDimension_le_iff S.X₃ 1).mpr
        (hs.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance)
    · apply (projectiveDimension_ge_iff S.X₃ 1).mpr
      intro h
      have hz : Subsingleton (Ext S.X₃ S.X₁ 1) := HasProjectiveDimensionLT.subsingleton S.X₃ 1 1 le_rfl S.X₁
      -- adapted from `extends_of_ext_one` in AuslanderReiten.auslander_reiten.variants.commutative.R1.H3.lean
      obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₁ hs S.X₁ (Ext.mk₀ (𝟙 S.X₁))
        (show 1 + 0 = 1 by rfl) (Subsingleton.eq_zero _)
      obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective S.X₂ S.X₁).surjective v
      rw [Ext.mk₀_comp_mk₀, (Ext.mk₀_bijective _ _).injective.eq_iff] at hv
      have hb := congrArg (fun k : S.X₁ ⟶ S.X₁ => k.hom (1 : R)) hv
      change b.hom (a * 1, 0) = 1 at hb
      have hsm := b.hom.map_smul a (1, 0)
      change b.hom (a * 1, a * 0) = a * b.hom (1, 0) at hsm
      rw [mul_zero] at hsm
      exact hna (IsUnit.of_mul_eq_one _ (hsm.symm.trans hb))
  · intro h
    have hassoc : (⊥ : Ideal R) ∈ associatedPrimes R M := by
      refine isAssociatedPrime_iff.mpr ⟨Ideal.isPrime_bot, ⟨(0, 1), ?_⟩⟩
      ext x
      simp [Submodule.mem_colon_singleton, M]
    -- adapted from `ext_one_of_extends` in AuslanderReiten.auslander_reiten.variants.commutative.R1.H3.lean
    have hkill (e : Ext S.X₃ S.X₁ 1) : a • e = 0 := by
      have : Subsingleton (Ext S.X₂ S.X₁ 1) := Ext.subsingleton_of_projective _ _ 0
      obtain ⟨z, rfl⟩ :=
        Ext.contravariant_sequence_exact₃ hs S.X₁ e (Subsingleton.eq_zero _) (add_zero 1)
      obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective S.X₁ S.X₁).surjective z
      let b' : S.X₂ ⟶ S.X₁ := ModuleCat.ofHom (b.hom.comp (LinearMap.fst R R R))
      have heq : a • b = S.f ≫ b' := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change a • b x = b (a * x)
        exact (b.hom.map_smul a x).symm
      rw [← Ext.comp_smul, ← Ext.mk₀_smul, heq, ← Ext.mk₀_comp_mk₀]
      exact hs.extClass_comp_assoc _
    obtain ⟨_, e, he⟩ := isAssociatedPrime_iff.mp (h hassoc)
    have ha' : a ∈ (⊥ : Ideal R) := by
      rw [he, Submodule.mem_colon_singleton]
      simpa using hkill e
    exact ha ha'

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324752.main) := by
  intro h
  let R := (ULift ℚ)⟦X⟧
  let a : R := PowerSeries.X
  have hna : ¬ IsUnit a := PowerSeries.X_irreducible.not_isUnit
  obtain ⟨hd, hn⟩ := counterexample R a PowerSeries.X_ne_zero hna
  exact hn (h R ((R ⧸ Ideal.span {a}) × R) 1 hd)
