import OMAStatements.S_mo_393032

open OMA.S_mo_393032

open CategoryTheory CategoryTheory.Limits Opposite

universe u

lemma big_field (ι : Type u) (Q : ι → CommRingCat.{u}) :
    ∃ (R K : CommRingCat.{u}) (f g : R ⟶ K), f ≠ g ∧ ∀ (i : ι) (h : K ⟶ Q i), f ≫ h = g ≫ h := by
  classical
  let S : Type u := Set (Σ i, (Q i : Type u))
  let K : Type u := FractionRing (MvPolynomial S ℚ)
  have hK : Cardinal.mk S ≤ Cardinal.mk K := by
    refine Cardinal.mk_le_of_injective (f := fun s => algebraMap (MvPolynomial S ℚ) K (MvPolynomial.X s)) ?_
    intro a b hab
    exact MvPolynomial.X_injective (IsFractionRing.injective (MvPolynomial S ℚ) K hab)
  let R : Type u := MvPolynomial PUnit.{u+1} (ULift.{u} ℤ)
  let f : R →+* K := MvPolynomial.eval₂Hom ((Int.castRingHom K).comp ULift.ringEquiv.toRingHom) (fun _ => 0)
  let g : R →+* K := MvPolynomial.eval₂Hom ((Int.castRingHom K).comp ULift.ringEquiv.toRingHom) (fun _ => 1)
  refine ⟨CommRingCat.of R, CommRingCat.of K, CommRingCat.ofHom f, CommRingCat.ofHom g, ?_, ?_⟩
  · intro hfg
    have h1 : f = g := congrArg CommRingCat.Hom.hom hfg
    have h2 := congrArg (fun φ : R →+* K => φ (MvPolynomial.X PUnit.unit)) h1
    simp only [f, g] at h2
    erw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X'] at h2
    exact zero_ne_one h2
  · intro i h
    rcases subsingleton_or_nontrivial (Q i) with hs | hn
    · apply CommRingCat.hom_ext
      exact RingHom.ext fun x => Subsingleton.elim _ _
    · exfalso
      have hinj : Function.Injective (h.hom : K →+* Q i) := RingHom.injective _
      have h1 : Cardinal.mk K ≤ Cardinal.mk (Q i) := Cardinal.mk_le_of_injective hinj
      have h2 : Cardinal.mk (Q i) ≤ Cardinal.mk (Σ i, (Q i : Type u)) :=
        Cardinal.mk_le_of_injective (f := Sigma.mk (β := fun i => (Q i : Type u)) i) sigma_mk_injective
      have h3 : Cardinal.mk (Σ i, (Q i : Type u)) < Cardinal.mk S := by
        rw [Cardinal.mk_set]
        exact Cardinal.cantor _
      exact absurd (hK.trans (h1.trans h2)) (not_le.mpr h3)

theorem OMA.solution : type_of% @OMA.S_mo_393032.main := by
  refine ⟨big_field, ?_⟩
  intro κ hκ hacc
  obtain ⟨P, hP, hgen⟩ := hacc.toHasCardinalFilteredGenerator.exists_generator
  obtain ⟨P₀, hsmall, _, hle⟩ := ObjectProperty.EssentiallySmall.exists_small_le P
  let ι := Shrink (Subtype P₀)
  let Q : ι → CommRingCat := fun i => ((equivShrink (Subtype P₀)).symm i).1.unop
  obtain ⟨R, K, f, g, hne, h⟩ := big_field ι Q
  obtain ⟨J, _, _, ⟨pres⟩⟩ := hgen.exists_colimitsOfShape (op K)
  apply hne
  have key : f.op = g.op := by
    apply pres.isColimit.hom_ext
    intro j
    obtain ⟨Y, hY, ⟨e⟩⟩ := hle _ (pres.prop_diag_obj j)
    let i : ι := equivShrink (Subtype P₀) ⟨Y, hY⟩
    have hQ : Q i = Y.unop := by simp [Q, i]
    have h1 := h i ((e.inv ≫ pres.ι.app j).unop ≫ eqToHom hQ.symm)
    have h2 : f ≫ (e.inv ≫ pres.ι.app j).unop = g ≫ (e.inv ≫ pres.ι.app j).unop := by
      rw [← cancel_mono (eqToHom hQ.symm)]
      simpa only [Category.assoc] using h1
    have h3 := congrArg Quiver.Hom.op h2
    simp only [op_comp, Quiver.Hom.op_unop, Category.assoc] at h3
    rw [← cancel_epi e.inv]
    simpa only [Category.assoc] using h3
  exact Quiver.Hom.op_inj key
