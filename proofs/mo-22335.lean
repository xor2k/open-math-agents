import OMAStatements.S_mo_22335
open AlgebraicGeometry CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_22335.main) := by
  intro h
  let φ : CommRingCat.of ℝ ⟶ CommRingCat.of ℂ := CommRingCat.ofHom (algebraMap ℝ ℂ)
  have hff : φ.hom.FaithfullyFlat := by
    show (algebraMap ℝ ℂ).FaithfullyFlat
    rw [RingHom.FaithfullyFlat]
    convert (inferInstance : Module.FaithfullyFlat ℝ ℂ)
  obtain ⟨hf, hs⟩ := (flat_and_surjective_SpecMap_iff φ).2 hff
  obtain ⟨g, -⟩ := h _ _ (Spec.map φ) hf hs _ (𝟙 _) (fun _ _ _ => Subsingleton.elim _ _)
  let ψ : ℂ →+* ℝ := (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom.hom.comp
    (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)
  have h1 : ψ Complex.I * ψ Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  nlinarith [mul_self_nonneg (ψ Complex.I)]
