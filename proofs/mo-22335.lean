import OMAStatements.S_mo_22335
open OMA.S_mo_22335
open AlgebraicGeometry CategoryTheory

abbrev moRingMap : CommRingCat.of ℝ ⟶ CommRingCat.of ℂ :=
  CommRingCat.ofHom Complex.ofRealHom

lemma moFlat : Flat (Spec.map moRingMap) := by
  exact Flat.instOfSubsingletonCarrierCarrierCommRingCatOfIsIntegral (Spec.map moRingMap)

lemma moSurj : Surjective (Spec.map moRingMap) := by
  exact instSurjectiveOfNonemptyOfSubsingletonCarrierCarrierCommRingCat (Spec.map moRingMap)

lemma moSub : Subsingleton (Spec (CommRingCat.of ℂ)) := by
  change Subsingleton (PrimeSpectrum ℂ)
  infer_instance

lemma moNoRing (h : ℂ →+* ℝ) : False := by
  have he : h Complex.I * h Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  nlinarith [sq_nonneg (h Complex.I)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_22335.main) := by
  intro h
  obtain ⟨g, hg⟩ := h _ _ (Spec.map moRingMap) moFlat moSurj _ (𝟙 _) (by
    intro x x' _
    exact congrArg _ (@Subsingleton.elim _ moSub x x'))
  exact moNoRing (Spec.preimage g).hom
