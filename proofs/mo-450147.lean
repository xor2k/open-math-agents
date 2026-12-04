import OMAStatements.S_mo_450147
open OMA.S_mo_450147
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace MO450147

abbrev K := ZMod 2
abbrev R := Polynomial K

lemma finite_stalk (Y : LocallyRingedSpace.{0})
    (π : Y ⟶ (Spec (CommRingCat.of K)).toLocallyRingedSpace)
    (U : Opens Y.carrier) (y : Y.carrier) (hy : y ∈ U)
    (hc : IsAffineChart K Y π U) : Finite (Y.presheaf.stalk y) := by
  classical
  rcases hc with ⟨n, V, _, φ, e, he, _⟩
  let φ' := @Homeomorph.toEquiv U V _ (zariski K V) φ
  letI : Finite U := Finite.of_injective φ' φ'.injective
  let I := {W : Opens Y.carrier // W ≤ U ∧ y ∈ W}
  let toSet : I → Set U := fun W => Subtype.val ⁻¹' (W.1 : Set Y.carrier)
  have ht : Function.Injective toSet := by
    intro W W' h
    apply Subtype.ext
    apply le_antisymm
    · intro z hz
      have hh := Set.ext_iff.mp h (⟨z, W.2.1 hz⟩ : U)
      exact hh.mp hz
    · intro z hz
      have hh := Set.ext_iff.mp h (⟨z, W'.2.1 hz⟩ : U)
      exact hh.mpr hz
  letI : Finite I := Finite.of_injective toSet ht
  let B : Opens Y.carrier :=
    ⟨⋂ W : I, (W.1 : Set Y.carrier), isOpen_iInter_of_finite fun W => W.1.isOpen⟩
  have hb : ∀ W : I, B ≤ W.1 := fun W => Set.iInter_subset _ W
  have hyB : y ∈ B := Set.mem_iInter.mpr fun W => W.2.2
  have hBU : B ≤ U := hb ⟨U, le_rfl, hy⟩
  letI : Finite B := Finite.of_injective (fun z : B => (⟨z.1, hBU z.2⟩ : U))
    (fun _ _ h => Subtype.ext (congrArg (fun z : U => z.1) h))
  letI : Finite (Y.presheaf.obj (op B)) := Finite.of_injective (e B hBU) (he B hBU)
  apply Finite.of_surjective (Y.presheaf.germ B y hyB).hom
  intro t
  obtain ⟨W, hyW, s, hs⟩ := Y.presheaf.exists_germ_eq t
  have hBW : B ≤ W := le_trans (hb ⟨W ⊓ U, inf_le_right, ⟨hyW, hy⟩⟩) inf_le_left
  refine ⟨(Y.presheaf.map (homOfLE hBW).op).hom s, ?_⟩
  rw [TopCat.Presheaf.germ_res_apply, hs]

lemma infinite_stalk (x : PrimeSpectrum R) :
    Infinite ((Spec (CommRingCat.of R)).presheaf.stalk x) := by
  letI : x.asIdeal.IsPrime := x.isPrime
  let e := StructureSheaf.stalkIso R x
  have h : Function.Injective (algebraMap R (Localization.AtPrime x.asIdeal)) := by
    apply IsLocalization.injective (M := x.asIdeal.primeCompl)
    intro a ha
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun hm => ha (hm ▸ x.asIdeal.zero_mem))
  letI : Algebra R ((structurePresheafInCommRingCat R).stalk x) :=
    StructureSheaf.instAlgebraCarrierStalkCommRingCatStructurePresheafInCommRingCat x
  let e' := e.toEquiv
  exact Infinite.of_injective _ (e'.injective.comp h)

end MO450147

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450147.main) := by
  classical
  open MO450147 in
  intro H
  let X := Spec (CommRingCat.of R)
  let f : X ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* R))
  have hf : LocallyOfFiniteType f := by
    unfold f
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    change (Polynomial.C : K →+* R).FiniteType
    rw [← Polynomial.algebraMap_eq, RingHom.finiteType_algebraMap]
    infer_instance
  obtain ⟨Y, j, _, hrange, hstalk, _, hchart⟩ :=
    H K X f (by infer_instance) hf (by dsimp [f]; infer_instance)
  let s : Spec (CommRingCat.of K) ⟶ X :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))
  have hs : s ≫ f = 𝟙 _ := by
    dsimp [s, f]
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    exact Polynomial.eval_C
  let p : Spec (CommRingCat.of K) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
  obtain ⟨y, _⟩ : s.base p ∈ Set.range (fun y : Y.carrier => j.base y) := by
    rw [hrange]
    exact ⟨s, hs, p, rfl⟩
  obtain ⟨U, hy, hU⟩ := hchart y
  letI : Finite (Y.presheaf.stalk y) := finite_stalk Y _ U y hy hU
  letI : IsIso (LocallyRingedSpace.Hom.stalkMap j y) := hstalk y
  letI : Infinite (X.presheaf.stalk (j.base y)) := infinite_stalk (j.base y)
  letI : Finite (X.presheaf.stalk (j.base y)) :=
    Finite.of_injective _ (Iso.commRingCatIsoToRingEquiv (asIso
      (LocallyRingedSpace.Hom.stalkMap j y))).injective
  exact not_finite (X.presheaf.stalk (j.base y))
