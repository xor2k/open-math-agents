import OMAStatements.S_mo_500747

/-!
For the affine line, the function on field-valued points that sends zero to one and every
nonzero element to zero commutes with field embeddings. A polynomial inducing it would vanish
at the generic point and hence would vanish at zero as well.
-/

open AlgebraicGeometry CategoryTheory OMA.S_mo_500747

namespace Mo500747

private noncomputable abbrev affineLine (k : Type) [Field k] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))

private theorem affineLine_smooth (k : Type) [Field k] : IsSmoothVariety k (affineLine k) := by
  let s := Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))
  change IsIntegral (Spec (CommRingCat.of (Polynomial k))) ∧
    IsSeparated s ∧ LocallyOfFiniteType s ∧ QuasiCompact s ∧ Smooth s
  have hs : Smooth s := (HasRingHomProperty.Spec_iff (P := @Smooth)).2
    (RingHom.smooth_algebraMap.mpr
      (show Algebra.Smooth k (Polynomial k) from ⟨inferInstance, inferInstance⟩))
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, hs⟩

variable {k L L' : Type} [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L']

private noncomputable def point (x : L) : Pts k L (affineLine k) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) x).toRingHom)) (by
    simp only [affineLine, SpecOver, Over.mk_hom, ← Spec.map_comp]
    congr 1
    ext t
    exact (Polynomial.aeval x).commutes t)

private noncomputable def coordinate (p : Pts k L (affineLine k)) : L :=
  (Spec.preimage p.left).hom Polynomial.X

@[simp] private theorem coordinate_point (x : L) : coordinate (point (k := k) x) = x := by
  simp [coordinate, point]

private theorem coordinate_baseChange (ι : L →ₐ[k] L') (p : Pts k L (affineLine k)) :
    coordinate (specMap ι ≫ p) = ι (coordinate p) := by
  simp [coordinate, specMap, Over.comp_left]

private theorem point_baseChange (ι : L →ₐ[k] L') (x : L) :
    specMap ι ≫ point x = point (ι x) := by
  apply Over.OverMorphism.ext
  simp only [point, specMap, Over.comp_left, Over.homMk_left, ← Spec.map_comp]
  rw [Polynomial.aeval_algHom]
  rfl

private noncomputable def zeroIndicator (x : L) : L := by
  classical
  exact if x = 0 then 1 else 0

private theorem zeroIndicator_natural (ι : L →ₐ[k] L') (x : L) :
    zeroIndicator (ι x) = ι (zeroIndicator x) := by
  by_cases hx : x = 0
  · simp [hx, zeroIndicator]
  · simp [zeroIndicator, hx]

private noncomputable def transform (p : Pts k L (affineLine k)) : Pts k L (affineLine k) :=
  point (zeroIndicator (coordinate p))

private theorem transform_natural (ι : L →ₐ[k] L') (p : Pts k L (affineLine k)) :
    transform (specMap ι ≫ p) = specMap ι ≫ transform p := by
  rw [transform, coordinate_baseChange, zeroIndicator_natural, transform, point_baseChange]

private theorem coordinate_comp_point (f : affineLine k ⟶ affineLine k) (x : L) :
    coordinate (point x ≫ f) =
      Polynomial.aeval x ((Spec.preimage f.left).hom Polynomial.X) := by
  simp [coordinate, point, Over.comp_left]

end Mo500747

open Mo500747 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500747.main) := by
  intro h
  obtain ⟨f, hf⟩ := h ℂ (affineLine ℂ) (affineLine ℂ) (affineLine_smooth ℂ) (affineLine_smooth ℂ)
    (fun _ _ _ p ↦ transform p) (fun _ _ _ _ _ _ ι p ↦ transform_natural ι p)
  let q : Polynomial ℂ := (Spec.preimage f.left).hom Polynomial.X
  have heval (L : Type) [Field L] [Algebra ℂ L] (x : L) :
      zeroIndicator x = Polynomial.aeval x q := by
    simpa [transform, coordinate_comp_point, q] using
      congrArg coordinate (hf L (point x))
  let K := FractionRing (Polynomial ℂ)
  let ι : Polynomial ℂ →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ (Polynomial ℂ) K
  have hinj : Function.Injective ι := IsFractionRing.injective (Polynomial ℂ) K
  have hX : ι Polynomial.X ≠ 0 := by
    simpa only [map_zero] using hinj.ne (Polynomial.X_ne_zero (R := ℂ))
  have hq : q = 0 := hinj (by
    simpa [zeroIndicator, hX, Polynomial.aeval_algHom] using (heval K (ι Polynomial.X)).symm)
  simpa [zeroIndicator, hq] using heval ℂ 0
