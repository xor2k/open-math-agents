import OMAStatements.S_mo_479363

open CategoryTheory Limits Pretriangulated

universe v u

theorem OMA.solution : type_of% @OMA.S_mo_479363.main := by
  intro C _ _ _ _ _ _ _ P _ F _ _ hFP
  have hinv : P.trW.IsInvertedBy (F ⋙ P.trW.Q) := by
    rintro X Y f ⟨Z, g, h, hT, hZ⟩
    have hFZ : P (F.obj Z) := hFP Z hZ
    have hFT : F.mapTriangle.obj (Triangle.mk f g h) ∈ distTriang C :=
      F.map_distinguished _ hT
    have hF_trW : P.trW (F.map f) :=
      ⟨F.obj Z, F.map g, F.map h ≫ (F.commShiftIso 1).hom.app X, hFT, hFZ⟩
    exact Localization.inverts P.trW.Q P.trW (F.map f) hF_trW
  let F' : P.trW.Localization ⥤ P.trW.Localization :=
    Localization.lift (F ⋙ P.trW.Q) hinv P.trW.Q
  let e : P.trW.Q ⋙ F' ≅ F ⋙ P.trW.Q :=
    Localization.Lifting.iso P.trW.Q P.trW (F ⋙ P.trW.Q) F'
  let hCS : F'.CommShift ℤ :=
    Functor.commShiftOfLocalization P.trW.Q P.trW ℤ (F ⋙ P.trW.Q) F'
  have heCS : NatTrans.CommShift e.hom ℤ :=
    NatTrans.commShift_iso_hom_of_localization P.trW.Q P.trW ℤ (F ⋙ P.trW.Q) F'
  have : P.trW.Q.mapArrow.EssSurj := Localization.essSurj_mapArrow P.trW.Q P.trW
  have hTri : F'.IsTriangulated :=
    Functor.isTriangulated_of_precomp_iso e
  exact ⟨F', hCS, hTri, e, heCS, fun T hT => F'.map_distinguished T hT⟩
