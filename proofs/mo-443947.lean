import OMAStatements.S_mo_443947

open OMA.S_mo_443947
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_443947.main := by
  intro I J _ _ f F
  let adj := f.op.ranAdjunction (Type _)
  let R := f.op.ran.obj F
  let T : CostructuredArrow (fstar f) F :=
    CostructuredArrow.mk ((adj.homEquiv R F).symm (𝟙 R))
  have hT : (ranCocone f F).ι.app T = 𝟙 R :=
    (adj.homEquiv R F).apply_symm_apply _
  let homToT (X : CostructuredArrow (fstar f) F) : X ⟶ T :=
    CostructuredArrow.homMk ((adj.homEquiv X.left F) X.hom) (by
      apply (adj.homEquiv X.left F).injective
      rw [adj.homEquiv_naturality_left]
      change _ ≫ (ranCocone f F).ι.app T = _
      rw [hT]
      exact Category.comp_id _)
  constructor
  · refine ⟨{ desc := fun s => s.ι.app T, fac := ?_, uniq := ?_ }⟩
    · intro s X
      have h := s.ι.naturality (homToT X)
      change (ranCocone f F).ι.app X ≫ s.ι.app T = s.ι.app X ≫ 𝟙 s.pt at h
      exact h.trans (Category.comp_id _)
    · intro s m hm
      have h := hm T
      rw [hT] at h
      exact (Category.id_comp m).symm.trans h
  · have h : (Functor.RightExtension.mk R (f.op.ranCounit.app F)).IsPointwiseRightKanExtension :=
      Functor.isPointwiseRightKanExtensionOfIsRightKanExtension R (f.op.ranCounit.app F)
    intro j
    exact ⟨h j⟩
