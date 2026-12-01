import OMAStatements.S_mo_392414

open Module

theorem OMA.solution : type_of% @OMA.S_mo_392414.main := by
  classical
  intro E F _ _ _ _ _ _ D hD sourceVolume targetVolume hSource hTarget
  obtain ⟨P, hP⟩ := D.ker.exists_isCompl
  let projection := D.ker.projectionOnto P hP
  have hKernel (k : D.ker) : D (k : E) = 0 := LinearMap.mem_ker.mp k.property
  have hProjection (k : D.ker) : projection (k : E) = k :=
    Submodule.projectionOnto_apply_left hP k
  let split : E ≃ₗ[ℝ] F × D.ker :=
    D.equivProdOfSurjectiveOfIsCompl projection (LinearMap.range_eq_top.mpr hD)
      (Submodule.range_projectionOnto hP)
      (by simpa only [projection, Submodule.ker_projectionOnto] using hP)
  let bF := finBasis ℝ F
  let bK := finBasis ℝ D.ker
  let bE := (bF.prod bK).map split.symm
  have hRepr (x : E) : bE.repr x = (bF.prod bK).repr (D x, projection x) := by
    change (bF.prod bK).repr (split.symm.symm x) = (bF.prod bK).repr (split x)
    simp only [LinearEquiv.symm_symm]
  have hSourceValue : sourceVolume bE ≠ 0 :=
    (sourceVolume.map_basis_ne_zero_iff bE).mpr hSource
  have hTargetValue : targetVolume bF ≠ 0 :=
    (targetVolume.map_basis_ne_zero_iff bF).mpr hTarget
  let fibreVolume := (sourceVolume bE / targetVolume bF) • bK.det
  have hFibre : fibreVolume ≠ 0 :=
    smul_ne_zero (div_ne_zero hSourceValue hTargetValue) bK.det_ne_zero
  have hFactor (v : Fin (finrank ℝ F) → E) (w : Fin (finrank ℝ D.ker) → D.ker) :
      sourceVolume (Sum.elim v (fun i => (w i : E))) =
        targetVolume (D ∘ v) * fibreVolume w := by
    let frame := Sum.elim v (fun i => (w i : E))
    have hBlocks : bE.toMatrix frame =
        Matrix.fromBlocks (bF.toMatrix (D ∘ v)) 0
          (bK.toMatrix (projection ∘ v)) (bK.toMatrix w) := by
      ext i j
      cases i <;> cases j <;>
        simp [Basis.toMatrix_apply, hRepr, frame, Function.comp_def, hKernel, hProjection]
    have hDet : bE.det frame = bF.det (D ∘ v) * bK.det w := by
      simp only [Basis.det_apply, hBlocks, Matrix.det_fromBlocks_zero₁₂]
    have hS := DFunLike.congr_fun (sourceVolume.eq_smul_basis_det bE) frame
    have hT := DFunLike.congr_fun (targetVolume.eq_smul_basis_det bF) (D ∘ v)
    change sourceVolume frame = targetVolume (D ∘ v) * fibreVolume w
    rw [hS, hT]
    simp only [fibreVolume, AlternatingMap.smul_apply, smul_eq_mul, hDet]
    field_simp [hTargetValue]
  refine ⟨fibreVolume, ⟨hFibre, hFactor⟩, ?_⟩
  intro other hOther
  let lifts (i : Fin (finrank ℝ F)) : E := split.symm (bF i, 0)
  have hLift : D ∘ lifts = ⇑bF := by
    funext i
    exact congrArg Prod.fst (split.apply_symm_apply (bF i, 0))
  apply AlternatingMap.ext
  intro w
  apply mul_left_cancel₀ hTargetValue
  simpa only [hLift] using (hOther.2 lifts w).symm.trans (hFactor lifts w)
