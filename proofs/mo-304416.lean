import OMAStatements.S_mo_304416

open scoped Matrix
open OMA.S_mo_304416

namespace MO304416

noncomputable section

private def rotateX (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t]

private def rotateY (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, 0, Real.sin t; 0, 1, 0; -Real.sin t, 0, Real.cos t]

private lemma rotateX_mem (t : ℝ) :
    rotateX t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotateX, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]
  · simp [rotateX, Matrix.det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq t]

private lemma rotateY_mem (t : ℝ) :
    rotateY t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotateY, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]
  · simp [rotateY, Matrix.det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq t]

private lemma rotateX_velocity :
    orbitVelocity ![0, 0, 1] (rotationField ![1, 0, 0] ![0, 0, 1]) := by
  refine ⟨rotateX, rotateX_mem, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rotateX]
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [rotateX, Matrix.mulVec, Matrix.vec3_dotProduct, rotationField, cross_apply] using
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    · simpa [rotateX, Matrix.mulVec, Matrix.vec3_dotProduct, rotationField, cross_apply] using
        (show HasDerivAt (fun t => -Real.sin t) (-Real.cos 0) 0 from (Real.hasDerivAt_sin 0).neg)
    · simpa [rotateX, Matrix.mulVec, Matrix.vec3_dotProduct, rotationField, cross_apply] using
        (Real.hasDerivAt_cos 0)

private lemma rotateY_velocity :
    orbitVelocity ![0, 0, 1] (rotationField ![0, 1, 0] ![0, 0, 1]) := by
  refine ⟨rotateY, rotateY_mem, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rotateY]
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [rotateY, Matrix.mulVec, Matrix.vec3_dotProduct, rotationField, cross_apply] using
        (Real.hasDerivAt_sin 0)
    · simpa [rotateY, Matrix.mulVec, Matrix.vec3_dotProduct, rotationField, cross_apply] using
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    · simpa [rotateY, Matrix.mulVec, Matrix.vec3_dotProduct, rotationField, cross_apply] using
        (Real.hasDerivAt_cos 0)

end

end MO304416

open MO304416

theorem OMA.solution : type_of% @OMA.S_mo_304416.main := by
  constructor
  · intro x axis v hx hv
    rw [area, rotationField, cross_cross_eq_smul_sub_smul, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, hx, hv]
    simp
  · refine ⟨![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ?_, rotateX_velocity, rotateY_velocity, ?_⟩
    · norm_num [Matrix.vec3_dotProduct]
    · simp [area, rotationField, cross_apply]
