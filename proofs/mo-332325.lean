import OMAStatements.S_mo_332325

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.S_mo_332325

private theorem coordinateMax_lipschitz (d : ℕ) :
    LipschitzWith 1 (coordinateMax (d := d)) := by
  have oneSided (x y : EuclideanSpace ℝ (Fin (d + 1))) :
      coordinateMax x - coordinateMax y ≤ dist x y := by
    apply sub_le_iff_le_add.mpr
    unfold coordinateMax
    refine Finset.sup'_le _ _ fun i hi => ?_
    have hCoord : x i - y i ≤ dist x y :=
      (le_abs_self _).trans (by simpa only [Real.dist_eq] using PiLp.dist_apply_le x y i)
    exact (sub_le_iff_le_add.mp hCoord).trans (add_le_add_right (Finset.le_sup' _ hi) _)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_le_iff] using
    And.intro (oneSided x y) (by rw [dist_comm x y]; exact oneSided y x)

/-- adapted from `OMA.solution` in mo-78936.lean -/
private theorem gaussianCoordinateMoments {d : ℕ} (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosSemidef) (i : Fin (d + 1)) :
    MemLp (fun x => x i) 2 (multivariateGaussian μ S) ∧
      (∫ x, x i ∂(multivariateGaussian μ S)) = μ i := by
  have h := measurePreserving_eval_multivariateGaussian (μ := μ) (i := i) hS
  refine ⟨(memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving h, ?_⟩
  calc
    (∫ x, x i ∂(multivariateGaussian μ S)) =
        ∫ y : ℝ, y ∂((multivariateGaussian μ S).map (fun x => x i)) :=
      (integral_map h.measurable.aemeasurable (f := fun y : ℝ => y) (by fun_prop)).symm
    _ = μ i := by rw [h.map_eq, integral_id_gaussianReal]

end OMA.S_mo_332325

open OMA.S_mo_332325 in
theorem OMA.solution : type_of% @OMA.S_mo_332325.main := by
  intro d μ S hS
  let ν := multivariateGaussian μ S
  have hLip := coordinateMax_lipschitz d
  have hMeas : AEStronglyMeasurable (coordinateMax (d := d)) ν :=
    hLip.continuous.aestronglyMeasurable
  have hInt (i : Fin (d + 1)) : Integrable (fun x => (x i - μ i) ^ 2) ν :=
    ((gaussianCoordinateMoments μ hS i).1.sub (memLp_const (μ i))).integrable_sq
  have hVar (i : Fin (d + 1)) : (∫ x, (x i - μ i) ^ 2 ∂ν) = S i i := by
    have h := variance_eval_multivariateGaussian (μ := μ) hS i
    rwa [variance_eq_integral (gaussianCoordinateMoments μ hS i).1.aemeasurable,
      (gaussianCoordinateMoments μ hS i).2] at h
  change variance coordinateMax ν ≤ Matrix.trace S
  calc
    variance coordinateMax ν = variance (fun x => coordinateMax x - coordinateMax μ) ν :=
      (variance_sub_const hMeas _).symm
    _ ≤ ∫ x, (coordinateMax x - coordinateMax μ) ^ 2 ∂ν :=
      variance_le_expectation_sq (hMeas.sub aestronglyMeasurable_const)
    _ ≤ ∫ x, ∑ i, (x i - μ i) ^ 2 ∂ν := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
        (integrable_finsetSum _ fun i _ => hInt i) (ae_of_all _ fun x => ?_)
      change (coordinateMax x - coordinateMax μ) ^ 2 ≤ ∑ i, (x i - μ i) ^ 2
      have hDist : |coordinateMax x - coordinateMax μ| ≤ ‖x - μ‖ := by
        simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] using
          hLip.dist_le_mul x μ
      rw [← show ‖x - μ‖ ^ 2 = ∑ i, (x i - μ i) ^ 2 from EuclideanSpace.real_norm_sq_eq _]
      exact sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg _)] using hDist)
    _ = Matrix.trace S := by
      rw [integral_finsetSum _ fun i _ => hInt i]
      exact Finset.sum_congr rfl fun i _ => hVar i
