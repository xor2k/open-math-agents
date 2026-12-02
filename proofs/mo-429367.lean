import OMAStatements.S_mo_429367

open OMA.S_mo_429367 Polynomial
open scoped Matrix.Norms.Elementwise

theorem OMA.solution : type_of% @OMA.S_mo_429367.main := by
  intro n A B t h
  let M := (X : Polynomial ℝ) • B.map C + (A t).map C
  let P := M.det
  have heval (u : ℝ) : P.eval u = (A t + u • B).det := by
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_comm]
    exact mul_comm _ _
  have hA : HasDerivAt A B t := by
    change HasDerivAt (fun s i j => A s i j) (fun i j => B i j) t
    exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  have hdet : DifferentiableAt ℝ (fun M : Mat n => M.det) (A t) := by
    simp only [Matrix.det_apply']
    fun_prop
  have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hAffine : HasDerivAt (fun s : ℝ => A t + (s - t) • B) B t := by
    change HasDerivAt (fun s i j => A t i j + (s - t) * B i j) (fun i j => B i j) t
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    simpa only [one_mul] using (hsub.mul_const (B i j)).const_add (A t i j)
  have hCurveDet := (hdet.hasFDerivAt.comp_hasDerivAt t hA).deriv
  have hAffineDet := (hdet.hasFDerivAt.comp_hasDerivAt_of_eq t hAffine (by simp)).deriv
  have hpoly : HasDerivAt (fun s : ℝ => P.eval (s - t)) (P.coeff 1) t := by
    have hp := (P.hasDerivAt 0).comp_of_eq t hsub (by simp)
    simpa [Function.comp_def, ← coeff_zero_eq_eval_zero, coeff_derivative] using hp
  have hfun : (fun s : ℝ => P.eval (s - t)) =
      (fun s : ℝ => (A t + (s - t) • B).det) := funext fun s => heval (s - t)
  refine ⟨P, heval, coeff_det_X_add_C_zero B (A t), ?_, ?_⟩
  · rw [hfun] at hpoly
    exact hpoly.deriv.symm.trans (hAffineDet.trans hCurveDet.symm)
  · simpa [P, M] using coeff_det_X_add_C_card B (A t)
