import OMAStatements.S_mo_350885

namespace OMA.Helper
open OMA.S_mo_350885

noncomputable def E : Plane ≃ₜ Plane where
  toFun p := (p.1, Real.exp p.1 * p.2)
  invFun q := (q.1, Real.exp (-q.1) * q.2)
  left_inv p := by
    ext <;> simp [← mul_assoc, ← Real.exp_add]
  right_inv q := by
    ext <;> simp [← mul_assoc, ← Real.exp_add]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma hE (p : Plane) : HasFDerivAt (fun p : Plane => (p.1, Real.exp p.1 * p.2))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (Real.exp p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ +
        p.2 • (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ))) p :=
  (hasFDerivAt_fst).prodMk ((hasFDerivAt_fst.exp).mul hasFDerivAt_snd)

end OMA.Helper

open OMA.S_mo_350885 OMA.Helper in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350885.main) := by
  intro h
  have key := h E.toOpenPartialHomeomorph (fun _ => 1) (fun q => Real.exp q.1)
    (by
      show ContDiffOn ℝ _ (fun p : Plane => (p.1, Real.exp p.1 * p.2)) _
      exact (contDiff_fst.prodMk ((Real.contDiff_exp.comp contDiff_fst).mul contDiff_snd)).contDiffOn)
    (by
      show ContDiffOn ℝ _ (fun q : Plane => (q.1, Real.exp (-q.1) * q.2)) _
      exact (contDiff_fst.prodMk ((Real.contDiff_exp.comp contDiff_fst.neg).mul contDiff_snd)).contDiffOn)
    contDiffOn_const
    ((Real.contDiff_exp.comp contDiff_fst).contDiffOn)
    (by
      intro p _
      show Real.exp p.1 = areaFactor (fderiv ℝ (fun p : Plane => (p.1, Real.exp p.1 * p.2)) p) * 1
      rw [(hE p).fderiv]
      simp [areaFactor])
    (0, 0) (by simp)
  have k2 := congrArg (fun L => L ((1 : ℝ), (0 : ℝ))) key
  change fderiv ℝ (fun q : Plane => Real.exp q.1) ((0:ℝ), Real.exp 0 * 0)
      (fderiv ℝ (fun p : Plane => (p.1, Real.exp p.1 * p.2)) (0, 0) (1, 0)) = _ at k2
  rw [(hE (0,0)).fderiv, (hasFDerivAt_fst.exp).fderiv] at k2
  simp at k2
