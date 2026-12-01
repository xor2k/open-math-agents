import OMAStatements.S_mo_450033

open scoped Manifold ContDiff Topology
open Filter

/-- A shear whose displacement vanishes when the first coordinate is at most one. -/
private noncomputable def shear : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) where
  toEquiv :=
    { toFun := fun p => (p.1, p.2 + Real.smoothTransition (p.1 - 1))
      invFun := fun p => (p.1, p.2 - Real.smoothTransition (p.1 - 1))
      left_inv := fun p => Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun p => Prod.ext rfl (sub_add_cancel _ _) }
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    exact contDiff_fst.prodMk
      (contDiff_snd.add (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)))
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    exact contDiff_fst.prodMk
      (contDiff_snd.sub (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)))

private theorem shear_eventuallyEq : (shear : ℝ × ℝ → ℝ × ℝ) =ᶠ[𝓝 (0 : ℝ × ℝ)] id := by
  have h : ∀ᶠ p : ℝ × ℝ in 𝓝 (0 : ℝ × ℝ), p.1 < 1 :=
    (continuous_fst.continuousAt.eventually_lt continuousAt_const) (by norm_num)
  filter_upwards [h] with p hp
  change (p.1, p.2 + Real.smoothTransition (p.1 - 1)) = p
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hp.le), add_zero]

private theorem shear_moves : shear (2, 0) ≠ (2, 0) := by
  intro h
  have hs := congrArg Prod.snd h
  change 0 + Real.smoothTransition ((2 : ℝ) - 1) = 0 at hs
  norm_num at hs

theorem OMA.solution : type_of% @OMA.S_mo_450033.main := by
  intro h
  apply shear_moves
  apply h (ℝ × ℝ) (ℝ × ℝ) 0 shear
  · exact shear_eventuallyEq.eq_of_nhds
  · intro n
    simpa only [writtenInExtChartAt_model_space, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq] using
      (shear_eventuallyEq.iteratedFDeriv ℝ n).eq_of_nhds
