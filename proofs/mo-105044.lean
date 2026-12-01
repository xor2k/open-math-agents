import OMAStatements.S_mo_105044

open MeasureTheory OMA.S_mo_105044

/-- Swapping the time and horizontal insertions changes the sign of an alternating form. -/
private lemma contract_timePart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (v : E) (η : Form (E × ℝ) (n + 2)) :
    contract v (timePart η) = -timePart (contract (v, 0) η) := by
  let lift := ContinuousLinearMap.inl ℝ E ℝ
  change ((η.curryLeft (0, 1)).compContinuousLinearMap lift).curryLeft v =
    -(((η.curryLeft (v, 0)).curryLeft (0, 1)).compContinuousLinearMap lift)
  rw [ContinuousAlternatingMap.curryLeft_compContinuousLinearMap]
  apply ContinuousAlternatingMap.ext
  intro w
  simp only [ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  simpa only [lift, ContinuousLinearMap.inl_apply, ContinuousAlternatingMap.coe_toAlternatingMap,
    Matrix.cons_cons_comp_swap_zero_one] using
    η.toAlternatingMap.map_swap
      (Matrix.vecCons (v, 0) (Matrix.vecCons (0, 1) (lift ∘ w))) Fin.zero_ne_one

theorem OMA.solution : type_of% @OMA.S_mo_105044.main := by
  intro E _ _ _ M _ _ _ n ω X hω x
  let v : E := X x
  change contract v (homotopy (ω x)) = -homotopy (fun t => contract (v, 0) (ω x t))
  have h : IntervalIntegrable (fun t => timePart (ω x t)) volume (0 : ℝ) 1 :=
    (timePart.continuous.comp (hω x)).intervalIntegrable _ _
  unfold homotopy
  rw [← (contract v).intervalIntegral_comp_comm h, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun t _ => contract_timePart v (ω x t)
