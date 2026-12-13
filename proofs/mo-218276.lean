import OMAStatements.S_mo_218276

open scoped BigOperators

private theorem hasDerivAt_rpow_neg_zero {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun s : ℝ => a ^ (-s)) (-Real.log a) 0 := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasStrictDerivAt_const_rpow ha (-(0 : ℝ))).hasDerivAt.comp
      0 (hasDerivAt_id (0 : ℝ)).neg

theorem OMA.solution : type_of% @OMA.S_mo_218276.main := by
  intro m ζ_P lam mu detS hP hlam hmu hdet hprod
  let ζ_PS : ℝ → ℝ := fun s =>
    ζ_P s + ∑ i : Fin m, (mu i ^ (-s) - lam i ^ (-s))
  change DifferentiableAt ℝ ζ_PS 0 ∧
    deriv ζ_PS 0 = deriv ζ_P 0 - Real.log detS ∧
    OMA.S_mo_218276.detZeta ζ_PS = detS * OMA.S_mo_218276.detZeta ζ_P
  have hlogs : (∑ i : Fin m, Real.log (mu i)) =
      Real.log detS + ∑ i : Fin m, Real.log (lam i) := by
    have hlprod : (∏ i : Fin m, lam i) ≠ 0 :=
      ne_of_gt (Finset.prod_pos fun i _ => hlam i)
    calc
      (∑ i : Fin m, Real.log (mu i)) = Real.log (∏ i : Fin m, mu i) :=
        (Real.log_prod fun i _ => (hmu i).ne').symm
      _ = Real.log (detS * ∏ i : Fin m, lam i) := congrArg Real.log hprod
      _ = Real.log detS + ∑ i : Fin m, Real.log (lam i) := by
        rw [Real.log_mul hdet.ne' hlprod, Real.log_prod fun i _ => (hlam i).ne']
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ i : Fin m, (mu i ^ (-s) - lam i ^ (-s)))
      (∑ i : Fin m, (-Real.log (mu i) - -Real.log (lam i))) 0 :=
    HasDerivAt.fun_sum fun i _ =>
      (hasDerivAt_rpow_neg_zero (hmu i)).sub (hasDerivAt_rpow_neg_zero (hlam i))
  have hζ : HasDerivAt ζ_PS (deriv ζ_P 0 - Real.log detS) 0 := by
    have hs : (∑ i : Fin m, (-Real.log (mu i) - -Real.log (lam i))) =
        -Real.log detS := by
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hlogs]
      ring
    rw [hs] at hsum
    rw [sub_eq_add_neg]
    exact hP.hasDerivAt.add hsum
  refine ⟨hζ.differentiableAt, hζ.deriv, ?_⟩
  unfold OMA.S_mo_218276.detZeta
  rw [hζ.deriv, show -(deriv ζ_P 0 - Real.log detS) =
    Real.log detS + -deriv ζ_P 0 by ring, Real.exp_add, Real.exp_log hdet]
