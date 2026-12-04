import OMAStatements.S_mo_145804
open OMA.S_mo_145804

lemma mo145804_convolution :
    LSeries.convolution (fun n => (ArithmeticFunction.moebius n : ℂ)) 1 = LSeries.delta := by
  funext n
  have h := congrArg (fun f : ArithmeticFunction ℤ => (f n : ℂ))
    ArithmeticFunction.moebius_mul_coe_zeta
  change (((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n : ℤ) : ℂ) =
    (((1 : ArithmeticFunction ℤ) n : ℤ) : ℂ) at h
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, Int.cast_sum] at h
  rw [LSeries.convolution_def]
  calc
    _ = ∑ p ∈ n.divisorsAntidiagonal,
        ((ArithmeticFunction.moebius p.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) p.2 : ℤ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      have hp2 : p.2 ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at he
        exact hn he.symm
      simp [ArithmeticFunction.zeta_apply, hp2]
    _ = LSeries.delta n := by
      rw [h]
      by_cases hn : n = 1 <;> simp [LSeries.delta, hn]

theorem OMA.solution : type_of% @OMA.S_mo_145804.main := by
  intro s hs
  have hOne : LSeriesSummable 1 s := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast hs
  have hM : LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ)) s := by
    change Summable (LSeries.term _ s)
    refine Summable.of_norm_bounded hOne.norm ?_
    intro n
    by_cases hn : n = 0
    · simp [LSeries.term_def, hn]
    rw [LSeries.term_def, LSeries.term_def, if_neg hn, if_neg hn, norm_div, norm_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    change ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ ‖(1 : ℂ)‖
    rw [norm_one, Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  apply (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs)).2
  rw [← LSeries_one_eq_riemannZeta hs, ← LSeries_convolution' hM hOne,
    mo145804_convolution, LSeries_delta]
  rfl
