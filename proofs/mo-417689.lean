import OMAStatements.S_mo_417689

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417689.main) := by
  rintro ⟨C, hC, h⟩
  let t : ℝ := 1 / (6 * (C + 1))
  have hden : 0 < 6 * (C + 1) := by positivity
  have ht : 0 < t := by unfold t; positivity
  have htSmall : t ≤ 1 / 6 := by
    dsimp [t]
    apply (div_le_iff₀ hden).2
    linarith
  have htCube : t ^ 3 ≤ (1 / 6 : ℝ) ^ 3 := by gcongr
  have hxOne : (1 / 2 : ℝ) < 1 - t ^ 3 := by linarith
  let x : Fin 2 → ℝ := ![t ^ 3, 1 - t ^ 3]
  let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  have hx : ∀ i, 0 < x i := by
    intro i
    fin_cases i
    · change 0 < t ^ 3
      positivity
    · change 0 < 1 - t ^ 3
      linarith
  have hp : ∀ i, 0 < p i := by
    intro i
    fin_cases i <;> norm_num [p]
  have hxSum : ∑ i, x i = 1 := by
    rw [Fin.sum_univ_two]
    change t ^ 3 + (1 - t ^ 3) = 1
    ring
  have hpSum : ∑ i, p i = 1 := by
    norm_num [Fin.sum_univ_two, p]
  obtain ⟨s, hsPost, hsPrior⟩ := h 2 x p hx hp hxSum hpSum

  -- A set carrying half the posterior must contain the second atom.
  have hmem : (1 : Fin 2) ∈ s := by
    by_contra hnot
    have hsub : s ⊆ {0} := by
      intro i hi
      fin_cases i
      · simp
      · exact (hnot hi).elim
    have hmass := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => (hp i).le)
    have hsmall : (∑ i ∈ s, p i) ≤ 1 / 3 := by
      simpa [p] using hmass
    linarith
  have hlarge : (1 / 2 : ℝ) < ∑ i ∈ s, x i := by
    have hsingle := Finset.single_le_sum (f := x) (fun i _ => (hx i).le) hmem
    exact hxOne.trans_le hsingle
  have hlogThird : Real.log (1 / 3 : ℝ) = -Real.log 3 := by
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
  have hlogFirst : Real.log ((1 / 3) / t ^ 3) = -Real.log 3 - 3 * Real.log t := by
    rw [Real.log_div (by norm_num) (pow_ne_zero _ ht.ne'), hlogThird, Real.log_pow]
    norm_num
  have hlogSecond : -Real.log 3 ≤ Real.log ((2 / 3) / (1 - t ^ 3)) := by
    rw [← hlogThird]
    apply Real.log_le_log (by norm_num)
    apply (le_div_iff₀ (by linarith : 0 < 1 - t ^ 3)).2
    nlinarith [pow_nonneg ht.le 3]
  have hKL : -(∑ i, p i * Real.log (p i / x i)) ≤ Real.log (3 * t) := by
    rw [Fin.sum_univ_two]
    change -((1 / 3) * Real.log ((1 / 3) / t ^ 3) +
      (2 / 3) * Real.log ((2 / 3) / (1 - t ^ 3))) ≤ Real.log (3 * t)
    rw [hlogFirst, Real.log_mul (by norm_num) ht.ne']
    linarith
  have hexp : Real.exp (-(∑ i, p i * Real.log (p i / x i))) ≤ 3 * t := by
    simpa [Real.exp_log (by positivity : 0 < 3 * t)] using Real.exp_le_exp.mpr hKL
  have htEq : t * (6 * (C + 1)) = 1 := (eq_div_iff hden.ne').mp rfl
  have hbound : C * (3 * t) < 1 / 2 := by nlinarith
  exact (hlarge.trans_le (hsPrior.trans (mul_le_mul_of_nonneg_left hexp hC.le))).not_gt hbound
