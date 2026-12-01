import OMAStatements.S_mo_212518

open Filter Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_212518.main := by
  intro P h0 h1 hrec ⟨f, hlim⟩
  have hlinear : (1 + X : Polynomial ℝ).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) natDegree_X_le
  have hcubic : (X ^ 3 - X : Polynomial ℝ).natDegree ≤ 3 :=
    (natDegree_sub_le _ _).trans <|
      max_le (natDegree_X_pow 3).le (natDegree_X_le.trans (by decide))
  have hdegree (n : ℕ) : (P n).natDegree ≤ 2 * n := by
    induction n using Nat.twoStepInduction with
    | zero => simp [h0]
    | one =>
      rw [h1]
      exact natDegree_add_le_of_degree_le (by simp) (natDegree_X_pow 2).le
    | more n hn hn1 =>
      rw [hrec n]
      apply natDegree_add_le_of_degree_le
      · exact (natDegree_mul_le_of_le hlinear hn1).trans (by omega)
      · exact (natDegree_mul_le_of_le hcubic hn).trans (by omega)
  have hcoeff (n : ℕ) : (P n).coeff (2 * n + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (hdegree n))
  have hsecond : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id
  have hpath : Tendsto (fun n : ℕ => (n, 2 * n + 1)) atTop (atTop ×ˢ atTop) :=
    tendsto_id.prodMk hsecond
  have hpathLimit := hlim.comp hpath
  simp only [Function.comp_def, hcoeff, zero_div] at hpathLimit
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0) := tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique hzero hpathLimit)
