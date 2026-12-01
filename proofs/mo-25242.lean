import OMAStatements.S_mo_25242

open scoped BigOperators

open OMA.S_mo_25242 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25242.main) := by
  rintro ⟨r, hr, M, hM⟩
  let b : ℝ := r / ((M : ℝ) + 2)
  have hb : 0 < b := div_pos hr (by positivity)
  let a : Fin (M + 1) ↪ ℂ :=
    { toFun := fun i => (b * ((i.val : ℝ) + 1) : ℝ)
      inj' := by
        intro i j hij
        have heq : (i.val : ℝ) = (j.val : ℝ) :=
          add_right_cancel (mul_left_cancel₀ hb.ne' (Complex.ofReal_injective hij))
        exact Fin.ext (by exact_mod_cast heq) }
  have ha (i : Fin (M + 1)) : ‖a i‖ < r := by
    have hi : (i.val : ℝ) < (M : ℝ) + 1 := by exact_mod_cast i.isLt
    have hpos : 0 ≤ b * ((i.val : ℝ) + 1) := by positivity
    change ‖((b * ((i.val : ℝ) + 1) : ℝ) : ℂ)‖ < r
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    calc
      b * ((i.val : ℝ) + 1) < b * ((M : ℝ) + 2) :=
        mul_lt_mul_of_pos_left (by linarith) hb
      _ = r := div_mul_cancel₀ _ (by positivity)
  let P (p : ℂ × ℂ) : ℂ := ∏ i : Fin (M + 1), (p.1 - a i)
  let H (p : ℂ × ℂ) : ℂ × ℂ := (P p - p.1, 0)
  have hH (p : ℂ × ℂ) : AnalyticAt ℂ H p := by
    have hP : AnalyticAt ℂ P p := by
      apply Finset.analyticAt_fun_prod
      intro i _
      exact analyticAt_fst.sub analyticAt_const
    exact (hP.sub analyticAt_fst).prod analyticAt_const
  have hzeros : zeros (fun p => (p.1, 0) + H p) r = ⋃ i, slice r (a i) := by
    ext p
    have hcancel : (p.1, 0) + H p = (P p, 0) := by
      change (p.1 + (P p - p.1), (0 : ℂ) + 0) = (P p, 0)
      rw [add_comm p.1, sub_add_cancel, zero_add]
    have hP : P p = 0 ↔ ∃ i, p.1 = a i := by
      simp [P, Finset.prod_eq_zero_iff, sub_eq_zero]
    simp only [zeros, Set.mem_ofPred_eq, hcancel, Prod.mk_eq_zero, and_true, hP,
      Set.mem_iUnion, slice]
    constructor
    · rintro ⟨_, hw, i, hi⟩
      exact ⟨i, hi, hw⟩
    · rintro ⟨i, hi, hw⟩
      exact ⟨hi ▸ ha i, hw, i, hi⟩
  exact (Nat.not_succ_le_self M) (hM H hH (M + 1) a ha hzeros)
