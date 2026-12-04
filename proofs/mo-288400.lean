import OMAStatements.S_mo_288400

open OMA.S_mo_288400

private def gridEquiv (n : ℕ) :
    GridDiagram n ≃ Equiv.Perm (Fin n) × derangements (Fin n) where
  toFun g := (g.val.1, ⟨g.val.2.trans g.val.1.symm, by
    intro i hi
    apply g.property i
    exact (g.val.1.symm_apply_eq.mp hi).symm⟩)
  invFun p := ⟨(p.1, p.2.val.trans p.1), by
    intro i hi
    apply p.2.property i
    exact (p.1.injective hi).symm⟩
  left_inv g := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Equiv.ext
      intro i
      exact g.val.1.apply_symm_apply (g.val.2 i)
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      exact p.1.symm_apply_apply (p.2.val i)

private noncomputable def scaled (n : ℕ) : ℝ :=
  n.factorial * ∑ i ∈ Finset.range (n + 1), (-1 : ℝ)^i / i.factorial

private lemma scaled_succ (n : ℕ) :
    scaled (n + 1) = ((n : ℝ) + 1) * scaled n + (-1 : ℝ)^(n + 1) := by
  have hf : (↑(n + 1).factorial : ℝ) ≠ 0 := by positivity
  unfold scaled
  rw [Finset.sum_range_succ, mul_add, mul_div_cancel₀ _ hf, Nat.factorial_succ]
  push_cast
  ring

private lemma scaled_eq (n : ℕ) : scaled n = (numDerangements n : ℝ) := by
  induction n with
  | zero => norm_num [scaled, numDerangements, Finset.sum_range_succ]
  | succ n ih =>
    have h := congrArg (fun z : ℤ => (z : ℝ)) (numDerangements_succ n)
    push_cast at h
    rw [scaled_succ, ih, h, pow_succ]
    ring

private lemma scaled_error (n : ℕ) (hn : 2 ≤ n) :
    |(n.factorial : ℝ) / Real.exp 1 - scaled n| < 1 / 2 := by
  have he := Real.exp_bound (x := -1) (by norm_num) (n := n + 1) (by omega)
  simp only [abs_neg, abs_one, one_pow, one_mul] at he
  have hmul :
      |(n.factorial : ℝ) / Real.exp 1 - scaled n| ≤
        ((n : ℝ) + 2) / ((n : ℝ) + 1)^2 := by
    unfold scaled
    rw [div_eq_mul_inv, ← Real.exp_neg, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (n.factorial : ℝ) * (↑(n + 1).succ / (↑(n + 1).factorial * ↑(n + 1))) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by
        rw [Nat.factorial_succ]
        push_cast
        field_simp
        ring
  refine hmul.trans_lt ((div_lt_iff₀ (by positivity)).2 ?_)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [sq_nonneg ((n : ℝ) - 2)]

private lemma derangements_round (n : ℕ) (hn : 1 ≤ n) :
    round ((n.factorial : ℝ) / Real.exp 1) = (numDerangements n : ℤ) := by
  have h : |(n.factorial : ℝ) / Real.exp 1 - (numDerangements n : ℝ)| < 1 / 2 := by
    by_cases h₁ : n = 1
    · subst n
      have he := Real.exp_one_gt_two
      have hp := Real.exp_pos 1
      norm_num [numDerangements, abs_of_nonneg (le_of_lt hp)]
      simpa only [one_div] using
        (div_lt_iff₀ hp).2 (show (1 : ℝ) < 1 / 2 * Real.exp 1 by linarith)
    · rw [← scaled_eq]
      exact scaled_error n (by omega)
  rw [round_eq, Int.floor_eq_iff]
  push_cast
  have hh := abs_lt.mp h
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_288400.main := by
  intro n hn
  classical
  rw [Fintype.card_congr (gridEquiv n), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fin]
  congr 1
  rw [card_derangements_fin_eq_numDerangements, derangements_round n hn, Int.toNat_natCast]
