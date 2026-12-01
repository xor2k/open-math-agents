import OMAStatements.S_mo_458768

open scoped BigOperators
open OMA.S_mo_458768

private theorem term_step {H β : ℝ} (hH : 0 ≤ H) (n : ℕ) :
    term H β (n + 1) = term H β n * ratio H β n := by
  unfold term ratio
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ,
    mul_comm ((n : ℝ) + 1), mul_div_mul_comm,
    Real.mul_rpow (by positivity) (by positivity)]

private theorem geometric_eq_sum (r : ℝ) (m : ℕ) :
    geometric r m = ∑ j ∈ Finset.range m, r ^ j := by
  by_cases hr : r = 1
  · simp [geometric, hr]
  · rw [geometric, if_neg hr, geom_sum_eq hr]
    simpa only [neg_sub] using neg_div_neg_eq (r ^ m - 1) (r - 1)

-- adapted from `power_series_tail_bound` in proofs/Erdos287.erdos_287.variants.prime_conjecture.R1.H1.R1.H1.R1.H1.lean
private theorem geometric_comparison {f : ℕ → ℝ} {C r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r < 1) (hf : ∀ j, 0 ≤ f j)
    (hbound : ∀ j, f j ≤ C * r ^ j) :
    Summable f ∧ (∑' j, f j) ≤ C / (1 - r) := by
  have hg := (summable_geometric_of_lt_one hr hr₁).mul_left C
  have hs := hg.of_nonneg_of_le hf hbound
  refine ⟨hs, ?_⟩
  calc
    (∑' j, f j) ≤ ∑' j, C * r ^ j := hs.tsum_le_tsum hbound hg
    _ = C / (1 - r) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr₁, div_eq_mul_inv]

theorem OMA.solution : type_of% @OMA.S_mo_458768.main := by
  intro H β hH hβ _
  have term_nonneg (n : ℕ) : 0 ≤ term H β n := by
    unfold term
    positivity
  have ratio_nonneg (n : ℕ) : 0 ≤ ratio H β n := by
    unfold ratio
    positivity
  have ratio_antitone : Antitone (ratio H β) := by
    intro i j hij
    unfold ratio
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hH (by positivity)
        (add_le_add_left (Nat.cast_le.mpr hij) 1)) hβ.le
  have upper (n j : ℕ) : term H β (n + j) ≤ term H β n * ratio H β n ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ n j, term_step hH, pow_succ, ← mul_assoc]
      exact mul_le_mul ih (ratio_antitone (Nat.le_add_right n j))
        (ratio_nonneg _) (mul_nonneg (term_nonneg _) (pow_nonneg (ratio_nonneg _) _))
  have tail (n : ℕ) (hn : H < (n : ℝ) + 1) :
      Summable (fun j => term H β (j + n)) ∧
        (∑' j, term H β (j + n)) ≤ term H β n / (1 - ratio H β n) := by
    have hr : ratio H β n < 1 := by
      simpa only [ratio, Real.one_rpow] using
        Real.rpow_lt_rpow (by positivity : 0 ≤ H / ((n : ℝ) + 1))
          ((div_lt_one (by positivity)).mpr hn) hβ
    exact geometric_comparison (ratio_nonneg n) hr (fun j => term_nonneg (j + n))
      (fun j => by simpa only [Nat.add_comm j n] using upper n j)
  have hs : Summable (term H β) := by
    obtain ⟨n, hn⟩ := exists_nat_gt H
    exact (summable_nat_add_iff n).mp (tail n (hn.trans (lt_add_one _))).1
  refine ⟨hs, ?_, ?_⟩
  · intro n m
    have lower (j : ℕ) (hj : j ≤ m) :
        term H β n * ratio H β (n + m) ^ j ≤ term H β (n + j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.add_succ n j, term_step hH, pow_succ, ← mul_assoc]
        exact mul_le_mul (ih (Nat.le_of_succ_le hj))
          (ratio_antitone (Nat.add_le_add_left (Nat.le_of_succ_le hj) n))
          (ratio_nonneg _) (term_nonneg _)
    rw [geometric_eq_sum, geometric_eq_sum, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum (fun j hj => lower j (Finset.mem_range.mp hj).le),
      Finset.sum_le_sum (fun j _ => upper n j)⟩
  · intro n hn
    rw [← hs.sum_add_tsum_nat_add n, add_sub_cancel_left]
    exact ⟨tsum_nonneg (fun j => term_nonneg (j + n)), (tail n hn).2⟩
