import OMAStatements.S_arxiv_2001_03242

open scoped BigOperators
open OMA.S_arxiv_2001_03242 (nonzeroClasses)

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_03242.main := by
  classical
  intro ι _ e φ he hφ hsum
  have mem_support (i : ι) : i ∈ nonzeroClasses φ ↔ φ i ≠ 0 := by
    simp [nonzeroClasses]
  have card_bound : 2 ≤ (nonzeroClasses φ).card := by
    by_contra! hcard
    obtain ⟨i, hi⟩ : ∃ i, φ i ≠ 0 := by
      by_contra! hall
      exact hφ (funext hall)
    have same_index := Finset.card_le_one.mp (Nat.lt_succ_iff.mp hcard)
    have sum_single : (∑ j, φ j / (e j : ℂ)) = φ i / (e i : ℂ) := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        have hj : φ j = 0 := by
          by_contra hj
          exact hji (same_index j ((mem_support j).mpr hj) i ((mem_support i).mpr hi))
        simp [hj]
      · simp
    rw [sum_single] at hsum
    exact (div_ne_zero hi (by exact_mod_cast (he i).ne')) hsum
  refine max_le ?_ ?_
  · exact_mod_cast card_bound
  · have norm_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
    apply (div_le_iff₀ (pow_pos norm_pos 2)).mpr
    calc
      (∑ i, ‖φ i‖ ^ 2 / (e i : ℝ)) = ∑ i ∈ nonzeroClasses φ, ‖φ i‖ ^ 2 / (e i : ℝ) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hzero : φ i = 0 := not_ne_iff.mp (mt (mem_support i).mpr hi)
        simp [hzero]
      _ ≤ ∑ _i ∈ nonzeroClasses φ, ‖φ‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have weight_bound : (1 : ℝ) ≤ (e i : ℝ) := by
          exact_mod_cast (he i)
        exact (div_le_self (sq_nonneg ‖φ i‖) weight_bound).trans
          (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm φ i) 2)
      _ = ((nonzeroClasses φ).card : ℝ) * ‖φ‖ ^ 2 := by
        simp [nsmul_eq_mul]
