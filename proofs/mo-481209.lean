import OMAStatements.S_mo_481209

open OMA.S_mo_481209
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_481209.main := by
  intro n _ _ π hπ _ K
  have row_zero
      (hdiag : ∀ i, K i i = - Finset.sum (Finset.univ.erase i) (fun j => K i j))
      (i : n) : ∑ j, π i * K i j = 0 := by
    rw [← Finset.mul_sum]
    have h := Finset.sum_erase_add (Finset.univ : Finset n)
      (fun j => K i j) (Finset.mem_univ i)
    rw [hdiag i, add_neg_cancel] at h
    rw [← h, mul_zero]
  constructor
  · rintro ⟨hoff, hdiag, hstat⟩
    let S : Matrix n n ℝ := fun i j =>
      if i = j then 0 else (π i * K i j + π j * K j i) / 2
    let A : Matrix n n ℝ := fun i j => (π i * K i j - π j * K j i) / 2
    have hFlow (i j : n) (hij : i ≠ j) : 0 ≤ π i * K i j :=
      mul_nonneg (hπ i).le (hoff i j hij)
    refine ⟨S, A, ?_, ?_, hdiag⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        simp [S]
      · intro i j
        by_cases hij : i = j
        · subst j
          rfl
        · simp only [S, if_neg hij, if_neg (Ne.symm hij)]
          rw [add_comm]
      · intro i j hij
        simp only [S, if_neg hij]
        exact div_nonneg (add_nonneg (hFlow i j hij) (hFlow j i (Ne.symm hij))) (by norm_num)
      · intro i
        simp [A]
      · intro i j
        dsimp [A]
        ring
      · intro i
        dsimp [A]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, row_zero hdiag i, hstat i]
        simp
      · intro i j hij
        simp only [S, A, if_neg hij]
        have hab := hFlow i j hij
        have hba := hFlow j i (Ne.symm hij)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro i j hij
      apply (eq_div_iff (ne_of_gt (hπ i))).2
      simp only [S, A, if_neg hij]
      ring
  · rintro ⟨S, A, ⟨_, hSsymm, _, hAdiag, hAskew, hArows, hbound⟩, hK, hdiag⟩
    have hweighted (i j : n) (hij : i ≠ j) :
        π i * K i j = S i j + A i j := by
      rw [mul_comm]
      exact (eq_div_iff (ne_of_gt (hπ i))).1 (hK i j hij)
    refine ⟨?_, hdiag, ?_⟩
    · intro i j hij
      rw [hK i j hij]
      exact div_nonneg (by linarith [(abs_le.mp (hbound i j hij)).1]) (hπ i).le
    · have hdiff (i j : n) : π i * K i j - π j * K j i = 2 * A i j := by
        by_cases hij : i = j
        · subst j
          rw [hAdiag i]
          ring
        · rw [hweighted i j hij, hweighted j i (Ne.symm hij), hSsymm j i, hAskew j i]
          ring
      intro i
      have hsum : (∑ j, (π i * K i j - π j * K j i)) = ∑ j, 2 * A i j := by
        exact Finset.sum_congr rfl (fun j _ => hdiff i j)
      rw [Finset.sum_sub_distrib, row_zero hdiag i, ← Finset.mul_sum, hArows i, mul_zero,
        zero_sub, neg_eq_zero] at hsum
      exact hsum
