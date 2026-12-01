import OMAStatements.S_mo_466405

open OMA.S_mo_466405

theorem OMA.solution : type_of% @OMA.S_mo_466405.main := by
  have fullDimension {n : ℕ} (L : Fin n → ℝ) (hL : 0 < ∑ i, L i) :
      ky L = (n : ℝ) := by
    have weight (i : Fin n) : min 1 (max 0 ((n : ℝ) - (i.val : ℝ))) = 1 := by
      have hi : 1 + (i.val : ℝ) ≤ (n : ℝ) := by
        rw [add_comm]
        exact_mod_cast (Nat.succ_le_of_lt i.isLt)
      exact min_eq_left ((le_sub_iff_add_le.mpr hi).trans (le_max_right _ _))
    unfold ky
    apply IsGreatest.csSup_eq
    refine ⟨⟨⟨Nat.cast_nonneg n, le_rfl⟩, ?_⟩, ?_⟩
    · simpa only [weight, one_mul] using hL.le
    · intro d hd
      exact hd.1.2
  refine ⟨fun L hL => fullDimension L hL, fun L hL => ?_⟩
  have hsum : 0 < ∑ i, L i := by
    simpa only [Fin.sum_univ_one] using hL
  simpa only [Nat.cast_one] using fullDimension L hsum
