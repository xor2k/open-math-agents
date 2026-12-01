import OMAStatements.S_mo_268774

open Finset OMA.S_mo_268774

private def losses (h : Fin 2) (s : Fin 3) : ℚ :=
  if h.val = s.val then 1 else 0

private def thresholds (h : Fin 2) (s : Fin 3) : ℚ :=
  if h = 0 ∧ s = 1 then 1 / 4 else 3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268774.main) := by
  intro bound
  have binary : ∀ h s, losses h s = 0 ∨ losses h s = 1 := by decide
  have constantBound : ∀ e : ℚ, 0 < e → lhs losses (fun _ _ => e) ≤ rhs losses (fun _ _ => e) := by
    intro e _
    by_cases he : e < 2
    · -- Each ordered pair of distinct samples has a loss difference of one in some row.
      have separates : ∀ p : Fin 3 × Fin 3,
          p.1 ≠ p.2 → ∃ h, |losses h p.2 - losses h p.1| = 1 := by decide +kernel
      have offDiagonal : (univ.filter fun p : Fin 3 × Fin 3 => p.1 ≠ p.2).card = 6 := by decide
      have included : (univ.filter fun p : Fin 3 × Fin 3 => p.1 ≠ p.2) ⊆
          (univ.filter fun p : Fin 3 × Fin 3 => ∃ h, e / 2 < |losses h p.2 - losses h p.1|) := by
        intro p hp
        obtain ⟨h, hh⟩ := separates p (mem_filter.mp hp).2
        refine mem_filter.mpr ⟨mem_univ _, h, ?_⟩
        rw [hh]
        linarith
      have rightCount := card_le_card included
      rw [offDiagonal] at rightCount
      have leftCount : (univ.filter fun s => ∃ h, e < |mean (losses h) - losses h s|).card ≤ 3 := by
        simpa using card_le_univ (univ.filter fun s => ∃ h, e < |mean (losses h) - losses h s|)
      simp only [lhs, rhs]
      omega
    · have deviation : ∀ h s, |mean (losses h) - losses h s| ≤ (2 : ℚ) := by decide +kernel
      have empty : (univ.filter fun s => ∃ h, e < |mean (losses h) - losses h s|) = ∅ := by
        apply filter_eq_empty_iff.mpr
        rintro s _ ⟨h, hh⟩
        exact he (hh.trans_le (deviation h s))
      simp only [lhs, empty, card_empty, Nat.mul_zero, Nat.zero_le]
  have positive : ∀ h s, 0 < thresholds h s := by decide +kernel
  -- Only sample 1 contributes on the left, and only the pair (1, 0) on the right.
  have leftValue : lhs losses thresholds = 3 := by decide +kernel
  have rightValue : rhs losses thresholds = 2 := by decide +kernel
  have invalid := bound 3 2 (by decide) (by decide) losses binary constantBound thresholds positive
  rw [leftValue, rightValue] at invalid
  omega
