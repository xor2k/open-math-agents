import OMAStatements.S_mo_283503
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_283503.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p a hp hp5 hhasse
    constructor
    · intro hd
      by_contra hne
      have habs_dvd : (p : ℤ) ∣ |a| := by
        rcases lt_or_gt_of_ne hne with h | h
        · rw [abs_of_neg h]; exact dvd_neg.mpr hd
        · rw [abs_of_pos h]; exact hd
      have hle : (p : ℤ) ≤ |a| := Int.le_of_dvd (abs_pos.mpr hne) habs_dvd
      have hleR : (p : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast hle
      have hlt : 2 * Real.sqrt (p : ℝ) < (p : ℝ) := by
        have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
        have hsq : (2 * Real.sqrt (p : ℝ)) ^ 2 < (p : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
        nlinarith [Real.sqrt_nonneg (p : ℝ)]
      linarith
    · rintro rfl; exact dvd_zero _
  · intro g q c hsym htop
    have := hsym 0 (Nat.zero_le g)
    simpa [htop] using this
  · intro P Q _ _ hP hQ
    refine squeeze_zero (g := fun N : ℕ ↦
        ((Finset.range N).filter (fun n ↦ ¬ P n)).card / (N : ℝ) +
        ((Finset.range N).filter (fun n ↦ ¬ Q n)).card / (N : ℝ)) (fun N ↦ ?_) (fun N ↦ ?_) ?_
    · positivity
    · have hsub : (Finset.range N).filter (fun n ↦ ¬ (P n ∧ Q n)) ⊆
          (Finset.range N).filter (fun n ↦ ¬ P n) ∪ (Finset.range N).filter (fun n ↦ ¬ Q n) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_union, not_and_or] at hn ⊢
        exact hn.2.elim (fun h ↦ Or.inl ⟨hn.1, h⟩) (fun h ↦ Or.inr ⟨hn.1, h⟩)
      have hcard : ((Finset.range N).filter (fun n ↦ ¬ (P n ∧ Q n))).card ≤
          ((Finset.range N).filter (fun n ↦ ¬ P n)).card +
          ((Finset.range N).filter (fun n ↦ ¬ Q n)).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcardR : (((Finset.range N).filter (fun n ↦ ¬ (P n ∧ Q n))).card : ℝ) ≤
          ((Finset.range N).filter (fun n ↦ ¬ P n)).card +
          ((Finset.range N).filter (fun n ↦ ¬ Q n)).card := by exact_mod_cast hcard
      rw [← add_div]
      exact div_le_div_of_nonneg_right hcardR (Nat.cast_nonneg N)
    · simpa using hP.add hQ
