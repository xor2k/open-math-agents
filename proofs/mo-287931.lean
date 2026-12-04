import OMAStatements.S_mo_287931

open OMA.S_mo_287931

namespace OMA.S_mo_287931

lemma observed_start_covers {n : ℕ} (a : Fin n → ℝ) (w s : ℝ)
    (hs : (inliers a w s).Nonempty) :
    ∃ i : Fin n, inliers a w s ⊆ inliers a w (a i) := by
  classical
  have hex (j : Fin n) : ∃ k : ℤ, j ∈ inliers a w s →
      s ≤ a j + (k : ℝ) * (2 * Real.pi) ∧
        a j + (k : ℝ) * (2 * Real.pi) ≤ s + w := by
    by_cases hj : j ∈ inliers a w s
    · obtain ⟨k, hk⟩ : ∃ k : ℤ,
          s ≤ a j + (k : ℝ) * (2 * Real.pi) ∧
            a j + (k : ℝ) * (2 * Real.pi) ≤ s + w := by
        simpa [inliers] using hj
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose k hk using hex
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (inliers a w s)
    (fun j => a j + (k j : ℝ) * (2 * Real.pi)) hs
  refine ⟨i, ?_⟩
  intro j hj
  have h₁ := hmin j hj
  have h₂ := (hk j hj).2
  have h₃ := (hk i hi).1
  simp only [inliers, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨k j - k i, ?_, ?_⟩ <;> push_cast <;> rw [sub_mul] <;> linarith

lemma score_eq {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) (b : ℝ) :
    (∑ j ∈ S, Real.cos (a j - b)) =
      ‖resultant a S‖ * Real.cos ((resultant a S).arg - b) := by
  simp only [Real.cos_sub, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hcos : ‖resultant a S‖ * Real.cos (resultant a S).arg =
      ∑ j ∈ S, Real.cos (a j) := by
    exact Complex.norm_mul_cos_arg _
  have hsin : ‖resultant a S‖ * Real.sin (resultant a S).arg =
      ∑ j ∈ S, Real.sin (a j) := by
    exact Complex.norm_mul_sin_arg _
  rw [← hcos, ← hsin]
  ring

end OMA.S_mo_287931

theorem OMA.solution : type_of% @OMA.S_mo_287931.main := by
  classical
  intro n hn a w hw _
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin n => (inliers a w (a j)).card) hnonempty
  have hi : i ∈ inliers a w (a i) := by
    simp only [inliers, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨0, by simp, by simpa using (le_add_of_nonneg_right hw : a i ≤ a i + w)⟩
  refine ⟨i, ⟨i, hi⟩, ?_, ?_⟩
  · intro s
    by_cases hs : (inliers a w s).Nonempty
    · obtain ⟨j, hj⟩ := observed_start_covers a w s hs
      exact (Finset.card_le_card hj).trans (hmax j (Finset.mem_univ _))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  · intro b
    rw [score_eq, score_eq, sub_self, Real.cos_zero, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.cos_le_one _)
