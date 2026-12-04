import OMAStatements.S_mo_370392
open OMA.S_mo_370392

theorem OMA.solution : type_of% @OMA.S_mo_370392.main := by
  intro L hL
  have hm (n : ℕ) :
      moment L n = (1 - (-1 : ℝ) ^ (n + 1)) * L ^ n / (2 * ((n : ℝ) + 1)) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    rw [moment, integral_pow, show -L = (-1 : ℝ) * L by ring]
    simp only [mul_pow, pow_succ L n]
    field_simp [ne_of_gt hL, ne_of_gt hn] <;> ring
  have h₁ : moment L 1 = 0 := by
    norm_num [hm]
  have h₂ : moment L 2 = L ^ 2 / 3 := by
    norm_num [hm] <;> ring
  have h₄ : moment L 4 = L ^ 4 / 5 := by
    norm_num [hm] <;> ring
  have hc : moment L 4 - 3 * (moment L 2) ^ 2 = -(2 / 15) * L ^ 4 := by
    rw [h₂, h₄]
    ring
  refine ⟨hm, h₁, hc, ?_⟩
  intro heq
  have hz : 0 = -(2 / 15 : ℝ) * L ^ 4 := by
    simpa only [heq, sub_self] using hc
  have hneg : -(2 / 15 : ℝ) * L ^ 4 < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) (pow_pos hL _)
  exact (ne_of_lt hneg) hz.symm
