import OMAStatements.S_mo_84604

open scoped BigOperators

private theorem pointwiseBounds (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b / (a + b) ≤ min a b ∧ min a b ≤ 2 * (a * b / (a + b)) := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simp [ha', hb']
  · constructor
    · apply (div_le_iff₀ h).2
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, mul_add]
        exact le_add_of_nonneg_left (mul_nonneg ha ha)
      · rw [min_eq_right hba, mul_add, mul_comm b a]
        exact le_add_of_nonneg_right (mul_nonneg hb hb)
    · rw [← mul_div_assoc]
      apply (le_div_iff₀ h).2
      calc
        min a b * (a + b) = min a b * a + min a b * b := mul_add ..
        _ ≤ b * a + a * b := add_le_add
          (mul_le_mul_of_nonneg_right (min_le_right a b) ha)
          (mul_le_mul_of_nonneg_right (min_le_left a b) hb)
        _ = 2 * (a * b) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_84604.main := by
  intro X _ a b ha hb
  constructor
  · constructor
    · exact Finset.sum_le_sum fun x _ ↦ (pointwiseBounds (a x) (b x) (ha x) (hb x)).1
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ ↦ (pointwiseBounds (a x) (b x) (ha x) (hb x)).2
  · intro c hc
    simp only [Finset.univ_unique, Finset.sum_singleton, min_self]
    linarith
