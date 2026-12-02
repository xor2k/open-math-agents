import OMAStatements.S_mo_332314
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332314.main := by
  intro ι _ s g y hy hg
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
  calc (∑ i ∈ s.filter (fun i => g i ≤ y), ((1:ℕ):ℝ))
      ≤ ∑ i ∈ s.filter (fun i => g i ≤ y), y * (g i)⁻¹ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_filter] at hi
        have := hg i hi.1
        rw [Nat.cast_one, ← div_eq_mul_inv, le_div_iff₀ this]
        linarith [hi.2]
    _ ≤ ∑ i ∈ s, y * (g i)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro i hi _
        exact mul_nonneg hy (inv_nonneg.mpr (hg i hi).le)
