import OMAStatements.S_mo_390572

open Finset
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_390572.main := by
  intro m n rows hrows x q hx hxrows hq
  -- Floor the prefix sums and take their successive differences.
  let partialSum (k : ℕ) : ℝ := ∑ j ∈ range k, x j
  let y (j : ℕ) : ℤ := ⌊partialSum (j + 1)⌋ - ⌊partialSum j⌋
  have hyPrefix (k : ℕ) : (∑ j ∈ range k, y j) = ⌊partialSum k⌋ := by
    simpa [y, partialSum] using Finset.sum_range_sub (fun k => ⌊partialSum k⌋) k
  have hyTotal : (∑ j ∈ range n, y j) = q := by
    rw [hyPrefix, show partialSum n = (q : ℝ) from hq, Int.floor_intCast]
  -- An integral difference of prefix sums survives flooring both endpoints.
  have hyInterval {l r : ℕ} (hlr : l ≤ r) (z : ℤ)
      (hz : (∑ j ∈ Ico l r, x j) = (z : ℝ)) : (∑ j ∈ Ico l r, y j) = z := by
    rw [Finset.sum_Ico_eq_sub x hlr] at hz
    have he : partialSum r = partialSum l + (z : ℝ) := by
      dsimp [partialSum]
      linarith only [hz]
    rw [Finset.sum_Ico_eq_sub y hlr, hyPrefix, hyPrefix, he, Int.floor_add_intCast]
    abel
  refine ⟨y, ?_, ?_, hyTotal⟩
  · intro j hj
    have hstep : partialSum (j + 1) = partialSum j + x j := Finset.sum_range_succ x j
    obtain ⟨hx₀, hx₁⟩ := hx j hj
    have hlo : ⌊partialSum j⌋ ≤ ⌊partialSum (j + 1)⌋ := Int.floor_mono (by
      rw [hstep]
      exact le_add_of_nonneg_right hx₀)
    have hhi : ⌊partialSum (j + 1)⌋ ≤ ⌊partialSum j + 1⌋ := Int.floor_mono (by
      rw [hstep]
      exact add_le_add_right hx₁ _)
    rw [Int.floor_add_one] at hhi
    dsimp [y]
    omega
  · intro i
    obtain ⟨l, r, hlr, hrn, hrow | hrow⟩ := hrows i
    · rw [hrow]
      exact hyInterval hlr 1 (by simpa [hrow] using hxrows i)
    · have hsub : Ico l r ⊆ range n := by
        intro j hj
        exact mem_range.mpr ((mem_Ico.mp hj).2.trans_le hrn)
      have hsum := hxrows i
      rw [hrow, Finset.sum_sdiff_eq_sub hsub, hq] at hsum
      have hxInterval : (∑ j ∈ Ico l r, x j) = ((q - 1 : ℤ) : ℝ) := by
        push_cast
        linarith only [hsum]
      rw [hrow, Finset.sum_sdiff_eq_sub hsub, hyTotal, hyInterval hlr (q - 1) hxInterval]
      omega
