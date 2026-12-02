import OMAReductions.R_Erdos1201_erdos_1201_R3
import Mathlib

/-!
Given eventual density bounds `(j - 1) x ≤ j · count(x)` for each `j ≥ 1`, choose `j` with
`1/j < η`; then eventually `count(x)/x ≥ 1 - 1/j ≥ 1 - η`, so the liminf is at least `1 - η`.
The case `η = ⊤` is trivial since `1 - ⊤ = ⊥`.
-/

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos1201_erdos_1201_R3.H1 := by
  intro h ε hε η hη
  obtain ⟨k, N₀, hk⟩ := h ε hε 1 one_pos
  induction η using EReal.rec with
  | bot => exact absurd hη (by simp)
  | top => exact ⟨k, by simp⟩
  | coe t =>
    have ht : (0 : ℝ) < t := by exact_mod_cast hη
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / t)
    have hjpos : (0 : ℝ) < j := lt_trans (by positivity) hj
    have hj0 : 0 < j := by exact_mod_cast hjpos
    obtain ⟨k, N₀, hk⟩ := h ε hε j hj0
    refine ⟨k, ?_⟩
    have key : ((1 - t : ℝ) : EReal) ≤ Filter.liminf (fun x : ℕ ↦
        (((Nat.count (· ∈ Erdos1201.Erdos1201Set ε k) x : ℝ) : EReal) / ((x : ℝ) : EReal)))
        Filter.atTop := by
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with x hx
      have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast le_trans (le_max_right _ _) hx
      have hx0 : (0 : ℝ) < x := by linarith
      have h1 := hk x (le_trans (le_max_left _ _) hx)
      have h1' : ((j : ℝ) - 1) * x ≤ j * (Nat.count (· ∈ Erdos1201.Erdos1201Set ε k) x : ℝ) := by
        have : (((j - 1 : ℕ) : ℝ)) = (j : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        have h3 := (Nat.cast_le (α := ℝ)).2 h1
        rw [Nat.cast_mul, Nat.cast_mul, this] at h3
        exact h3
      have : 1 - t ≤ (Nat.count (· ∈ Erdos1201.Erdos1201Set ε k) x : ℝ) / x := by
        rw [le_div_iff₀ hx0]
        have : 1 / (j : ℝ) < t := by
          rw [div_lt_iff₀ hjpos]; rw [div_lt_iff₀ ht] at hj; linarith
        have h2 : 1 - t ≤ ((j : ℝ) - 1) / j := by
          rw [le_div_iff₀ hjpos]
          have : 1 < t * j := by rwa [div_lt_iff₀ ht, mul_comm] at hj
          nlinarith
        calc (1 - t) * x ≤ ((j : ℝ) - 1) / j * x := by gcongr
          _ ≤ _ := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hjpos]; linarith
      rw [← EReal.coe_div]
      exact EReal.coe_le_coe_iff.2 this
    simpa using key
