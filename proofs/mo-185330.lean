import OMAStatements.S_mo_185330
import Mathlib

namespace OMA.S_mo_185330

theorem sig_1_1 (x : Fin 1 → ℝ) : sigma 1 1 x = x 0 := by
  have e : (Finset.univ : Finset (Fin 1)).powersetCard 1 = {{0}} := by decide
  rw [sigma, e]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring

theorem sig_2_1 (x : Fin 2 → ℝ) : sigma 2 1 x = x 0 + x 1 := by
  have e : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  rw [sigma, e]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring

theorem sig_2_2 (x : Fin 2 → ℝ) : sigma 2 2 x = x 0*x 1 := by
  have e : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {{0, 1}} := by decide
  rw [sigma, e]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring

theorem sig_3_1 (x : Fin 3 → ℝ) : sigma 3 1 x = x 0 + x 1 + x 2 := by
  have e : (Finset.univ : Finset (Fin 3)).powersetCard 1 = {{0}, {1}, {2}} := by decide
  rw [sigma, e]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring

theorem sig_3_2 (x : Fin 3 → ℝ) : sigma 3 2 x = x 0*x 1 + x 0*x 2 + x 1*x 2 := by
  have e : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by decide
  rw [sigma, e]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring

theorem sig_3_3 (x : Fin 3 → ℝ) : sigma 3 3 x = x 0*x 1*x 2 := by
  have e : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {{0, 1, 2}} := by decide
  rw [sigma, e]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring

theorem sig_4_1 (x : Fin 4 → ℝ) : sigma 4 1 x = x 0 + x 1 + x 2 + x 3 := by
  have e : (Finset.univ : Finset (Fin 4)).powersetCard 1 = {{0}, {1}, {2}, {3}} := by decide
  rw [sigma, e]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring

theorem sig_4_2 (x : Fin 4 → ℝ) : sigma 4 2 x = x 0*x 1 + x 0*x 2 + x 0*x 3 + x 1*x 2 + x 1*x 3 + x 2*x 3 := by
  have e : (Finset.univ : Finset (Fin 4)).powersetCard 2 = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  rw [sigma, e]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring

theorem sig_4_3 (x : Fin 4 → ℝ) : sigma 4 3 x = x 0*x 1*x 2 + x 0*x 1*x 3 + x 0*x 2*x 3 + x 1*x 2*x 3 := by
  have e : (Finset.univ : Finset (Fin 4)).powersetCard 3 = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by decide
  rw [sigma, e]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring

theorem sig_4_4 (x : Fin 4 → ℝ) : sigma 4 4 x = x 0*x 1*x 2*x 3 := by
  have e : (Finset.univ : Finset (Fin 4)).powersetCard 4 = {{0, 1, 2, 3}} := by decide
  rw [sigma, e]
  repeat rw [Finset.sum_insert (by decide)]
  simp [Finset.prod_insert]
  try ring
theorem three (a b c : ℝ) (h1 : a + b + c = 0) (h2 : a * b + a * c + b * c = 0) : a = 0 := by
  have h : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  exact pow_eq_zero_iff two_ne_zero |>.1 h

theorem solution_aux : ∀ n : ℕ, n ≤ 4 → ∀ k : ℕ, 1 ≤ k → k + 1 ≤ n → ∀ x : Fin n → ℝ,
    (sigma n k x = 0 ∧ sigma n (k + 1) x = 0 ↔ n - k + 1 ≤ zeros n x) := by
  intro n hn k hk hkn x
  have hz : ∀ m (y : Fin m → ℝ), zeros m y = ∑ i, if y i = 0 then 1 else 0 := by
    intro m y; rw [zeros, Finset.card_filter]
  have hk3 : k ≤ 3 := by omega
  interval_cases n <;> interval_cases k <;> first | omega | skip
  all_goals
    simp only [Nat.reduceAdd, Nat.reduceSub, sig_2_1, sig_2_2, sig_3_1, sig_3_2, sig_3_3, sig_4_1, sig_4_2, sig_4_3, sig_4_4, hz, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]
    by_cases h0 : x 0 = 0 <;> try by_cases h1 : x 1 = 0
    all_goals try by_cases h2 : x 2 = 0
    all_goals try by_cases h3 : x 3 = 0
    all_goals simp [h0, h1, h2, h3]
    all_goals first
      | (intro g1 g2
         nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_pos_of_ne_zero ‹x 0 ≠ 0›, sq_pos_of_ne_zero ‹x 1 ≠ 0›])
      | (intro g1 g2
         first
         | exact absurd (three _ _ _ g1 g2) h1
         | exact absurd (three _ _ _ g1 g2) h0)
      | (intro g1 g2
         have a0 := inv_ne_zero h0
         have a1 := inv_ne_zero h1
         have a2 := inv_ne_zero h2
         have a3 := inv_ne_zero h3
         have k1 : (x 0)⁻¹ + (x 1)⁻¹ + (x 2)⁻¹ + (x 3)⁻¹ = 0 := by
           field_simp
           linarith
         have k2 : (x 0)⁻¹ * (x 1)⁻¹ + (x 0)⁻¹ * (x 2)⁻¹ + (x 0)⁻¹ * (x 3)⁻¹ + (x 1)⁻¹ * (x 2)⁻¹ + (x 1)⁻¹ * (x 3)⁻¹ + (x 2)⁻¹ * (x 3)⁻¹ = 0 := by
           field_simp
           linarith
         nlinarith [sq_pos_of_ne_zero a0, sq_nonneg (x 1)⁻¹, sq_nonneg (x 2)⁻¹, sq_nonneg (x 3)⁻¹])


end OMA.S_mo_185330

theorem OMA.solution : type_of% @OMA.S_mo_185330.main := by
  exact OMA.S_mo_185330.solution_aux
