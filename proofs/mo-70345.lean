import OMAStatements.S_mo_70345
import Mathlib

namespace OMA.S_mo_70345.Aux

lemma S_eq (x : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    S x n = ∑ i ∈ Finset.Icc 1 n, x i ^ 2 - (∑ i ∈ Finset.Icc 1 n, x i) ^ 2 / n := by
  unfold S mean
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1 : ∀ i, (x i - (∑ i ∈ Finset.Icc 1 n, x i) / n) ^ 2
      = x i ^ 2 - 2 * x i * ((∑ i ∈ Finset.Icc 1 n, x i) / n) + ((∑ i ∈ Finset.Icc 1 n, x i) / n) ^ 2 := by
    intro i; ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  field_simp
  ring

end OMA.S_mo_70345.Aux

theorem OMA.solution : type_of% @OMA.S_mo_70345.main := by
  intro x n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [OMA.S_mo_70345.S, OMA.S_mo_70345.mean]
  · rw [OMA.S_mo_70345.Aux.S_eq x (n+1) (by omega), OMA.S_mo_70345.Aux.S_eq x n hn]
    have hs : ∑ i ∈ Finset.Icc 1 (n+1), x i = ∑ i ∈ Finset.Icc 1 n, x i + x (n+1) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    have hs2 : ∑ i ∈ Finset.Icc 1 (n+1), x i ^ 2 = ∑ i ∈ Finset.Icc 1 n, x i ^ 2 + x (n+1) ^ 2 := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hs, hs2]
    unfold OMA.S_mo_70345.mean
    have hn' : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
