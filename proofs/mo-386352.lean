import OMAStatements.S_mo_386352

open Finset OMA.S_mo_386352

private theorem emit_row_eq_zeta {m k : ℕ} (f : Mask m × Mask k → ZMod 2)
    (y : Mask m × Mask k) : emit (row f y.1) y.2 = zeta f y := by
  rw [zeta, sum_product_right]
  rfl

-- adapted from `sum_powerset_pow_card` in Green92.green_92.variants.chase_upper.R1.H1.lean
private theorem sum_subset_counts {α : Type*} (A : Finset α) :
    ∑ S ∈ A.powerset, S.powerset.card = 3 ^ A.card := by
  classical
  simp only [card_powerset]
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [sum_powerset_insert ha, card_insert_of_notMem ha]
    have h : (∑ S ∈ A.powerset, (2 : ℕ) ^ (insert a S).card) =
        2 * ∑ S ∈ A.powerset, 2 ^ S.card := by
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      have haS : a ∉ S := fun h => ha (mem_powerset.mp hS h)
      rw [card_insert_of_notMem haS, pow_succ']
    rw [h, ih, pow_succ]
    ring

private theorem sum_mask_counts (d : ℕ) :
    ∑ s : Mask d, s.powerset.card = 3 ^ d := by
  simpa using sum_subset_counts (univ : Mask d)

private theorem cells_eq (k : ℕ) : cells k = 2 ^ k := by
  simp [cells, Fintype.card_finset]

private theorem operations_eq (m k : ℕ) :
    operations m k = 3 ^ m * 2 ^ k + 2 ^ m * 3 ^ k := by
  have hc (d : ℕ) : Fintype.card (Mask d) = 2 ^ d := cells_eq d
  simp only [operations, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hc,
    sum_mask_counts]
  rw [← mul_sum, sum_mask_counts]
  simp [mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_386352.main := by
  intro n
  let k := n / 2
  let e := n % 2
  have hn : n = 2 * k + e := by dsimp [k, e]; omega
  have he : e < 2 := Nat.mod_lt _ (by decide)
  refine ⟨k + e, k, by omega, emit_row_eq_zeta, ?_, ?_⟩
  · rw [operations_eq]
    push_cast
    have hbase : (6 : ℝ) ^ k ≤ ((5 / 2 : ℝ) ^ 2) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hparity : (3 : ℝ) ^ e + 2 ^ e ≤ 3 * (5 / 2 : ℝ) ^ e := by
      interval_cases e <;> norm_num
    calc
      (3 : ℝ) ^ (k + e) * 2 ^ k + 2 ^ (k + e) * 3 ^ k =
          6 ^ k * (3 ^ e + 2 ^ e) := by
        rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_pow]
        simp only [pow_add]
        ring
      _ ≤ ((5 / 2 : ℝ) ^ 2) ^ k * (3 * (5 / 2 : ℝ) ^ e) :=
        mul_le_mul hbase hparity (by positivity) (by positivity)
      _ = 3 * (5 / 2 : ℝ) ^ n := by
        rw [hn, pow_add, pow_mul]
        ring
  · rw [cells_eq, hn]
    push_cast
    rw [pow_add, pow_mul]
    calc
      (2 : ℝ) ^ k ≤ ((3 / 2 : ℝ) ^ 2) ^ k :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ ≤ ((3 / 2 : ℝ) ^ 2) ^ k * (3 / 2 : ℝ) ^ e :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
