import OMAStatements.S_oeis_a103990
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.S_oeis_a103990

private theorem regular_zero_succ (j : ℕ) : regular 0 (j + 1) = (j : ℚ) + 1 := by
  induction j with
  | zero => norm_num [regular]
  | succ j ih =>
    rw [regular]
    simp [boundary, ih, Nat.cast_succ]
    field_simp

private theorem regular_one (j : ℕ) : regular 1 j = -2 / ((j : ℚ) + 1) := by
  induction j with
  | zero => norm_num [regular, boundary]
  | succ j ih =>
    rw [regular]
    simp [boundary, ih, Nat.cast_succ]
    field_simp
    ring

private theorem regular_of_two_le (i j : ℕ) (hi : 2 ≤ i) : regular i j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  have hb (m : ℕ) : boundary (k + 2) m = 0 := by
    cases m <;> rfl
  induction j with
  | zero => simp [regular, hb]
  | succ j ih => simp [regular, hb, ih]

private theorem lower_zero_succ (j : ℕ) :
    lower 0 (j + 1) = -((j : ℚ) + 1)^2 + ((j : ℚ) + 1) - 2 := by
  cases j with
  | zero => norm_num [lower, regular, boundary]
  | succ j =>
    simp [lower, regular_zero_succ, regular_one, Nat.cast_succ]
    field_simp
    ring

private theorem lower_one (j : ℕ) :
    lower 1 j = 2 * (j : ℚ) + 4 + 8 / ((j : ℚ) + 2) - 4 / ((j : ℚ) + 1) := by
  simp [lower, regular_zero_succ, regular_one, Nat.cast_add,
    regular_of_two_le 2 _ (by decide)]
  field_simp
  ring

private theorem lower_two (j : ℕ) :
    lower 2 j = 8 / ((j : ℚ) + 4) - 16 / ((j : ℚ) + 3) := by
  simp [lower, regular_one, Nat.cast_add, regular_of_two_le 2 _ (by decide),
    regular_of_two_le 3 _ (by decide)]
  field_simp
  ring

private theorem lower_of_three_le (i j : ℕ) (hi : 3 ≤ i) : lower i j = 0 := by
  unfold lower
  simp [regular_of_two_le i _ (by omega), regular_of_two_le (i - 1) _ (by omega),
    regular_of_two_le (i + 1) _ (by omega)]

private theorem pole_zero (j : ℕ) :
    pole 0 j = -((j : ℚ)^3 + 5 * (j : ℚ)) / (3 * ((j : ℚ) + 1)) := by
  induction j with
  | zero => norm_num [pole, lower]
  | succ j ih =>
    rw [pole, ih, lower_zero_succ]
    push_cast
    field_simp
    ring

private theorem pole_one (j : ℕ) :
    pole 1 j = (3 * (j : ℚ)^3 + 23 * (j : ℚ)^2 + 70 * (j : ℚ) + 48) /
      (6 * ((j : ℚ) + 2) * ((j : ℚ) + 3)) := by
  induction j with
  | zero => norm_num [pole, lower_one]
  | succ j ih =>
    rw [pole, ih, lower_one]
    push_cast
    field_simp
    ring

private theorem pole_two (j : ℕ) :
    pole 2 j = -(6 * (j : ℚ) + 40) / (3 * ((j : ℚ) + 4) * ((j : ℚ) + 5)) := by
  induction j with
  | zero => norm_num [pole, lower_two]
  | succ j ih =>
    rw [pole, ih, lower_two]
    push_cast
    field_simp
    ring

private theorem pole_of_three_le (i j : ℕ) (hi : 3 ≤ i) : pole i j = 0 := by
  induction j with
  | zero => simp [pole, lower_of_three_le i _ hi]
  | succ j ih => simp [pole, lower_of_three_le i _ hi, ih]

end OMA.S_oeis_a103990

open OMA.S_oeis_a103990 in
theorem OMA.solution : type_of% @OMA.S_oeis_a103990.main := by
  intro n hn
  by_cases h : n = 1
  · subst n
    norm_num [endpoint, Finset.sum_range_succ, pole_zero, pole_one]
  have h2 : 2 ≤ n := by omega
  have hsum : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * pole i (2 * (n - i))) =
      ∑ i ∈ Finset.range 3, (n.choose i : ℚ) * pole i (2 * (n - i)) := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro i _ hi
    rw [pole_of_three_le i _ (by simpa only [Finset.mem_range, not_lt] using hi), mul_zero]
  rw [endpoint, hsum]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hk1 : k + 2 - 1 = k + 1 := by omega
  have hk2 : k + 2 - 2 = k := by omega
  simp [Finset.sum_range_succ, Nat.cast_choose_two, pole_zero, pole_one, pole_two,
    hk1, hk2]
  field_simp
  ring
