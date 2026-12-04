import OMAStatements.S_oeis_a103990
import Mathlib

open OMA.S_oeis_a103990

namespace OEISA103990

lemma reg_zero (j : Nat) : regular 0 (j + 1) = (j : ℚ) + 1 := by
  induction j with
  | zero => norm_num [regular]
  | succ j ih =>
    rw [regular, ih]
    simp [boundary, Nat.cast_succ]
    field_simp

lemma reg_one (j : Nat) : regular 1 j = -2 / ((j : ℚ) + 1) := by
  induction j with
  | zero => norm_num [regular, boundary]
  | succ j ih =>
    rw [regular, ih]
    norm_num [boundary, Nat.cast_succ]
    field_simp
    ring

lemma reg_large (i j : Nat) : regular (i + 2) j = 0 := by
  induction j with
  | zero => simp [regular, boundary]
  | succ j ih => simp [regular, boundary, ih]

lemma low_zero (j : Nat) :
    lower 0 (j + 1) = ((j : ℚ) + 1) - ((j : ℚ) + 1)^2 - 2 := by
  simp [lower, reg_zero, reg_one, Nat.cast_succ]
  field_simp
  ring

lemma low_one (j : Nat) :
    lower 1 j = 2 * (j : ℚ) + 4 + 8 / ((j : ℚ) + 2) - 4 / ((j : ℚ) + 1) := by
  simp [lower, reg_zero, reg_one, reg_large, Nat.cast_succ]
  field_simp
  ring

lemma low_two (j : Nat) :
    lower 2 j = 8 / ((j : ℚ) + 4) - 16 / ((j : ℚ) + 3) := by
  simp [lower, reg_one, reg_large, Nat.cast_succ]
  field_simp
  ring

lemma low_large (i j : Nat) : lower (i + 3) j = 0 := by
  have h₁ : i + 3 = (i + 1) + 2 := by omega
  have h₂ : i + 3 - 1 = i + 2 := by omega
  have h₃ : i + 3 + 1 = (i + 2) + 2 := by omega
  unfold lower
  rw [h₂, h₃, h₁]
  simp [reg_large]

lemma pol_zero (j : Nat) :
    pole 0 j = (j : ℚ) * (1 - (j : ℚ)) / 3 - 2 * (j : ℚ) / ((j : ℚ) + 1) := by
  induction j with
  | zero => norm_num [pole, lower]
  | succ j ih =>
    rw [pole, ih, low_zero]
    norm_num [Nat.cast_succ]
    field_simp
    ring

lemma pol_one (j : Nat) :
    pole 1 j = (j : ℚ) / 2 + 4 / 3 - 4 / ((j : ℚ) + 2) + 6 / ((j : ℚ) + 3) := by
  induction j with
  | zero => norm_num [pole, low_one]
  | succ j ih =>
    rw [pole, ih, low_one]
    norm_num [Nat.cast_succ]
    field_simp
    ring

lemma pol_two (j : Nat) :
    pole 2 j = -16 / (3 * ((j : ℚ) + 4)) + 10 / (3 * ((j : ℚ) + 5)) := by
  induction j with
  | zero => norm_num [pole, low_two]
  | succ j ih =>
    rw [pole, ih, low_two]
    norm_num [Nat.cast_succ]
    field_simp
    ring

lemma pol_large (i j : Nat) : pole (i + 3) j = 0 := by
  induction j with
  | zero => simp [pole, low_large]
  | succ j ih => simp [pole, low_large, ih]

lemma choose_two_cast (n : Nat) :
    (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ]
    push_cast
    rw [Nat.choose_one_right, ih]
    ring

end OEISA103990

open OEISA103990

theorem OMA.solution : type_of% @OMA.S_oeis_a103990.main := by
  intro n hn
  by_cases hn' : 2 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hs :
        ∑ i ∈ Finset.range (m + 2 + 1), ((m + 2).choose i : ℚ) * pole i (2 * (m + 2 - i)) =
        ∑ i ∈ Finset.range 3, ((m + 2).choose i : ℚ) * pole i (2 * (m + 2 - i)) := by
      symm
      apply Finset.sum_subset
        (Finset.range_subset_range.mpr (by omega : 3 ≤ m + 2 + 1))
      intro i _ hi
      have hh : 3 ≤ i := by simpa [Finset.mem_range] using hi
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 3 := ⟨i - 3, by omega⟩
      simp [pol_large]
    rw [endpoint, hs]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose_zero_right, Nat.choose_one_right, pol_zero, pol_one, pol_two,
      choose_two_cast, Nat.cast_mul, Nat.cast_add, show m + 2 - 1 = m + 1 by omega]
    field_simp
    ring
  · have h : n = 1 := by omega
    subst n
    clear hn hn'
    norm_num [endpoint, Finset.sum_range_succ, pol_zero, pol_one]
