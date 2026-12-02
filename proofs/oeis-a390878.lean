import OMAStatements.S_oeis_a390878
import Mathlib

namespace H390878
open OMA.S_oeis_a390878

theorem loop_len {α : Type*} (R : α → α → Bool) : ∀ (l : List α) (b : α) (g : List α) (acc : List (List α)),
    (List.splitBy.loop R l b g acc).length = acc.length + 1 + ((b::l).zip l).countP (fun p => !R p.1 p.2) := by
  intro l
  induction l with
  | nil => intro b g acc; simp [List.splitBy.loop]
  | cons a as ih =>
    intro b g acc
    cases h : R b a with
    | true => simp [List.splitBy.loop, h, ih]
    | false => simp [List.splitBy.loop, h, ih]; omega

theorem split_len {α : Type*} (R : α → α → Bool) (l : List α) (hl : l ≠ []) :
    (l.splitBy R).length = 1 + (l.zip l.tail).countP (fun p => !R p.1 p.2) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a as => simp [List.splitBy, loop_len]


theorem zip_mem : ∀ (l : List ℕ), l.Pairwise (· < ·) → ∀ x y, (x, y) ∈ l.zip l.tail →
    x < y ∧ x ∈ l ∧ y ∈ l ∧ ∀ d ∈ l, ¬ (x < d ∧ d < y)
  | [], _, x, y, h => by simp at h
  | [a], _, x, y, h => by simp at h
  | a :: b :: t, hp, x, y, h => by
    have hp' : (b :: t).Pairwise (· < ·) := hp.of_cons
    have hzip : (a :: b :: t).zip (a :: b :: t).tail = (a, b) :: (b :: t).zip (b :: t).tail := by
      simp
    rw [hzip, List.mem_cons] at h
    rcases h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hab : x < y := List.rel_of_pairwise_cons hp (by simp)
      refine ⟨hab, by simp, by simp, ?_⟩
      intro d hd ⟨h1, h2⟩
      simp only [List.mem_cons] at hd
      rcases hd with rfl | rfl | hd
      · omega
      · omega
      · have := List.rel_of_pairwise_cons hp' hd; omega
    · obtain ⟨h1, h2, h3, h4⟩ := zip_mem (b :: t) hp' x y h
      refine ⟨h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3, ?_⟩
      intro d hd hdd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · have := List.rel_of_pairwise_cons hp h2; omega
      · exact h4 d (by simpa using hd) hdd

theorem local_eq (k : ℕ) (hk : 1 ≤ k) : (denseBlocks k).length = a237271 k := by
  have hsort : (sortedDivisors k).Pairwise (· < ·) := by
    unfold sortedDivisors; exact Finset.sortedLT_sort _ |>.pairwise
  have hne : sortedDivisors k ≠ [] := by
    intro h
    have : (1 : ℕ) ∈ sortedDivisors k := by
      unfold sortedDivisors; rw [Finset.mem_sort]; simp; omega
    rw [h] at this; simp at this
  unfold denseBlocks a237271
  rw [split_len _ _ hne]
  congr 1
  apply List.countP_congr
  intro p hp
  obtain ⟨x, y⟩ := p
  obtain ⟨h1, h2, h3, h4⟩ := zip_mem _ hsort x y hp
  have hy : y ∣ k := by
    unfold sortedDivisors at h3; rw [Finset.mem_sort] at h3; exact (Nat.mem_divisors.mp h3).1
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le, decide_eq_true_eq]
  constructor
  · intro hxy
    refine ⟨?_, by omega⟩
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨m, hm⟩ := hodd
    apply h4 m _ ⟨by omega, by omega⟩
    unfold sortedDivisors; rw [Finset.mem_sort, Nat.mem_divisors]
    exact ⟨Dvd.dvd.trans ⟨2, by omega⟩ hy, by omega⟩
  · rintro ⟨hodd, hle⟩
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hodd; exact Nat.not_odd_iff_even.mpr (even_two_mul x) hodd

theorem sumFM {β : Type*} (f : β → List ℕ) : ∀ l : List β,
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum
  | [] => by simp
  | a :: l => by simp [List.flatMap_cons, List.sum_append, sumFM f l]

end H390878

theorem OMA.solution : type_of% @OMA.S_oeis_a390878.main := by
  intro n _
  unfold OMA.S_oeis_a390878.totalDenseBlocks OMA.S_oeis_a390878.integerRow OMA.S_oeis_a390878.a
  rw [List.map_flatMap, H390878.sumFM]
  simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
  rw [List.map_reverse, List.sum_reverse]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [H390878.local_eq (j + 1) (by omega)]
