import OMAStatements.S_mo_438478
import Mathlib

namespace OMA.H438478

open OMA.S_mo_438478

def gen : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, m => if n = 0 then [[]] else
      (List.range' 1 (min n m)).flatMap (fun k => (gen f (n - k) k).map (k :: ·))

lemma gen_complete : ∀ (f n m : ℕ) (l : List ℕ), l.Pairwise (· ≥ ·) → (∀ x ∈ l, 0 < x) →
    l.sum = n → n ≤ f → (∀ x ∈ l, x ≤ m) → l ∈ gen f n m := by
  intro f
  induction f with
  | zero =>
    intro n m l _ hpos hs hn _
    have : n = 0 := by omega
    subst this
    have : l = [] := by
      cases l with
      | nil => rfl
      | cons a t =>
        have := hpos a (by simp)
        simp at hs; omega
    subst this
    simp [gen]
  | succ f ih =>
    intro n m l hp hpos hs hn hm
    cases l with
    | nil =>
      have : n = 0 := by simpa using hs.symm
      subst this; simp [gen]
    | cons k t =>
      have hk := hpos k (by simp)
      have hkm := hm k (by simp)
      simp only [List.sum_cons] at hs
      have hn0 : n ≠ 0 := by omega
      unfold gen
      rw [if_neg hn0]
      simp only [List.mem_flatMap, List.mem_map, List.mem_range'_1]
      refine ⟨k, ⟨by omega, by omega⟩, t, ?_, rfl⟩
      apply ih
      · exact (List.pairwise_cons.mp hp).2
      · intro x hx; exact hpos x (by simp [hx])
      · omega
      · omega
      · intro x hx; exact (List.pairwise_cons.mp hp).1 x hx

lemma c12 : ∀ l ∈ gen 12 12 12,
    ((hookDim l = 3696 ↔ l = [6, 3, 1, 1, 1] ∨ l = [5, 2, 2, 1, 1, 1]) ∧ hookDim l ≠ 7392) := by
  decide +kernel

lemma c13 : ∀ l ∈ gen 13 13 13,
    ((hookDim l = 6864 ↔ l = [7, 4, 1, 1] ∨ l = [4, 2, 2, 2, 1, 1, 1]) ∧ hookDim l ≠ 13728) := by
  decide +kernel

lemma c15 : ∀ l ∈ gen 15 15 15,
    ((hookDim l = 32032 ↔ l = [8, 5, 2] ∨ l = [3, 3, 2, 2, 2, 1, 1, 1]) ∧
        hookDim l ≠ 64064) := by
  decide +kernel

lemma mem (n : ℕ) (l : List ℕ) (h : IsPartition n l) : l ∈ gen n n n := by
  obtain ⟨h1, h2, h3⟩ := h
  refine gen_complete n n n l h1 h2 h3 le_rfl ?_
  intro x hx
  have := List.le_sum_of_mem hx
  omega

end OMA.H438478

theorem OMA.solution : type_of% @OMA.S_mo_438478.main :=
  ⟨fun l h => OMA.H438478.c12 l (OMA.H438478.mem _ l h),
   fun l h => OMA.H438478.c13 l (OMA.H438478.mem _ l h),
   fun l h => OMA.H438478.c15 l (OMA.H438478.mem _ l h)⟩
