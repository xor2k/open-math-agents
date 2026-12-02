import OMAStatements.S_arxiv_2203_11037
import Mathlib

namespace OMA.H
open OMA.S_arxiv_2203_11037

theorem pos (w Z : ℕ → ℕ → ℝ) (hw : ∀ i j, 0 < w i j) (h11 : 0 < Z 1 1)
    (hoff : ∀ n m, ¬ (1 ≤ m ∧ m ≤ n) → Z n m = 0)
    (hrec : ∀ n m, 1 ≤ m → m ≤ n → (n, m) ≠ (1, 1) →
        Z n m = w n m * (Z (n - 1) m + Z n (m - 1))) :
    ∀ s, ∀ n m, n + m = s → 0 ≤ Z n m ∧ (1 ≤ m → m ≤ n → 0 < Z n m) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro n m hs
    by_cases ho : 1 ≤ m ∧ m ≤ n
    · by_cases h1 : (n, m) = (1, 1)
      · simp only [Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨h11.le, fun _ _ => h11⟩
      · have hA := ih (n - 1 + m) (by omega) (n - 1) m rfl
        have hB := ih (n + (m - 1)) (by omega) n (m - 1) rfl
        have hpos : 0 < Z (n - 1) m + Z n (m - 1) := by
          by_cases hmn : m < n
          · have := hA.2 (by omega) (by omega)
            linarith [hB.1]
          · have hm2 : 2 ≤ m := by
              by_contra hc
              apply h1
              simp only [Prod.mk.injEq]; omega
            have := hB.2 (by omega) (by omega)
            linarith [hA.1]
        have := mul_pos (hw n m) hpos
        rw [hrec n m ho.1 ho.2 h1]
        exact ⟨this.le, fun _ _ => this⟩
    · rw [hoff n m ho]
      exact ⟨le_refl _, fun a b => absurd ⟨a, b⟩ ho⟩

theorem step (w : ℕ → ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) :
    ∑ l ∈ Finset.Icc 2 (N+1), (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (N+1), w j 2
    = w (N+1) 2 * (∑ l ∈ Finset.Icc 2 N, (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l N, w j 2
      + ∏ i ∈ Finset.Icc 3 (N+1), w i 1) := by
  rw [Finset.sum_Icc_succ_top (a := 2) (b := N) (by omega), Finset.Icc_self, Finset.prod_singleton,
    mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_Icc] at hl
    rw [Finset.prod_Icc_succ_top (a := l) (b := N) (by omega)]
    ring
  · ring

theorem sol : type_of% @OMA.S_arxiv_2203_11037.main := by
  intro w Z hw h11 hoff hrec
  have P : ∀ n m, 1 ≤ m → m ≤ n → 0 < Z n m := fun n m h1 h2 =>
    (pos w Z hw h11 hoff hrec (n + m) n m rfl).2 h1 h2
  refine ⟨P, ?_, ?_⟩
  · intro n m hm hmn
    have e := hrec n m (by omega) hmn.le (by simp only [ne_eq, Prod.mk.injEq]; omega)
    have a1 := P (n - 1) m (by omega) (by omega)
    have a2 := P n (m - 1) (by omega) (by omega)
    have a3 := P (n - 1) (m - 1) (by omega) (by omega)
    simp only [U, V]
    constructor
    · rw [div_div_div_cancel_right₀ a3.ne', e]; field_simp
    · rw [div_div_div_cancel_right₀ a3.ne', e]; field_simp; ring
  · have z0 : ∀ n, Z n 0 = 0 := fun n => hoff n 0 (by omega)
    have z12 : Z 1 2 = 0 := hoff 1 2 (by omega)
    have row1 : ∀ N, 2 ≤ N → Z N 1 = Z 2 1 * ∏ i ∈ Finset.Icc 3 N, w i 1 := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ N hN ih =>
        rw [hrec (N + 1) 1 (by omega) (by omega) (by simp only [ne_eq, Prod.mk.injEq]; omega)]
        rw [Nat.add_sub_cancel, Nat.sub_self, z0, add_zero, ih,
          Finset.prod_Icc_succ_top (a := 3) (b := N) (by omega)]
        ring
    have row2 : ∀ N, 2 ≤ N → Z N 2 = Z 2 1 * ∑ l ∈ Finset.Icc 2 N,
          (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l N, w j 2 := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base =>
        rw [hrec 2 2 (by omega) (by omega) (by simp)]
        simp [z12]; ring
      | succ N hN ih =>
        rw [hrec (N + 1) 2 (by omega) (by omega) (by simp only [ne_eq, Prod.mk.injEq]; omega)]
        rw [Nat.add_sub_cancel, show (2:ℕ) - 1 = 1 from rfl, ih, row1 (N+1) (by omega), step w N hN]
        ring
    intro k
    rw [row2 (2 + k) (by omega), row2 2 le_rfl]
    have hz := P 2 1 (by omega) (by omega)
    have hw22 := hw 2 2
    simp only [Finset.Icc_self, Finset.sum_singleton,
      Finset.prod_singleton, show Finset.Icc 3 2 = ∅ from rfl, Finset.prod_empty, one_mul,
      show k + 2 = 2 + k by omega]
    field_simp
end OMA.H

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11037.main := OMA.H.sol
