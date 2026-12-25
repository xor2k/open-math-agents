import OMAStatements.S_mo_165568
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_165568.main := by
  intro r m M hm hsym hnn hfib
  have hid : ∀ c : Fin r → ℝ,
      (∑ i : Fin r, ∑ j : Fin r, c i * M i j * c j) =
        -(1 / 2 : ℝ) * ∑ i : Fin r, ∑ j : Fin r,
          M i j * m i * m j * (c i / m i - c j / m j) ^ 2 := fun c ↦ by
    have hexp : ∀ i j : Fin r,
        M i j * m i * m j * (c i / m i - c j / m j) ^ 2 =
          (c i) ^ 2 / m i * (M i j * m j) + (c j) ^ 2 / m j * (M j i * m i) -
            2 * (c i * M i j * c j) := fun i j ↦ by
      have hmi : m i ≠ 0 := ne_of_gt (hm i)
      have hmj : m j ≠ 0 := ne_of_gt (hm j)
      rw [hsym j i]; field_simp; ring
    have hsum1 : (∑ i : Fin r, ∑ j : Fin r, (c i) ^ 2 / m i * (M i j * m j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.mul_sum, hfib i, mul_zero]
    have hsum2 : (∑ i : Fin r, ∑ j : Fin r, (c j) ^ 2 / m j * (M j i * m i)) = 0 := by
      rw [Finset.sum_comm]
      exact hsum1
    calc (∑ i : Fin r, ∑ j : Fin r, c i * M i j * c j)
        = -(1 / 2 : ℝ) * (0 + 0 - 2 * ∑ i : Fin r, ∑ j : Fin r, c i * M i j * c j) := by ring
      _ = -(1 / 2 : ℝ) * ((∑ i : Fin r, ∑ j : Fin r, (c i) ^ 2 / m i * (M i j * m j)) +
            (∑ i : Fin r, ∑ j : Fin r, (c j) ^ 2 / m j * (M j i * m i)) -
            2 * ∑ i : Fin r, ∑ j : Fin r, c i * M i j * c j) := by rw [hsum1, hsum2]
      _ = -(1 / 2 : ℝ) * ∑ i : Fin r, ∑ j : Fin r,
            M i j * m i * m j * (c i / m i - c j / m j) ^ 2 := by
          congr 1
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ (hexp i j).symm
  have hterm_nn : ∀ (c : Fin r → ℝ) (i j : Fin r),
      0 ≤ M i j * m i * m j * (c i / m i - c j / m j) ^ 2 := fun c i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hnn i j hij) (hm i).le) (hm j).le) (sq_nonneg _)
  refine ⟨hid, fun c ↦ ?_, fun hpos c ↦ ?_⟩
  · rw [hid c]
    have hsum_nn : 0 ≤ ∑ i : Fin r, ∑ j : Fin r,
        M i j * m i * m j * (c i / m i - c j / m j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn c i j
    linarith
  · rw [hid c]
    constructor
    · intro h0 i j
      by_cases hij : i = j
      · subst hij; rfl
      · have hsum0 : (∑ a : Fin r, ∑ b : Fin r,
            M a b * m a * m b * (c a / m a - c b / m b) ^ 2) = 0 := by linarith
        have hi0 : (∑ b : Fin r, M i b * m i * m b * (c i / m i - c b / m b) ^ 2) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
            Finset.sum_nonneg fun b _ ↦ hterm_nn c a b)).mp hsum0 i (Finset.mem_univ i)
        have hij0 : M i j * m i * m j * (c i / m i - c j / m j) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ hterm_nn c i b)).mp hi0 j (Finset.mem_univ j)
        have hcoef : 0 < M i j * m i * m j := mul_pos (mul_pos (hpos i j hij) (hm i)) (hm j)
        have hsq0 : (c i / m i - c j / m j) ^ 2 = 0 := (mul_eq_zero.mp hij0).resolve_left (ne_of_gt hcoef)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · intro hconst
      have hsum0 : (∑ i : Fin r, ∑ j : Fin r,
          M i j * m i * m j * (c i / m i - c j / m j) ^ 2) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [hconst i j, sub_self, zero_pow (by decide), mul_zero]
      rw [hsum0, mul_zero]
