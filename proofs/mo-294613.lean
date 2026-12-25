import OMAStatements.S_mo_294613
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_294613.main := by
  constructor
  · intro n α x hx
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact tsum_geometric_of_norm_lt_one (hx j)
  · intro R _ α β
    dsimp only
    set c : ℕ → R := fun m ↦ ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j)
    have hc0 : c 0 = 1 := by simp [c]
    have hc1 : c 1 = α + β := by simp [c, Finset.sum_range_succ, add_comm]
    have hrec : ∀ m : ℕ, c (m + 2) = (α + β) * c (m + 1) - α * β * c m := by
      intro m
      have hsplit : ∀ k : ℕ, c (k + 1) = β * c k + α ^ (k + 1) := by
        intro k
        simp only [c, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        rw [mul_add, Finset.mul_sum]
        rw [show α ^ k * β ^ (k + 1 - k) = β * α ^ k by rw [show k + 1 - k = 1 by omega, pow_one]; ring]
        congr 2
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt : j < k := Finset.mem_range.mp hj
        rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]; ring
      have h1 := hsplit (m + 1)
      have h2 := hsplit m
      calc c (m + 2) = β * c (m + 1) + α ^ (m + 2) := h1
        _ = β * c (m + 1) + α * (α ^ (m + 1)) := by rw [pow_succ]; ring
        _ = β * c (m + 1) + α * (c (m + 1) - β * c m) := by rw [h2]; ring
        _ = (α + β) * c (m + 1) - α * β * c m := by ring
    refine ⟨hc0, hc1, hrec, fun x N ↦ ?_⟩
    induction N with
    | zero =>
      have hsum1 : (∑ m ∈ Finset.range 1, c m * x ^ m) = 1 := by
        rw [Finset.sum_range_one, pow_zero, mul_one, hc0]
      rw [hsum1]
      change (1 - (α + β) * x + α * β * x ^ 2) * 1 =
        1 - c 1 * x ^ 1 + α * β * c 0 * x ^ 2
      rw [hc0, hc1]; ring
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      change 1 - c (N + 1) * x ^ (N + 1) + α * β * c N * x ^ (N + 2) +
          (1 - (α + β) * x + α * β * x ^ 2) * (c (N + 1) * x ^ (N + 1)) =
        1 - c (N + 2) * x ^ (N + 2) + α * β * c (N + 1) * x ^ (N + 3)
      rw [hrec N]; ring
