import OMAStatements.S_mo_253468
import Mathlib

namespace OMA_Helpers
noncomputable def xs : ℕ → ℝ
  | 0 => 1
  | n+1 => xs n - (1/((n:ℝ)+1)) * (4 * (xs n)^3)

lemma xs_ge (n : ℕ) : (n:ℝ)+1 ≤ (xs n)^2 := by
  induction n with
  | zero => simp [xs]
  | succ n ih =>
    have hpos : (0:ℝ) < n+1 := by positivity
    have ht : 1 ≤ (xs n)^2/((n:ℝ)+1) := by rw [le_div_iff₀ hpos]; linarith
    have e : xs (n+1)^2 = (xs n)^2*(1-4*((xs n)^2/((n:ℝ)+1)))^2 := by
      rw [show xs (n+1) = xs n*(1-4*((xs n)^2/((n:ℝ)+1))) by simp only [xs]; ring]; ring
    have h9 : 9 ≤ (1-4*((xs n)^2/((n:ℝ)+1)))^2 := by nlinarith
    have h0 : 0 ≤ (xs n)^2 := sq_nonneg _
    rw [e]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h9 h0]

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253468.main) := by
  intro h
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x^4) := (by decide : Even 4).convexOn_pow
  have hsum : Summable (fun n : ℕ => (1/((n:ℝ)+1))^2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    simpa using this
  have key := h (fun x : ℝ => x^4) (fun n : ℕ => 1/((n:ℝ)+1)) OMA_Helpers.xs 0 hconv
    (fun y => by simp; positivity)
    (fun y hy => by simpa using hy)
    (fun n => by positivity)
    (fun a b hab => one_div_le_one_div_of_le (by positivity) (by
      have : (a:ℝ) ≤ b := by exact_mod_cast hab
      linarith))
    (by simpa using Real.tendsto_sum_range_one_div_nat_succ_atTop)
    hsum
    (fun n => ⟨4 * (OMA_Helpers.xs n)^3, fun y => by
      nlinarith [mul_nonneg (sq_nonneg (y - OMA_Helpers.xs n)) (by positivity : (0:ℝ) ≤ (y + OMA_Helpers.xs n)^2 + 2 * (OMA_Helpers.xs n)^2)], rfl⟩)
  have := (key.eventually (Metric.ball_mem_nhds 0 one_pos)).exists
  obtain ⟨n, hn⟩ := this
  have h1 := OMA_Helpers.xs_ge n
  have h2 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [Real.dist_eq, sub_zero] at hn
  have := abs_lt.mp hn
  nlinarith [this.1, this.2]
