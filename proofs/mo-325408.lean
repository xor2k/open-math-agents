import OMAStatements.S_mo_325408
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_325408.main := by
  intro a d q C k hq0 hq1 hC h
  have hs : Summable (fun n : ℕ => C * ((n : ℝ)^k * q^n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one k
      (by rwa [Real.norm_of_nonneg hq0])).mul_left C
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [h] with n hn
  obtain ⟨hd, h1, h2⟩ := hn
  rw [Real.norm_eq_abs, abs_abs, abs_div, abs_of_pos hd, div_eq_mul_one_div]
  calc |a n| * (1 / d n) ≤ q^n * (C * (n : ℝ)^k) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = C * ((n : ℝ)^k * q^n) := by ring
