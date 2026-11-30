import OMAStatements.S_mo_331466
import Mathlib

namespace OMA.P331466

open OMA.S_mo_331466

/-- Closed form of `R 1`. -/
lemma R1 : R 1 = fun t : ℝ => ((t - 1) / (t * (t + 1))) ^ 2 := by
  funext t
  simp [R, Finset.prod_range_succ]

/-- The derivative of `R 1`. -/
noncomputable def a (x : ℝ) : ℝ := 2 * (x - 1) * (-x ^ 2 + 2 * x + 1) / (x ^ 3 * (x + 1) ^ 3)

/-- The summand of `B 1`. -/
noncomputable def b (x : ℝ) : ℝ := (2 * x + 1) * (x - 1) * (x + 2) / (x ^ 4 * (x + 1) ^ 4)

/-- Telescoping potential. -/
noncomputable def G (x : ℝ) : ℝ := x * (x - 1) / (x + 1) ^ 4

lemma deriv_R1 {x : ℝ} (hx : 1 ≤ x) : deriv (R 1) x = a x := by
  have hx0 : x ≠ 0 := by positivity
  have hx1 : x + 1 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => (t - 1) / (t * (t + 1)))
      (((1 : ℝ) * (x * (x + 1)) - (x - 1) * (1 * (x + 1) + x * 1)) / (x * (x + 1)) ^ 2) x := by
    have hn : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id' x).sub_const 1
    have hd : HasDerivAt (fun t : ℝ => t * (t + 1)) (1 * (x + 1) + x * 1) x :=
      (hasDerivAt_id' x).mul ((hasDerivAt_id' x).add_const 1)
    exact hn.div hd (mul_ne_zero hx0 hx1)
  have h2 := h1.fun_pow 2
  rw [R1]
  rw [h2.deriv]
  unfold a
  norm_num
  field_simp
  ring

lemma ab_sum {x : ℝ} (hx : 1 ≤ x) : a x + b x = G x - G (x - 1) := by
  have hx0 : x ≠ 0 := by positivity
  have hx1 : x + 1 ≠ 0 := by positivity
  unfold a b G
  have : x - 1 + 1 = x := by ring
  rw [this]
  field_simp
  ring

lemma b_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ b x := by
  unfold b
  have : 0 ≤ x - 1 := by linarith
  positivity

lemma b_le {x : ℝ} (hx : 1 ≤ x) : b x ≤ 9 / x ^ 2 := by
  unfold b
  have hx0 : 0 < x := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ x - 1 := by linarith
  have h2 : (2 * x + 1) * (x - 1) * (x + 2) ≤ 9 * x ^ 3 := by nlinarith [mul_nonneg h1 hx0.le, sq_nonneg x]
  have h3 : x ^ 4 ≤ x ^ 4 * (x + 1) ^ 4 / x ^ 4 * 1 := by
    field_simp; nlinarith [pow_pos hx0 4]
  have h4 : x ^ 4 * x ^ 2 ≤ x ^ 4 * (x + 1) ^ 4 := by
    have : x ^ 2 ≤ (x + 1) ^ 4 := by nlinarith [sq_nonneg x, pow_pos hx0 3, pow_pos hx0 4]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  calc (2 * x + 1) * (x - 1) * (x + 2) * x ^ 2 ≤ 9 * x ^ 3 * x ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 9 * (x ^ 5) := by ring
    _ ≤ 9 * (x ^ 4 * (x + 1) ^ 4) := by nlinarith [pow_pos hx0 4, pow_pos hx0 5, h4]

lemma a_abs_le {x : ℝ} (hx : 1 ≤ x) : |a x| ≤ 8 / x ^ 2 := by
  unfold a
  have hx0 : 0 < x := by linarith
  rw [abs_div, abs_of_pos (by positivity : 0 < x ^ 3 * (x + 1) ^ 3)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ x - 1 := by linarith
  have h2 : |2 * (x - 1) * (-x ^ 2 + 2 * x + 1)| ≤ 8 * x ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (x - 1))]
    have : |-x ^ 2 + 2 * x + 1| ≤ 4 * x ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith
    nlinarith [abs_nonneg (-x ^ 2 + 2 * x + 1)]
  have h4 : x ^ 3 * x ^ 2 ≤ x ^ 3 * (x + 1) ^ 3 := by
    have : x ^ 2 ≤ (x + 1) ^ 3 := by nlinarith [sq_nonneg x, pow_pos hx0 3]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  calc |2 * (x - 1) * (-x ^ 2 + 2 * x + 1)| * x ^ 2 ≤ 8 * x ^ 3 * x ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 8 * (x ^ 5) := by ring
    _ ≤ 8 * (x ^ 3 * (x + 1) ^ 3) := by nlinarith [pow_pos hx0 3, pow_pos hx0 5, h4]

lemma summable_inv_sq' (c : ℝ) : Summable (fun t : ℕ => c / (((t + 1 : ℕ) : ℝ)) ^ 2) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  have := this.mul_left c
  simpa [div_eq_mul_inv] using this

lemma G_tendsto : Filter.Tendsto (fun m : ℕ => G (m : ℝ)) Filter.atTop (nhds 0) := by
  have h : ∀ m : ℕ, 1 ≤ m → |G (m : ℝ)| ≤ 1 / (m : ℝ) ^ 2 := by
    intro m hm
    have hx : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hx0 : 0 < (m : ℝ) := by linarith
    unfold G
    have h1 : 0 ≤ (m : ℝ) - 1 := by linarith
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 4 := by nlinarith [sq_nonneg (m : ℝ), pow_pos hx0 3, pow_pos hx0 4]
    nlinarith [pow_pos hx0 2, pow_pos hx0 3, mul_nonneg h1 hx0.le]
  have hl : Filter.Tendsto (fun m : ℕ => 1 / (m : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    have := tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop (n := 2) (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [Function.comp_def] using this
  apply squeeze_zero_norm' _ hl
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  exact h m hm

lemma key (H : ∀ n : ℕ, 0 < n → A n = B n) : False := by
  have h := H 1 one_pos
  have hA : A 1 = ∑' t : ℕ, a ((t + 1 : ℕ) : ℝ) := by
    unfold A
    congr 1; funext t
    exact deriv_R1 (by
      have : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 t
      exact this)
  have hB : B 1 = ∑' t : ℕ, b ((t + 1 : ℕ) : ℝ) := by
    unfold B
    congr 1; funext t
    simp [Finset.prod_range_succ, b]
    ring
  have hge : ∀ t : ℕ, (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := fun t => by
    exact_mod_cast Nat.le_add_left 1 t
  have sb : Summable (fun t : ℕ => b ((t + 1 : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le (fun t => b_nonneg (hge t)) (fun t => b_le (hge t))
      (summable_inv_sq' 9)
  have sa : Summable (fun t : ℕ => a ((t + 1 : ℕ) : ℝ)) :=
    Summable.of_norm_bounded (summable_inv_sq' 8) (fun t => a_abs_le (hge t))
  have hsum : (∑' t : ℕ, a ((t + 1 : ℕ) : ℝ)) + (∑' t : ℕ, b ((t + 1 : ℕ) : ℝ)) = 0 := by
    rw [← Summable.tsum_add sa sb]
    have hs := (sa.add sb).hasSum
    have ht := hs.tendsto_sum_nat
    have hpart : ∀ m : ℕ, ∑ i ∈ Finset.range m, (a ((i + 1 : ℕ) : ℝ) + b ((i + 1 : ℕ) : ℝ)) = G (m : ℝ) := by
      intro m
      induction m with
      | zero => simp [G]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, ab_sum (hge k)]
        push_cast
        ring_nf
    simp_rw [hpart] at ht
    exact tendsto_nhds_unique ht G_tendsto
  have hpos : 0 < ∑' t : ℕ, b ((t + 1 : ℕ) : ℝ) := by
    refine sb.tsum_pos (fun t => b_nonneg (hge t)) 1 ?_
    norm_num [b]
  linarith

end OMA.P331466

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331466.main) := fun H => OMA.P331466.key H
