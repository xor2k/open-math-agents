import OMAStatements.S_mo_284976
import Mathlib

namespace H284976
open Filter Topology Real

lemma prod_eq (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    ∏ k ∈ Finset.range n, (Real.sqrt (1 + s ^ (2 ^ k : ℕ)))⁻¹ =
      (Real.sqrt (∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k : ℕ))))⁻¹ := by
  rw [Real.sqrt_prod _ (fun i _ => by positivity), Finset.prod_inv_distrib]

lemma geom (s : ℝ) (n : ℕ) :
    (∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k : ℕ))) * (1 - s) = 1 - s ^ (2 ^ n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_assoc, mul_comm (1 + _), ← mul_assoc, ih, pow_succ, pow_mul]
    ring

lemma sign_abs (x : ℝ) :
    (-1 : ℝ) ^ ⌊(x + Real.pi / 2) / Real.pi⌋ * |Real.cos x| = Real.cos x := by
  set m := ⌊(x + Real.pi / 2) / Real.pi⌋
  have h1 := Int.floor_le ((x + Real.pi / 2) / Real.pi)
  have h2 := Int.lt_floor_add_one ((x + Real.pi / 2) / Real.pi)
  have hpi := Real.pi_pos
  rw [le_div_iff₀ hpi] at h1
  rw [div_lt_iff₀ hpi] at h2
  set y := x - m * Real.pi
  have hx : x = y + m * Real.pi := by simp [y]
  have hy : 0 ≤ Real.cos y := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by
    simp only [y]; linarith) (by simp only [y]; nlinarith)
  rw [hx, Real.cos_add_int_mul_pi, abs_mul, abs_of_nonneg hy, ← mul_assoc]
  congr 1
  rw [abs_zpow, abs_neg, abs_one, one_zpow, mul_one]

end H284976

open Filter Topology Real H284976 in
theorem OMA.solution : type_of% @OMA.S_mo_284976.main := by
  intro x
  rw [← sign_abs x]
  apply Tendsto.const_mul
  set s := Real.sin x ^ 2 with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by rw [hsdef]; nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]
  have hc : |Real.cos x| = Real.sqrt (1 - s) := by
    rw [← Real.sqrt_sq_eq_abs]; congr 1; rw [hsdef]; linarith [Real.sin_sq_add_cos_sq x]
  simp only [prod_eq s hs0]
  rcases hs1.lt_or_eq with hlt | heq
  · have hQ : ∀ n : ℕ, ∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k : ℕ)) =
        (1 - s ^ (2 ^ n : ℕ)) / (1 - s) := by
      intro n; rw [← geom s n]; field_simp [show (1 - s) ≠ 0 by linarith]
    simp only [hQ]
    have hp : Tendsto (fun n : ℕ => s ^ (2 ^ n : ℕ)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hlt) (fun n => by positivity) (fun n => ?_)
      exact pow_le_pow_of_le_one hs0 hs1 (Nat.lt_two_pow_self).le
    have h2 : Tendsto (fun n : ℕ => (1 - s ^ (2 ^ n : ℕ)) / (1 - s)) atTop (𝓝 ((1 - 0) / (1 - s))) :=
      (tendsto_const_nhds.sub hp).div_const _
    have h3 := ((Real.continuous_sqrt.tendsto _).comp h2).inv₀
      (by rw [sub_zero]; exact (Real.sqrt_pos.mpr (by apply div_pos one_pos; linarith)).ne')
    have e : (Real.sqrt ((1 - 0) / (1 - s)))⁻¹ = |Real.cos x| := by
      rw [hc, sub_zero, Real.sqrt_div' _ (by linarith : (0:ℝ) ≤ 1 - s), Real.sqrt_one, one_div, inv_inv]
    rw [← e]
    exact h3
  · have hc0 : |Real.cos x| = 0 := by rw [hc, heq, sub_self, Real.sqrt_zero]
    rw [hc0]
    simp only [heq, one_pow]
    have : ∀ n : ℕ, ∏ k ∈ Finset.range n, (1 + (1:ℝ)) = 2 ^ n := by
      intro n; rw [Finset.prod_const, Finset.card_range]; norm_num
    simp only [this]
    have h2 : Tendsto (fun n : ℕ => ((2:ℝ) ^ n)) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h2)
