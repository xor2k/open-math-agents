import OMAStatements.S_mo_361276
import Mathlib

namespace H361276
noncomputable def s (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => c * (1 + s c k)

lemma s_nonneg (c : ℝ) (hc : 0 ≤ c) : ∀ k, 0 ≤ s c k
  | 0 => le_refl _
  | k + 1 => by
    simp only [s]
    have := s_nonneg c hc k
    positivity

lemma iter (a c : ℝ) (ha : 0 < a) : ∀ k : ℕ, ∀ x : ℝ, 0 < x →
    (fun y : ℝ => (y / a) ^ c)^[k] x = a ^ (-s c k) * x ^ (c ^ k)
  | 0, x, _ => by simp [s]
  | k + 1, x, hx => by
    rw [Function.iterate_succ_apply', iter a c ha k x hx]
    have h1 : a ^ (-s c k) * x ^ (c ^ k) / a = a ^ (-s c k - 1) * x ^ (c ^ k) := by
      rw [Real.rpow_sub_one ha.ne']; ring
    rw [h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha.le,
      ← Real.rpow_mul hx.le]
    simp only [s, pow_succ]
    congr 2
    ring
end H361276

open H361276 in
theorem OMA.solution : type_of% @OMA.S_mo_361276.main := by
  intro n hn
  obtain ⟨b, hb, hbeq⟩ : ∃ b ∈ Set.Icc (1 : ℝ) 2, b ^ (n + 1) - b ^ n - 1 = 0 := by
    have hc : ContinuousOn (fun b : ℝ => b ^ (n + 1) - b ^ n - 1) (Set.Icc 1 2) := by fun_prop
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc
    exact this ⟨by simp, by rw [pow_succ]; linarith⟩
  have hb0 : 0 < b := by linarith [hb.1]
  set c : ℝ := 1 / b with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hS := s_nonneg c hc0 n
  set a : ℝ := b ^ (-1 / (1 + s c n)) with hadef
  have ha : 0 < a := Real.rpow_pos_of_pos hb0 _
  refine ⟨a, b, ha, hb0, hbeq, ?_, ?_, ?_⟩
  · intro x hx
    rw [mul_div_cancel_left₀ _ ha.ne', one_div, Real.rpow_rpow_inv hx.le hb0.ne']
  · intro y hy
    rw [one_div, Real.rpow_inv_rpow (by positivity) hb0.ne']
    field_simp
  · intro x hx
    rw [iter a c ha n x hx]
    have hd := (Real.hasDerivAt_rpow_const (p := b) (Or.inl hx.ne')).const_mul a
    suffices hh : a ^ (-s c n) * x ^ (c ^ n) = a * (b * x ^ (b - 1)) by rw [hh]; exact hd
    have hbm : b - 1 = c ^ n := by
      have hbn : 0 < b ^ n := by positivity
      rw [hcdef, div_pow, one_pow]
      field_simp
      rw [pow_succ] at hbeq
      linarith
    rw [hbm]
    have : a ^ (-s c n) = a * b := by
      have e : a ^ (-s c n) = a * a ^ (-s c n - 1) := by
        rw [Real.rpow_sub_one ha.ne']; field_simp
      rw [e, hadef, ← Real.rpow_mul hb0.le]
      congr 1
      have : -1 / (1 + s c n) * (-s c n - 1) = 1 := by
        field_simp; ring
      rw [this, Real.rpow_one]
    rw [this]; ring
