import OMAStatements.S_mo_457170

open OMA.S_mo_457170
open Polynomial

lemma padic_square_norm_ne_prime_inv (p : ℕ) [Fact p.Prime] (z : ℚ_[p]) :
    ‖z‖ ^ 2 ≠ (p : ℝ)⁻¹ := by
  have hp : (1 : ℝ) < p := by
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  intro h
  by_cases hz : z = 0
  · rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact (ne_of_gt (inv_pos.mpr hp0)) h.symm
  · have he : (p : ℝ) ^ (-z.valuation * 2 : ℤ) = (p : ℝ) ^ (-1 : ℤ) := by
      rw [zpow_mul, zpow_neg_one]
      simpa only [zpow_ofNat, Padic.norm_eq_zpow_neg_valuation hz] using h
    have hn : (-z.valuation * 2 : ℤ) = -1 :=
      (zpow_right_strictMono₀ hp).injective he
    omega

theorem OMA.solution : type_of% @OMA.S_mo_457170.main := by
  intro p _
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro x y hxy
  let f : Polynomial ℚ_[p] := (C (y - x)⁻¹ * (X - C x)) ^ 2
  let g : Polynomial ℚ_[p] := C (p : ℚ_[p])
  have hp : (1 : ℝ) < p := by
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpQ : (p : ℚ_[p]) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have heval (z : ℚ_[p]) : g.eval z = (p : ℚ_[p]) := by
    simp [g]
  have hneq (z : ℚ_[p]) : ‖f.eval z‖ ≠ ‖g.eval z‖ := by
    rw [heval, Padic.norm_p]
    simpa only [f, eval_pow, norm_pow] using
      padic_square_norm_ne_prime_inv p ((C (y - x)⁻¹ * (X - C x)).eval z)
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, C ((p : ℚ_[p])⁻¹), ?_⟩
    change 0 * f + C ((p : ℚ_[p])⁻¹) * C (p : ℚ_[p]) = 1
    rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hpQ, C_1]
  · apply Set.eq_univ_of_forall
    intro z
    exact le_total ‖f.eval z‖ ‖g.eval z‖
  · refine Set.disjoint_left.2 ?_
    intro z h₁ h₂
    exact hneq z (le_antisymm h₁ h₂)
  · change ‖f.eval x‖ ≤ ‖g.eval x‖
    simp [f]
  · change ‖g.eval y‖ ≤ ‖f.eval y‖
    have hsub : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    have hfy : f.eval y = 1 := by simp [f, hsub]
    rw [heval, hfy, norm_one, Padic.norm_p]
    have hinv := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hp
    simpa only [one_div, inv_one] using hinv.le
