import OMAStatements.S_mo_446778
import Mathlib

open Filter Topology

namespace OMA

private noncomputable def gammaRatio (x : ℝ) : ℝ :=
  Real.Gamma (x + 1 / 2) ^ 2 / (Real.Gamma x * Real.Gamma (x + 1))

private theorem gammaMidpoint (x : ℝ) (hx : 0 < x) :
    Real.Gamma (x + 1 / 2) ^ 2 ≤ Real.Gamma x * Real.Gamma (x + 1) := by
  have hx1 : 0 < x + 1 := by positivity
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (a := 1 / 2) (b := 1 / 2) hx hx1 (by norm_num) (by norm_num) (by norm_num)
  have hΓ := (Real.Gamma_pos_of_pos hx).le
  rw [show (1 / 2 : ℝ) * x + 1 / 2 * (x + 1) = x + 1 / 2 by ring,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hΓ] at h
  have hm := (Real.Gamma_pos_of_pos (s := x + 1 / 2) (by positivity)).le
  calc
    _ ≤ (Real.sqrt (Real.Gamma x * Real.Gamma (x + 1))) ^ 2 :=
      (sq_le_sq₀ hm (Real.sqrt_nonneg _)).2 h
    _ = _ := Real.sq_sqrt (mul_nonneg hΓ (Real.Gamma_pos_of_pos hx1).le)

private theorem gammaRatio_add_one {x : ℝ} (hx : 0 < x) :
    gammaRatio (x + 1) = gammaRatio x * ((x + 1 / 2) ^ 2 / (x * (x + 1))) := by
  have hx1 : 0 < x + 1 := by positivity
  have hΓ := (Real.Gamma_pos_of_pos hx).ne'
  unfold gammaRatio
  rw [show x + 1 + 1 / 2 = x + 1 / 2 + 1 by ring,
    Real.Gamma_add_one (s := x + 1 / 2) (by positivity),
    Real.Gamma_add_one hx1.ne', Real.Gamma_add_one hx.ne']
  field_simp

private theorem wallisProduct_eq (n : ℕ) :
    (∏ i ∈ Finset.range n, ((2 : ℝ) * i + 2) / (2 * i + 1) * ((2 * i + 2) / (2 * i + 3))) =
      Real.pi / 2 * gammaRatio ((n : ℝ) + 1 / 2) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, zero_add]
    unfold gammaRatio
    rw [add_halves, Real.Gamma_one, Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num),
      Real.Gamma_one_half_eq, mul_left_comm, ← sq, Real.sq_sqrt Real.pi_pos.le]
    field_simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.cast_succ,
      show (n : ℝ) + 1 + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring,
      gammaRatio_add_one (by positivity)]
    field_simp
    ring

private theorem gammaRatio_bounds {x : ℝ} (hx : 0 < x) :
    x / (x + 1 / 2) ≤ gammaRatio x ∧ gammaRatio x ≤ 1 := by
  have hΓ := Real.Gamma_pos_of_pos hx
  have hΓ1 := Real.Gamma_pos_of_pos (s := x + 1) (by positivity)
  unfold gammaRatio
  refine ⟨?_, (div_le_one (mul_pos hΓ hΓ1)).2 (gammaMidpoint x hx)⟩
  apply (le_div_iff₀ (mul_pos hΓ hΓ1)).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).2
  have h := gammaMidpoint (x + 1 / 2) (by positivity)
  rw [add_assoc, add_halves] at h
  calc
    x * (Real.Gamma x * Real.Gamma (x + 1)) = Real.Gamma (x + 1) ^ 2 := by
      rw [Real.Gamma_add_one hx.ne']
      ring
    _ ≤ Real.Gamma (x + 1 / 2) * Real.Gamma (x + 1 / 2 + 1) := h
    _ = _ := by
      rw [Real.Gamma_add_one (s := x + 1 / 2) (by positivity)]
      ring

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_446778.main := by
  simp_rw [OMA.wallisProduct_eq]
  have hInv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <|
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hLower : Tendsto (fun n : ℕ => ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    convert (hInv.const_mul (1 / 2 : ℝ)).const_sub 1 using 1
    · ext n
      rw [← div_eq_mul_inv, one_sub_div (by positivity)]
      congr 1
      ring
    · norm_num
  have hRatio : Tendsto (fun n : ℕ => OMA.gammaRatio ((n : ℝ) + 1 / 2)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLower tendsto_const_nhds ?_ ?_
    · intro n
      simpa only [add_assoc, add_halves] using (OMA.gammaRatio_bounds (x := (n : ℝ) + 1 / 2)
        (by positivity)).1
    · intro n
      exact (OMA.gammaRatio_bounds (x := (n : ℝ) + 1 / 2) (by positivity)).2
  simpa only [mul_one] using hRatio.const_mul (Real.pi / 2)
