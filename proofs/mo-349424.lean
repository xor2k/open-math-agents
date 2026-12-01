import OMAStatements.S_mo_349424

/-!
The coefficients `1, -1` give two unit intervals on which the short sum
has magnitude one. Their exponential sum has a zero at the center of the arc.
-/

open MeasureTheory Set
open scoped BigOperators

namespace OMA.P_mo_349424

open OMA.S_mo_349424

private def coeff : Fin 2 → ℂ := ![1, -1]

private theorem shortMean_eq {δ : ℝ} (hδ : 0 < δ) (hlen : 1 ≤ (2 * δ)⁻¹) :
    shortMean 2 coeff δ = 2 * δ ^ 2 := by
  let L : ℝ := (2 * δ)⁻¹
  have hsplit : (fun x : ℝ =>
      ‖(δ : ℂ) * ∑ n : Fin 2,
        if x ≤ (n.val : ℝ) ∧ (n.val : ℝ) ≤ x + (2 * δ)⁻¹ then coeff n else 0‖ ^ 2) =
      fun x => (Ico (-L) (1 - L)).indicator (fun _ => δ ^ 2) x +
        (Ioc (0 : ℝ) 1).indicator (fun _ => δ ^ 2) x := by
    funext x
    simp only [Fin.sum_univ_two, coeff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    change ‖(δ : ℂ) * ((if x ≤ 0 ∧ 0 ≤ x + L then 1 else 0) +
      (if x ≤ 1 ∧ 1 ≤ x + L then -1 else 0))‖ ^ 2 = _
    have hL : 1 ≤ L := hlen
    have hleft : x ∈ Ico (-L) (1 - L) ↔
        (x ≤ 0 ∧ 0 ≤ x + L) ∧ ¬ (x ≤ 1 ∧ 1 ≤ x + L) := by
      simp only [mem_Ico]
      grind
    have hright : x ∈ Ioc (0 : ℝ) 1 ↔
        (x ≤ 1 ∧ 1 ≤ x + L) ∧ ¬ (x ≤ 0 ∧ 0 ≤ x + L) := by
      simp only [mem_Ioc]
      grind
    by_cases h0 : x ≤ 0 ∧ 0 ≤ x + L <;> by_cases h1 : x ≤ 1 ∧ 1 ≤ x + L <;>
      simp [hleft, hright, h0, h1, Complex.norm_real,
        Real.norm_of_nonneg hδ.le]
  rw [shortMean, hsplit, integral_add]
  · rw [integral_indicator_const _ measurableSet_Ico,
      integral_indicator_const _ measurableSet_Ioc,
      Real.volume_real_Ico_of_le (by linarith : -L ≤ 1 - L),
      Real.volume_real_Ioc_of_le zero_le_one]
    simp only [smul_eq_mul]
    ring
  · exact (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator measurableSet_Ico
  · exact (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc

private theorem arcMean_le {δ : ℝ} (hδ : 0 < δ) :
    arcMean 2 coeff δ ≤ 8 * Real.pi ^ 2 * δ ^ 3 := by
  let f : ℝ → ℝ := fun θ => ‖Complex.exp (Complex.I * ↑(2 * Real.pi * θ)) - 1‖ ^ 2
  have hArc : arcMean 2 coeff δ = ∫ θ in -δ..δ, f θ := by
    unfold arcMean
    congr 1
    funext θ
    simp only [f, Fin.sum_univ_two, coeff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul,
      Complex.ofReal_zero, Complex.exp_zero, one_mul, mul_one, neg_mul, ← sub_eq_add_neg]
    rw [norm_sub_rev]
  have hf : Continuous f := by dsimp [f]; fun_prop
  rw [hArc]
  calc
    (∫ θ in -δ..δ, f θ) ≤ ∫ _ in -δ..δ, (2 * Real.pi * δ) ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hf.intervalIntegrable _ _) intervalIntegrable_const ?_
      intro θ hθ
      have hnorm : ‖Complex.exp (Complex.I * ↑(2 * Real.pi * θ)) - 1‖ ≤
          2 * Real.pi * δ := by
        calc
          _ ≤ ‖2 * Real.pi * θ‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
          _ = (2 * Real.pi) * |θ| := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
          _ ≤ _ := mul_le_mul_of_nonneg_left (abs_le.mpr hθ) (by positivity)
      dsimp [f]
      gcongr
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

end OMA.P_mo_349424

open OMA.P_mo_349424

theorem OMA.solution : type_of% @OMA.S_mo_349424.main := by
  rintro ⟨C, hC, hbound⟩
  let K : ℝ := 8 * Real.pi ^ 2
  let δ : ℝ := (K * C + 2)⁻¹
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hden : 0 < K * C + 2 := by positivity
  have hδ : 0 < δ := inv_pos.mpr hden
  have hprod : (K * C + 2) * δ = 1 := mul_inv_cancel₀ hden.ne'
  have hlen : 1 ≤ (2 * δ)⁻¹ := by
    apply (one_le_inv₀ (by positivity)).2
    calc
      2 * δ ≤ (K * C + 2) * δ :=
        mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hK hC]) hδ.le
      _ = 1 := hprod
  have hscaled : K * C * δ < 1 := by
    calc
      K * C * δ < (K * C + 2) * δ :=
        mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (by norm_num)) hδ
      _ = 1 := hprod
  have hbound' := hbound 2 coeff δ hδ
  rw [shortMean_eq hδ hlen] at hbound'
  have hle : C * (OMA.S_mo_349424.arcMean 2 coeff δ) ≤ C * (K * δ ^ 3) :=
    mul_le_mul_of_nonneg_left (arcMean_le hδ) hC
  have hlt : C * (K * δ ^ 3) < δ ^ 2 := by
    calc
      C * (K * δ ^ 3) = (K * C * δ) * δ ^ 2 := by ring
      _ < 1 * δ ^ 2 := mul_lt_mul_of_pos_right hscaled (by positivity)
      _ = _ := one_mul _
  linarith only [hbound', hle, hlt, sq_nonneg δ]
