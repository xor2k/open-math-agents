import OMAStatements.S_mo_66796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_66796.main := by
  intro α β γ θ₁ θ₂ A Q u v p q hα hβ hγ hu hQ h1 h2 hq1 hqQ h3 h4
  by_contra hcon
  push_neg at hcon
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq1
  have hbpos : 0 < |β| := abs_pos.mpr hβ
  have hA : 0 ≤ A := le_trans (abs_nonneg _) hu
  set a := α / β with ha
  set c := γ / β with hc
  set B := ((u:ℝ) * α + v * β + γ) / β with hB
  have hcB : c = B - u * a - v := by
    simp only [ha, hc, hB]; field_simp; ring
  have hBabs : |B| < 1 / Q ^ 2 := by
    rw [hB, abs_div, div_lt_iff₀ hbpos]; calc _ < |β| / Q^2 := hcon
      _ = _ := by ring
  set n : ℤ := -(u * p + q * v)
  have hround := round_le ((q:ℝ) * θ₂) n
  have hexp : (q:ℝ) * θ₂ - (n:ℝ) = q * (θ₂ - c) + q * B - u * (q * (a - θ₁) + q * (θ₁ - p / q)) := by
    simp only [n, hcB]; push_cast; field_simp; ring
  have e1 : |(q:ℝ) * (θ₂ - c)| ≤ q * (1 / Q^2) := by
    rw [abs_mul, abs_of_pos hq0]; exact mul_le_mul_of_nonneg_left h2.le hq0.le
  have e2 : |(q:ℝ) * B| ≤ q * (1/Q^2) := by
    rw [abs_mul, abs_of_pos hq0]; exact mul_le_mul_of_nonneg_left hBabs.le hq0.le
  have e3 : |(q:ℝ) * (a - θ₁) + q * (θ₁ - p / q)| ≤ q * (1 / (100 * Q^2)) + q * (1 / q^2) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hq0, abs_sub_comm]; exact mul_le_mul_of_nonneg_left h1.le hq0.le
    · rw [abs_mul, abs_of_pos hq0]; exact mul_le_mul_of_nonneg_left h3.le hq0.le
  have e4 : |(u:ℝ) * (q * (a - θ₁) + q * (θ₁ - p / q))| ≤ A * (q * (1 / (100 * Q^2)) + q * (1 / q^2)) := by
    rw [abs_mul]; exact mul_le_mul hu e3 (abs_nonneg _) hA
  have tot : |(q:ℝ) * θ₂ - (n:ℝ)| ≤ q * (1 / Q^2) + q * (1/Q^2) + A * (q * (1 / (100 * Q^2)) + q * (1 / q^2)) := by
    rw [hexp]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e4)
  have hqq : (q:ℝ)^2 ≤ Q^2 := by nlinarith
  have hQ2 : 0 < Q^2 := by positivity
  have k1 : (q:ℝ) * (q * (1/Q^2)) ≤ 1 := by
    rw [← mul_assoc, ← pow_two, mul_one_div, div_le_one hQ2]; exact hqq
  have k2 : (q:ℝ) * (A * (q * (1 / (100 * Q^2)) + q * (1 / q^2))) ≤ 1.01 * A := by
    have : (q:ℝ) * (A * (q * (1 / (100 * Q^2)) + q * (1 / q^2))) = A * (q^2 / Q^2 / 100) + A := by
      field_simp
    rw [this]
    have : (q:ℝ)^2 / Q^2 ≤ 1 := (div_le_one hQ2).mpr hqq
    nlinarith
  have k3 : (q:ℝ) * (q * (1/Q^2)) = q^2 / Q^2 := by ring
  have k4 : (q:ℝ) * |(q:ℝ) * B| < 1 := by
    rw [abs_mul, abs_of_pos hq0, ← mul_assoc, ← pow_two]
    calc (q:ℝ)^2 * |B| ≤ Q^2 * |B| := mul_le_mul_of_nonneg_right hqq (abs_nonneg _)
      _ < Q^2 * (1/Q^2) := mul_lt_mul_of_pos_left hBabs hQ2
      _ = 1 := by field_simp
  have tot2 : |(q:ℝ) * θ₂ - (n:ℝ)| ≤ q * (1 / Q^2) + |(q:ℝ) * B| + A * (q * (1 / (100 * Q^2)) + q * (1 / q^2)) := by
    rw [hexp]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 le_rfl)) e4)
  have := mul_le_mul_of_nonneg_left (hround.trans tot2) hq0.le
  nlinarith
