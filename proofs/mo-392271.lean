import OMAStatements.S_mo_392271
import Mathlib

open scoped BigOperators

private def planarVector (d : ℕ) (u v : ℝ) : EuclideanSpace ℝ (Fin (d + 2)) :=
  WithLp.toLp 2 (Fin.cons u (Fin.cons v (fun _ : Fin d => 0)))

/- adapted from `plane_dist_sq` in Erdos89.erdos_89.R1.H1.lean -/
private lemma planarVector_dist_sq (d : ℕ) (u v s t : ℝ) :
    dist (planarVector d u v) (planarVector d s t) ^ 2 = (u - s)^2 + (v - t)^2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [planarVector, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs,
    sq_abs, Fin.cons_zero, Fin.cons_succ]
  rw [Fin.sum_univ_succ]
  simp

private lemma planarVector_norm_sq (d : ℕ) (u v : ℝ) :
    ‖planarVector d u v‖ ^ 2 = u^2 + v^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp only [planarVector, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ]
  rw [Fin.sum_univ_succ]
  simp

/-- Three points on a unit circle give a negative quadratic form at exponent eight. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392271.main) := by
  rintro ⟨D, hD⟩
  let x : Fin 3 → EuclideanSpace ℝ (Fin (D + 2)) :=
    ![planarVector D (4 / 5) (3 / 5), planarVector D 1 0, planarVector D (4 / 5) (-3 / 5)]
  let a : Fin 3 → ℝ := ![1, -1, 1]
  have hx (i : Fin 3) : ‖x i‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    fin_cases i <;> norm_num [x, planarVector_norm_sq]
  have h01 : dist (x 0) (x 1) ^ 2 = 2 / 5 := by
    norm_num [x, planarVector_dist_sq]
  have h12 : dist (x 1) (x 2) ^ 2 = 2 / 5 := by
    norm_num [x, Matrix.cons_val_two, planarVector_dist_sq]
  have h02 : dist (x 0) (x 2) ^ 2 = 36 / 25 := by
    norm_num [x, Matrix.cons_val_two, planarVector_dist_sq]
  have h10 := dist_comm (x 1) (x 0)
  have h21 := dist_comm (x 2) (x 1)
  have h20 := dist_comm (x 2) (x 0)
  have hp (r : ℝ) : r ^ (8 : ℝ) = (r ^ 2) ^ 4 := by
    rw [Real.rpow_ofNat, ← pow_mul]
  have hnear : 7 / 8 < Real.exp (-((2 / 5 : ℝ) ^ 4)) := by
    linarith [Real.add_one_le_exp (-((2 / 5 : ℝ) ^ 4))]
  have hfar : Real.exp (-((36 / 25 : ℝ) ^ 4)) < 1 / 4 := by
    rw [Real.exp_neg]
    apply inv_lt_of_inv_lt₀ (by norm_num : (0 : ℝ) < 1 / 4)
    norm_num
    linarith [Real.add_one_le_exp ((36 / 25 : ℝ) ^ 4)]
  have h := hD (D + 2) (by omega) 8 (by norm_num) 3 x hx a
  simp only [Fin.sum_univ_three, hp, dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_pow (by decide : (4 : ℕ) ≠ 0), neg_zero, Real.exp_zero,
    h10, h20, h21, h01, h02, h12] at h
  simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h
  linarith only [h, hnear, hfar]
