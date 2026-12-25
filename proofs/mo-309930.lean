import OMAStatements.S_mo_309930
import Mathlib

open OMA.S_mo_309930

theorem OMA.solution : type_of% @OMA.S_mo_309930.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Development / anti-development inversion and isometry
    intro n B u v hB
    have hBBt : B * B.transpose = 1 := by
      have hdet : IsUnit B.det := isUnit_iff_exists_inv.mpr ⟨B.transpose.det, by
        have := congr_arg Matrix.det hB
        rw [Matrix.det_mul, Matrix.det_one] at this
        rwa [mul_comm]⟩
      have hinv : B⁻¹ = B.transpose := Matrix.inv_eq_left_inv hB
      rw [← hinv]; exact Matrix.mul_nonsing_inv B hdet
    constructor
    · constructor
      · intro hv; rw [hv, Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
      · intro hu; rw [hu, Matrix.mulVec_mulVec, hBBt, Matrix.one_mulVec]
    · calc dotProduct (B.mulVec u) (B.mulVec u)
          = dotProduct u (B.transpose.mulVec (B.mulVec u)) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        _ = dotProduct u ((B.transpose * B).mulVec u) := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct u u := by rw [hB, Matrix.one_mulVec]
  · -- (2) B^T B' is skew-symmetric and traceless
    intro n B B' t hB hd
    dsimp only
    have hadd : B'.transpose * B t + (B t).transpose * B' = 0 := by
      ext i j
      have hsum : HasDerivAt (fun s : ℝ => ∑ k : Fin n, B s k i * B s k j)
          (∑ k : Fin n, (B' k i * B t k j + B t k i * B' k j)) t :=
        HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hd k i).fun_mul (hd k j)
      have hzero : HasDerivAt (fun s : ℝ => ∑ k : Fin n, B s k i * B s k j) 0 t := by
        have heq : (fun s : ℝ => ∑ k : Fin n, B s k i * B s k j) =
            fun _ : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) i j := funext fun s => by
          simpa [Matrix.mul_apply, Matrix.transpose_apply] using congr_fun (congr_fun (hB s) i) j
        rw [heq]; exact hasDerivAt_const t _
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.zero_apply, ← Finset.sum_add_distrib]
      exact hsum.unique hzero
    have hskew : ((B t).transpose * B').transpose = -((B t).transpose * B') := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      exact eq_neg_of_add_eq_zero_left hadd
    have htr : ((B t).transpose * B').trace = 0 := by
      have h := congr_arg Matrix.trace hskew
      rw [Matrix.trace_transpose, Matrix.trace_neg] at h
      linarith
    exact ⟨hskew, htr⟩
  · -- (3) Right O(n)-equivariance of stochastic development
    intro n B R u hR
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hR, Matrix.mul_one]
  · -- (4) Concrete equatorial geodesic frame on S^2
    intro t
    dsimp only
    have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have horth : (Matrix.of ![![-Real.sin t, 0, Real.cos t], ![Real.cos t, 0, Real.sin t], ![0, 1, 0]]).transpose *
        Matrix.of ![![-Real.sin t, 0, Real.cos t], ![Real.cos t, 0, Real.sin t], ![0, 1, 0]] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;>
        (try ring)
      · linarith [htrig]
      · linarith [htrig]
    have hdet : (Matrix.of ![![-Real.sin t, 0, Real.cos t], ![Real.cos t, 0, Real.sin t], ![0, 1, 0]]).det = 1 := by
      rw [Matrix.det_fin_three]; simp; simp only [← sq]; linarith [htrig]
    have hd0 : deriv (fun s : ℝ => Real.cos s) t = -Real.sin t := (Real.hasDerivAt_cos t).deriv
    have hd1 : deriv (fun s : ℝ => Real.sin s) t = Real.cos t := (Real.hasDerivAt_sin t).deriv
    have hd2 : deriv (fun _ : ℝ => (0 : ℝ)) t = 0 := (hasDerivAt_const t (0 : ℝ)).deriv
    have hd2_fn : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ : ℝ => (0 : ℝ) :=
      funext fun _ => deriv_const _ _
    have hvel : (fun i : Fin 3 => deriv (fun s : ℝ => (![Real.cos s, Real.sin s, (0 : ℝ)] : Fin 3 → ℝ) i) t) =
        (Matrix.of ![![-Real.sin t, 0, Real.cos t], ![Real.cos t, 0, Real.sin t], ![0, 1, 0]]).mulVec ![1, 0, 0] := by
      funext i; fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.of_apply, mul_one, mul_zero, add_zero]; exact hd0
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.of_apply, mul_one, mul_zero, add_zero]; exact hd1
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.of_apply, mul_one, mul_zero, add_zero]; exact hd2
    have hacc : (fun i : Fin 3 => deriv (deriv (fun s : ℝ => (![Real.cos s, Real.sin s, (0 : ℝ)] : Fin 3 → ℝ) i)) t) =
        -(![Real.cos t, Real.sin t, (0 : ℝ)] : Fin 3 → ℝ) := by
      funext i; fin_cases i
      · change deriv (deriv Real.cos) t = -Real.cos t
        rw [show deriv Real.cos = fun s => -Real.sin s from funext fun s => (Real.hasDerivAt_cos s).deriv]
        exact (Real.hasDerivAt_sin t).fun_neg.deriv
      · change deriv (deriv Real.sin) t = -Real.sin t
        rw [show deriv Real.sin = Real.cos from funext fun s => (Real.hasDerivAt_sin s).deriv]
        exact (Real.hasDerivAt_cos t).deriv
      · change deriv (deriv (fun _ : ℝ => (0 : ℝ))) t = -(0 : ℝ)
        rw [hd2_fn, deriv_const, neg_zero]
    have hspd : dotProduct (fun i : Fin 3 => deriv (fun s : ℝ => (![Real.cos s, Real.sin s, (0 : ℝ)] : Fin 3 → ℝ) i) t)
        (fun i : Fin 3 => deriv (fun s : ℝ => (![Real.cos s, Real.sin s, (0 : ℝ)] : Fin 3 → ℝ) i) t) = 1 := by
      rw [hvel]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Matrix.of_apply, mul_one, mul_zero, add_zero]
      nlinarith
    exact ⟨horth, hdet, hvel, hacc, hspd⟩
