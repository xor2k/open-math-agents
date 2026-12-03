import OMAStatements.S_mo_233082

open OMA.S_mo_233082
open Function
open scoped BigOperators

namespace OMA.Mo233082Proof

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

lemma unit_transpose {n : ℕ} {P : Square n} (hP : IsUnit P) :
    IsUnit P.transpose := by
  apply (Matrix.isUnit_iff_isUnit_det P.transpose).2
  rw [Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det P).1 hP

lemma unit_inv_mul {n : ℕ} {P : Square n} (hP : IsUnit P) :
    P⁻¹ * P = 1 :=
  Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).1 hP)

lemma unit_mul_inv {n : ℕ} {P : Square n} (hP : IsUnit P) :
    P * P⁻¹ = 1 :=
  Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).1 hP)

lemma posDef_congruence {n : ℕ} {P S : Square n} (hS : IsUnit S) :
    (S.transpose * P * S).PosDef ↔ P.PosDef := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := P) hS)

lemma orthogonal_diagonalization {n : ℕ} {P : Square n} (hP : P.PosDef) :
    ∃ (Q : Square n) (a : Fin n → ℝ),
      IsUnit Q ∧ Q * Q.transpose = 1 ∧
      Q.transpose * P * Q = Matrix.diagonal a ∧
      P = Q * Matrix.diagonal a * Q.transpose ∧ (∀ i, 0 < a i) := by
  let U := hP.isHermitian.eigenvectorUnitary
  let Q : Square n := U
  refine ⟨Q, hP.isHermitian.eigenvalues, ?_, ?_, ?_, ?_, ?_⟩
  · exact Unitary.isUnit_coe (U := U)
  · simpa only [Q, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self U
  · simpa only [Q, U, Unitary.conjStarAlgAut_star_apply, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, id_comp] using
        hP.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  · simpa only [Q, U, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, id_comp] using hP.isHermitian.spectral_theorem
  · exact hP.eigenvalues_pos

lemma simultaneous_factorization {n : ℕ} {A C : Square n}
    (hA : A.PosDef) (hC : C.PosDef) :
    ∃ (T : Square n) (d : Fin n → ℝ),
      IsUnit T ∧ A = T * T.transpose ∧
      T.transpose * C * T = Matrix.diagonal d ∧ (∀ i, 0 < d i) := by
  obtain ⟨Q, a, hQ, _, _, hQa, ha⟩ := orthogonal_diagonalization hA
  let R : Square n := Matrix.diagonal (fun i => Real.sqrt (a i))
  have hR : R.PosDef := Matrix.PosDef.diagonal (fun i => Real.sqrt_pos.2 (ha i))
  have hRR : R * R = Matrix.diagonal a := by
    simp only [R, Matrix.diagonal_mul_diagonal]
    apply congrArg (fun f : Fin n → ℝ => Matrix.diagonal f)
    funext i
    simpa only [pow_two] using Real.sq_sqrt (ha i).le
  let S : Square n := Q * R
  have hS : IsUnit S := hQ.mul hR.isUnit
  have hAS : A = S * S.transpose := by
    calc
      A = Q * Matrix.diagonal a * Q.transpose := hQa
      _ = Q * (R * R) * Q.transpose := by rw [hRR]
      _ = S * S.transpose := by
        simp only [S, R, Matrix.transpose_mul, Matrix.diagonal_transpose, mul_assoc]
  have hCSC : (S.transpose * C * S).PosDef := (posDef_congruence hS).2 hC
  obtain ⟨V, d, hV, hVV, hVd, _, hd⟩ := orthogonal_diagonalization hCSC
  let T : Square n := S * V
  refine ⟨T, d, hS.mul hV, ?_, ?_, hd⟩
  · calc
      A = S * S.transpose := hAS
      _ = S * ((V * V.transpose) * S.transpose) := by rw [hVV, one_mul]
      _ = T * T.transpose := by simp only [T, Matrix.transpose_mul, mul_assoc]
  · calc
      T.transpose * C * T = V.transpose * (S.transpose * C * S) * V := by
        simp only [T, Matrix.transpose_mul, mul_assoc]
      _ = Matrix.diagonal d := hVd

lemma scalar_best {d : ℝ} (hd : 0 < d) :
    0 < best d ∧ best d + (best d)⁻¹ * d - 1 = max 0 (2 * Real.sqrt d - 1) := by
  let r : ℝ := Real.sqrt d
  have hr : 0 < r := Real.sqrt_pos.2 hd
  have hrr : r ^ 2 = d := Real.sq_sqrt hd.le
  by_cases h : 4 * d ≤ 1
  · rw [best, if_pos h]
    let b : ℝ := (1 + Real.sqrt (1 - 4 * d)) / 2
    change 0 < b ∧ b + b⁻¹ * d - 1 = max 0 (2 * r - 1)
    have hb : 0 < b := by
      dsimp [b]
      linarith only [Real.sqrt_nonneg (1 - 4 * d)]
    have hsmall : 2 * r - 1 ≤ 0 := by
      by_contra! hh
      have hp := mul_pos hh (show 0 < 2 * r + 1 by linarith only [hr])
      nlinarith only [hp, hrr, h]
    have hs := Real.sq_sqrt (show 0 ≤ 1 - 4 * d by linarith only [h])
    have hprod : d = b * (1 - b) := by
      dsimp [b]
      nlinarith only [hs]
    have hinv : b⁻¹ * d = 1 - b := by
      calc
        b⁻¹ * d = b⁻¹ * (b * (1 - b)) := congrArg (fun t : ℝ => b⁻¹ * t) hprod
        _ = 1 - b := by rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
    refine ⟨hb, ?_⟩
    rw [hinv, max_eq_left hsmall]
    ring
  · rw [best, if_neg h]
    change 0 < r ∧ r + r⁻¹ * d - 1 = max 0 (2 * r - 1)
    have hlarge : 0 ≤ 2 * r - 1 := by
      by_contra! hh
      have hp := mul_pos (show 0 < 1 - 2 * r by linarith only [hh])
        (show 0 < 2 * r + 1 by linarith only [hr])
      have ht : 1 < 4 * d := lt_of_not_ge h
      nlinarith only [hp, hrr, ht]
    have hprod : d = r * r := by simpa only [pow_two] using hrr.symm
    have hinv : r⁻¹ * d = r := by
      calc
        r⁻¹ * d = r⁻¹ * (r * r) := congrArg (fun t : ℝ => r⁻¹ * t) hprod
        _ = r := by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    refine ⟨hr, ?_⟩
    rw [hinv, max_eq_right hlarge]
    ring

lemma diagonal_inverse {n : ℕ} {b : Fin n → ℝ} (hb : ∀ i, 0 < b i) :
    (Matrix.diagonal b)⁻¹ = Matrix.diagonal (fun i => (b i)⁻¹) := by
  have hbD : (Matrix.diagonal b).PosDef := Matrix.PosDef.diagonal hb
  have hprod : Matrix.diagonal b * Matrix.diagonal (fun i => (b i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_inv_cancel₀ (hb i).ne']
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  calc
    (Matrix.diagonal b)⁻¹ = (Matrix.diagonal b)⁻¹ * 1 := by rw [mul_one]
    _ = (Matrix.diagonal b)⁻¹ *
        (Matrix.diagonal b * Matrix.diagonal (fun i => (b i)⁻¹)) := by rw [hprod]
    _ = Matrix.diagonal (fun i => (b i)⁻¹) := by
      rw [← mul_assoc, unit_inv_mul hbD.isUnit, one_mul]

lemma residual_change_basis {n : ℕ} {A C T : Square n} {d : Fin n → ℝ}
    (hT : IsUnit T) (hA : A = T * T.transpose)
    (hD : T.transpose * C * T = Matrix.diagonal d) (X : Square n) :
    T⁻¹ * (A * X + X⁻¹ * C - 1) * T =
      T.transpose * X * T + (T.transpose * X * T)⁻¹ * Matrix.diagonal d - 1 := by
  have hfirst : T⁻¹ * (A * X) * T = T.transpose * X * T := by
    rw [hA]
    calc
      _ = (T⁻¹ * T) * (T.transpose * X * T) := by simp only [mul_assoc]
      _ = _ := by rw [unit_inv_mul hT, one_mul]
  have hsecond : T⁻¹ * (X⁻¹ * C) * T =
      (T.transpose * X * T)⁻¹ * (T.transpose * C * T) := by
    simp only [Matrix.mul_inv_rev]
    calc
      _ = T⁻¹ * (X⁻¹ * ((T.transpose)⁻¹ * T.transpose) * (C * T)) := by
        rw [unit_inv_mul (unit_transpose hT), mul_one] <;> simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  simp only [mul_sub, sub_mul, mul_add, add_mul, hfirst, hsecond, hD, mul_one, unit_inv_mul hT]

lemma loss_change_basis {n : ℕ} {A C T : Square n} {d : Fin n → ℝ}
    (hT : IsUnit T) (hA : A = T * T.transpose)
    (hD : T.transpose * C * T = Matrix.diagonal d) (X : Square n) :
    loss A X C T =
      ∑ i, ∑ j,
        ((T.transpose * X * T + (T.transpose * X * T)⁻¹ * Matrix.diagonal d - 1) i j) ^ 2 := by
  unfold loss
  simp only [residual_change_basis hT hA hD X]

lemma diagonal_quadratic_bound {n : ℕ} {Y : Square n}
    (hY : Y.PosDef) (r : ℝ) (i : Fin n) :
    0 ≤ Y i i + (Y⁻¹) i i * (r * r) - 2 * r := by
  let U : Square n := r • Y⁻¹ - 1
  have hInvHerm : (Y⁻¹).conjTranspose = Y⁻¹ := hY.inv.isHermitian.eq
  have hU : U.conjTranspose = U := by
    simp only [U, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_trivial, hInvHerm]
  have hleft : U * Y = r • (1 : Square n) - Y := by
    simp only [U, sub_mul, Matrix.smul_mul, unit_inv_mul hY.isUnit, one_mul]
  have hexpand : U * Y * U =
      r • (r • Y⁻¹) - r • (1 : Square n) - (r • (1 : Square n) - Y) := by
    rw [hleft]
    calc
      _ = (r • (1 : Square n)) * U - Y * U := sub_mul _ _ _
      _ = _ := by
        simp only [U, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          one_mul, mul_one, unit_mul_inv hY.isUnit]
  have hnonneg : 0 ≤ (U.conjTranspose * Y * U) i i :=
    (hY.posSemidef.conjTranspose_mul_mul_same U).diag_nonneg
  rw [hU, hexpand] at hnonneg
  change 0 ≤ r * (r * (Y⁻¹) i i) - r * (1 : Square n) i i -
    (r * (1 : Square n) i i - Y i i) at hnonneg
  simp only [Matrix.one_apply_eq, mul_one] at hnonneg
  nlinarith only [hnonneg]

lemma max_square_le {a b : ℝ} (hab : a ≤ b) :
    (max 0 a) ^ 2 ≤ b ^ 2 := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_right ha]
    have hm := mul_nonneg (sub_nonneg.mpr hab) (add_nonneg (ha.trans hab) ha)
    nlinarith only [hm]
  · rw [max_eq_left (lt_of_not_ge ha).le]
    simpa using sq_nonneg b

lemma residual_lower_bound {n : ℕ} {d : Fin n → ℝ} {Y : Square n}
    (hd : ∀ i, 0 < d i) (hY : Y.PosDef) :
    (∑ i, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2) ≤
      ∑ i, ∑ j, ((Y + Y⁻¹ * Matrix.diagonal d - 1) i j) ^ 2 := by
  let E : Square n := Y + Y⁻¹ * Matrix.diagonal d - 1
  change (∑ i, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2) ≤ ∑ i, ∑ j, (E i j) ^ 2
  apply Finset.sum_le_sum
  intro i _
  have he : E i i = Y i i + (Y⁻¹) i i * d i - 1 := by
    change Y i i + (Y⁻¹ * Matrix.diagonal d) i i - (1 : Square n) i i = _
    rw [Matrix.mul_diagonal, Matrix.one_apply_eq]
  have hs : Real.sqrt (d i) * Real.sqrt (d i) = d i := by
    simpa only [pow_two] using Real.sq_sqrt (hd i).le
  have hbound : 2 * Real.sqrt (d i) - 1 ≤ E i i := by
    have h := diagonal_quadratic_bound hY (Real.sqrt (d i)) i
    rw [hs] at h
    rw [he]
    linarith only [h]
  calc
    _ ≤ (E i i) ^ 2 := max_square_le hbound
    _ ≤ _ := Finset.single_le_sum (fun j _ => sq_nonneg (E i j)) (Finset.mem_univ i)

lemma diagonal_residual_loss {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (∑ i, ∑ j,
      ((Matrix.diagonal (best ∘ d) +
        (Matrix.diagonal (best ∘ d))⁻¹ * Matrix.diagonal d - 1) i j) ^ 2) =
      ∑ i, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2 := by
  have hb : ∀ i, 0 < (best ∘ d) i := fun i => (scalar_best (hd i)).1
  rw [diagonal_inverse hb, Matrix.diagonal_mul_diagonal]
  let e : Fin n → ℝ := fun i => max 0 (2 * Real.sqrt (d i) - 1)
  have he : Matrix.diagonal (best ∘ d) +
      Matrix.diagonal (fun i => ((best ∘ d) i)⁻¹ * d i) - 1 =
      Matrix.diagonal e := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simpa only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, Function.comp_apply, e] using (scalar_best (hd i)).2
    · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.one_apply_ne hij, add_zero, sub_zero]
  rw [he]
  change (∑ i, ∑ j, (Matrix.diagonal e i j) ^ 2) = ∑ i, (e i) ^ 2
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
  · intro j _ hj
    simp only [Matrix.diagonal_apply_ne _ (Ne.symm hj)]
    norm_num
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

end OMA.Mo233082Proof

open OMA.Mo233082Proof

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_233082.main := by
  intro n A C hA hC
  obtain ⟨T, d, hT, hAT, hD, hd⟩ := simultaneous_factorization hA hC
  let D : Square n := Matrix.diagonal (best ∘ d)
  let B : Square n := (T.transpose)⁻¹ * D * T⁻¹
  have hDpos : D.PosDef := Matrix.PosDef.diagonal (fun i => (scalar_best (hd i)).1)
  have hBD : T.transpose * B * T = D := by
    calc
      _ = (T.transpose * (T.transpose)⁻¹) * D * (T⁻¹ * T) := by
        simp only [B, mul_assoc]
      _ = D := by rw [unit_mul_inv (unit_transpose hT), unit_inv_mul hT, one_mul, mul_one]
  have hB : B.PosDef := (posDef_congruence hT).1 (by rw [hBD]; exact hDpos)
  have hLoss : loss A B C T = ∑ i, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2 := by
    rw [loss_change_basis hT hAT hD B, hBD]
    exact diagonal_residual_loss hd
  refine ⟨T, d, hT, hAT, hD, hd, hB, hLoss, ?_⟩
  intro X hX
  change loss A B C T ≤ loss A X C T
  rw [hLoss, loss_change_basis hT hAT hD X]
  exact residual_lower_bound hd ((posDef_congruence hT).2 hX)
