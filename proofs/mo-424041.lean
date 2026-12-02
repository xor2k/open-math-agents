import OMAStatements.S_mo_424041

/-!
The selected rows of the Gram matrix factor as `A * Vᵀ`, where `A` consists
of the corresponding rows of `V`. Invertibility of `R * Rᵀ` forces `A` to be
invertible, so the projected weights in the kernel of `R` also lie in the
kernel of `Vᵀ`.
The weighted-sum argument is due to Iosif Pinelis (https://mathoverflow.net/a/424098).
-/

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_424041.main := by
  intro n k V b R hdet hpos x hx
  let A : Matrix (Fin k) (Fin k) ℝ := V.submatrix b id
  have hR : R = A * Vᵀ := rfl
  have hA : A.det ≠ 0 := by
    intro h
    apply hdet
    rw [hR, Matrix.mul_assoc, Matrix.det_mul, h, zero_mul]
  have hAinj : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).2
      (isUnit_iff_ne_zero.mpr hA))
  let c := OMA.S_mo_424041.weights R
  have hRc : R *ᵥ c = 0 := by
    dsimp only [c, OMA.S_mo_424041.weights]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec, sub_self]
  have hVc : Vᵀ *ᵥ c = 0 := by
    apply hAinj
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← hR, hRc]
  have hsum : c ⬝ᵥ (V *ᵥ x) = 0 := by
    rw [← Matrix.dotProduct_transpose_mulVec, hVc, dotProduct_zero]
  have hVx : V *ᵥ x = 0 := by
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hpos j).le (hx j))).mp hsum i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hi).resolve_left (ne_of_gt (hpos i))
  apply hAinj
  rw [Matrix.mulVec_zero]
  exact funext fun i => congrFun hVx (b i)
