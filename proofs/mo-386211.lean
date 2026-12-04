import OMAStatements.S_mo_386211
open OMA.S_mo_386211
open scoped MatrixGroups Real
open UpperHalfPlane EisensteinSeries

lemma mo386211_g2 (γ : SL(2, ℤ)) (τ : ℍ) :
    G2 (γ • τ) = denom γ τ ^ 2 * G2 τ -
      2 * π * Complex.I * γ 1 0 * denom γ τ := by
  have hd : denom γ τ ≠ 0 := denom_ne_zero _ _
  have h := congrFun (G2_slash_action γ) τ
  rw [ModularForm.SL_slash_apply] at h
  change G2 (γ • τ) * denom γ τ ^ (-(2 : ℤ)) =
    G2 τ - 2 * π * Complex.I * γ 1 0 / denom γ τ at h
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv] at h
  rw [(div_eq_iff (pow_ne_zero 2 hd)).mp h]
  field_simp [hd]

def mo386211_vecEquiv (γ : SL(2, ℤ)) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun v := Matrix.vecMul v ↑γ
  invFun v := Matrix.vecMul v ↑(γ⁻¹)
  left_inv v := by
    change Matrix.vecMul (Matrix.vecMul v ↑γ) (↑(γ⁻¹) : Matrix (Fin 2) (Fin 2) ℤ) = v
    rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]
  right_inv v := by
    change Matrix.vecMul (Matrix.vecMul v ↑(γ⁻¹)) (↑γ : Matrix (Fin 2) (Fin 2) ℤ) = v
    rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]

lemma mo386211_series (γ : SL(2, ℤ)) (τ : ℍ) (k : ℕ) :
    (∑' v : Fin 2 → ℤ, eisSummand (k : ℤ) v (γ • τ)) =
      denom γ τ ^ k * ∑' v : Fin 2 → ℤ, eisSummand (k : ℤ) v τ := by
  simp_rw [eisSummand_SL2_apply, zpow_natCast]
  rw [tsum_mul_left]
  congr 1
  exact (mo386211_vecEquiv γ).tsum_eq (fun v => eisSummand (k : ℤ) v τ)

lemma mo386211_higher (γ : SL(2, ℤ)) (τ : ℍ) (z : ℂ) (n : ℕ) :
    higherTerm (γ • τ) (z / denom γ τ) n = higherTerm τ z n := by
  unfold higherTerm
  split_ifs
  · have hd : denom γ τ ≠ 0 := denom_ne_zero _ _
    rw [mo386211_series γ τ (n + 4), div_pow]
    field_simp [hd]
  · rfl

theorem OMA.solution : type_of% @OMA.S_mo_386211.main := by
  intro γ τ z
  have hd : denom γ τ ≠ 0 := denom_ne_zero _ _
  have hh : (∑' n : ℕ, higherTerm (γ • τ) (z / denom γ τ) n) =
      ∑' n : ℕ, higherTerm τ z n := by
    apply tsum_congr
    exact mo386211_higher γ τ z
  have hq : G2 (γ • τ) * (z / denom γ τ) ^ 2 / 2 =
      G2 τ * z ^ 2 / 2 - π * Complex.I * γ 1 0 * z ^ 2 / denom γ τ := by
    rw [mo386211_g2]
    field_simp [hd]
  unfold sigmaL
  rw [hh, hq, sub_add_eq_add_sub, Complex.exp_sub]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring
