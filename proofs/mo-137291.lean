import OMAStatements.S_mo_137291

open OMA.S_mo_137291
open scoped Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_137291.main := by
  intro R _ m k
  have unitProd (P : Matrix (Fin m) (Fin m) R) :
      kTheoryProd P (1 : Matrix (Fin k) (Fin k) R) = 1 := by
    unfold kTheoryProd
    rw [← Matrix.add_kronecker, add_sub_cancel, Matrix.one_kronecker_one]
  have prodMul (P : Matrix (Fin m) (Fin m) R) (A B : Matrix (Fin k) (Fin k) R)
      (h : P * P = P) :
      kTheoryProd P A * kTheoryProd P B = kTheoryProd P (A * B) := by
    have hp : P * (1 - P) = 0 := by rw [mul_sub, mul_one, h, sub_self]
    have hq : (1 - P) * P = 0 := by rw [sub_mul, one_mul, h, sub_self]
    have hc : (1 - P) * (1 - P) = 1 - P := by
      rw [mul_sub, mul_one, hq, sub_zero]
    simp only [kTheoryProd, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
      h, hp, hq, hc, Matrix.zero_kronecker, add_zero, zero_add, one_mul]
  refine ⟨fun P A B h => ⟨unitProd P, prodMul P A B h⟩, ?_, ?_, ?_⟩
  · intro P A B h hab hba
    rw [prodMul P A B h, prodMul P B A h, hab, hba]
    exact ⟨unitProd P, unitProd P⟩
  · intro P Q L _ _ hpq _
    constructor
    · simp only [kTheoryProd, Matrix.zero_kronecker, sub_zero,
        Matrix.one_kronecker_one, zero_add]
    · have hp : P * (1 - Q) = P := by rw [mul_sub, mul_one, hpq, sub_zero]
      have hq : (1 - P) * Q = Q := by rw [sub_mul, one_mul, hpq, sub_zero]
      have hc : (1 - P) * (1 - Q) = 1 - (P + Q) := by
        rw [mul_sub, mul_one, hq, sub_add_eq_sub_sub]
      simp only [kTheoryProd, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
        hpq, hp, hq, hc, Matrix.zero_kronecker, zero_add, mul_one, one_mul,
        Matrix.add_kronecker, add_assoc]
      exact add_left_comm _ _ _
  · intro P U W L V Z hu hv
    have hc : U * (1 - P) * W = 1 - U * P * W := by
      rw [mul_sub, mul_one, sub_mul, hu]
    simp only [kTheoryProd, mul_add, add_mul, ← Matrix.mul_kronecker_mul,
      mul_one, hc, hv]
