import OMAStatements.S_mo_433840
open OMA.S_mo_433840

theorem OMA.solution : type_of% @OMA.S_mo_433840.main := by
  constructor
  · simp
  · intro b _ h
    have hprod : b * star b = -1 := calc
      b * star b = (b⁻¹ * (star b)⁻¹)⁻¹ := by
        rw [mul_inv_rev, inv_inv, inv_inv, mul_comm]
      _ = -1 := by rw [h]; simp
    have hre := congrArg Complex.re hprod
    change (b * (starRingEnd ℂ) b).re = (-1 : ℂ).re at hre
    simp [Complex.mul_re] at hre
    nlinarith [sq_nonneg b.re, sq_nonneg b.im]
