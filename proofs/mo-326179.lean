import OMAStatements.S_mo_326179

open OMA.S_mo_326179

theorem OMA.solution : type_of% @OMA.S_mo_326179.main := by
  intro K _ L _ _ S _ _ D η hD hη hcomm t X Y
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hD X Y, hη X Y,
    add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_add, smul_sub, hcomm X Y]
  abel
