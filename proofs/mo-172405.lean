import OMAStatements.S_mo_172405

open OMA.S_mo_172405
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_172405.main := by
  intro G _ A a ha
  have ha_inv : a⁻¹ ∈ A⁻¹ := by
    simpa using ha
  have h : (a * a⁻¹) * a ∈ (A * A⁻¹) * A :=
    Set.mul_mem_mul (Set.mul_mem_mul ha ha_inv) ha
  simpa only [mul_inv_cancel, one_mul] using h
