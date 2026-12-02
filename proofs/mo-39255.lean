import OMAStatements.S_mo_39255

theorem OMA.solution : type_of% @OMA.S_mo_39255.main := by
  intro n B v hB
  let U := Matrix.replicateCol Unit (fun _ : Fin n => (1 : ℂ))
  let V := Matrix.replicateRow Unit v
  change (B + U * V).det = B.det * (1 + V * B⁻¹ * U).det
  have hfactor : B + U * V = B * (1 + (B⁻¹ * U) * V) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_left B U hB]
  -- adapted from `det_ones_update` in proofs/oeis-a370724.lean
  rw [hfactor, Matrix.det_mul, Matrix.det_one_add_mul_comm, ← Matrix.mul_assoc]
