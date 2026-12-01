import OMAStatements.S_mo_510808

open OMA.S_mo_510808

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_510808.main := by
  intro K _ f p q
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross, grad, hessGrad₂, hessDeriv₂,
      hess, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.single_apply, Fin.reduceEq,
      if_true, if_false, mul_one, mul_zero, add_zero, zero_add] <;>
    ring1
