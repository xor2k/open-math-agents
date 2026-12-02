import OMAStatements.S_mo_476334
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476334.main := by
  intro n hn
  have h := congr_arg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  rw [h, ArithmeticFunction.one_apply, if_neg hn.ne']
