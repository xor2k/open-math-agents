import OMAStatements.S_mo_118616
import Mathlib

open OMA.S_mo_118616

theorem OMA.solution : type_of% @OMA.S_mo_118616.main := by
  intro G inst f h g
  have e : (fun x : G => ‖f (g⁻¹ * x) - f x‖ ^ 2) = (fun x : G => ‖f (x * g⁻¹) - f x‖ ^ 2) := by
    funext x
    rw [mul_comm g⁻¹ x]
  rw [e]
  exact h g⁻¹
