import OMAStatements.S_mo_108364
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_108364.main := by
  intro steps
  induction steps with
  | nil => intro _; simp
  | cons v t ih =>
    intro h
    have hv := h v (by simp)
    have ht := ih (fun w hw => h w (by simp [hw]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    rcases hv with rfl | rfl | rfl | rfl <;> simp [List.sum_map_add] at ht ⊢ <;> omega
