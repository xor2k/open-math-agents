import OMAStatements.S_mo_442862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442862.main := by
  intro E _ _ Y V hY hV hV0
  have hV_const : ∀ s t, V s = V t := by
    intro s t
    exact is_const_of_deriv_eq_zero (fun x => (hV x).differentiableAt) (fun x => (hV x).deriv) s t
  have hV_zero : ∀ t, V t = 0 := by
    intro t
    rw [hV_const t 0]
    exact hV0 0 le_rfl
  refine ⟨hV_zero, ?_⟩
  intro s t
  have hY0 : ∀ x, HasDerivAt Y 0 x := fun x => by
    rw [← hV_zero x]
    exact hY x
  exact is_const_of_deriv_eq_zero (fun x => (hY0 x).differentiableAt) (fun x => (hY0 x).deriv) s t
