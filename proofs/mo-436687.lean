import OMAStatements.S_mo_436687
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436687.main) := by
  intro h
  have := h ℚ 1 0 (by norm_num) (fun _ _ => 1) (by
    intro i j
    simp [MvPolynomial.degreeOf_C])
  obtain ⟨r, hr, a, b, hab, -⟩ := this
  have hr0 : r = 0 := by omega
  subst hr0
  have := congrFun (congrFun hab 0) 0
  simp at this
