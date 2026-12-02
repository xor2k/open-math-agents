import OMAStatements.S_mo_194964
import Mathlib

open OMA.S_mo_194964 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194964.main) := by
  intro h
  have key := h 1 one_pos le_rfl (fun t x => fun i => (if i = 0 then (-1:ℝ) else 0) + x 1 * x 2)
    (by
      apply continuous_pi; intro i
      fun_prop)
    (by
      refine ⟨0, Pi.single 1 1, Pi.single 2 1, ?_⟩
      intro hh
      have := congrFun hh 0
      simp [Pi.single_apply] at this)
    (fun t i => if i = 0 then -t else 0)
    (by
      apply continuous_pi; intro i
      by_cases hi : i = 0 <;> simp [hi] <;> fun_prop)
    (by
      intro t ht
      funext i
      simp only [OMA.S_mo_194964.Caputo, if_true]
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi])
    (by intro i; by_cases hi : i = 0 <;> simp [hi]) 1 zero_le_one 0
  norm_num at key
