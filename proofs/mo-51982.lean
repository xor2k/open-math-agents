import OMAStatements.S_mo_51982
open OMA.S_mo_51982

theorem OMA.solution : type_of% @OMA.S_mo_51982.main := by
  intro k A _ _ _ _ n
  induction n with
  | zero =>
    intro x hx
    simp
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz]
      apply Submodule.add_mem
      · exact Submodule.smul_mem_smul ha Submodule.mem_top
      · rw [pow_succ', mul_smul]
        exact Submodule.smul_mem_smul hb (ih a ha)
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
