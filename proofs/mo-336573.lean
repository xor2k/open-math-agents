import OMAStatements.S_mo_336573

open Polynomial OMA.S_mo_336573 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336573.main) := by
  intro H
  obtain ⟨a, b, hab⟩ := H 1 1 one_pos one_pos 1
  have := congrArg (fun p : R => (p.eval 0).coeff 1) hab
  simp [topQuotient, h, k, Finset.sum_range_succ] at this
  rw [coeff_X_pow_mul'] at this
  simp at this
