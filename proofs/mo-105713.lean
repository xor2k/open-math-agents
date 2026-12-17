import OMAStatements.S_mo_105713

open UpperHalfPlane MatrixGroups Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105713.main) := by
  intro h
  have h1 : OMA.S_mo_105713.IsHecke 12 1 (1 : Module.End ℂ (ModularForm 𝒮ℒ 12)) := by
    intro f m
    simp
  have hsep := h 12 1 Nat.one_pos 1 h1
  rw [LinearMap.charpoly_one] at hsep
  have hdim : Module.finrank ℂ (ModularForm 𝒮ℒ 12) = 2 := by
    have := ModularForm.dimension_level_one 12 ⟨6, rfl⟩
    have h2 : ¬ (12 ≡ 2 [MOD 12]) := by decide
    rw [if_neg h2] at this
    exact Module.finrank_eq_of_rank_eq (by simpa using this)
  rw [hdim] at hsep
  have hsq := hsep.squarefree
  have hu := hsq (X - 1) (by rw [pow_two])
  have : (X - C (1:ℂ)).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit (by simpa using hu)
  rw [natDegree_X_sub_C] at this
  exact one_ne_zero this
