import OMAStatements.S_mo_397389

open OMA.S_mo_397389

theorem OMA.solution : type_of% @OMA.S_mo_397389.main := by
  intro m
  let aug : (Fin (m + 1) → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun f => ∑ i, f i
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  have hs (i : Fin (m + 1)) : aug (Pi.single i 1) = 1 := by
    simp [aug, Pi.single_apply]
  refine ⟨Submodule.Quotient.mk (Pi.single (0 : Fin (m + 1)) (1 : ℤ)), 0, ?_⟩
  intro h
  obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range (topDifferential m))).mp h
  have he := congrArg aug ha
  change aug (∑ p : OmittedPair m, a p • (Pi.single p.1.1 1 - Pi.single p.1.2 1)) =
    aug (Pi.single 0 1) at he
  simp only [map_sum, map_smul, map_sub, hs, sub_self, smul_zero, Finset.sum_const_zero] at he
  exact zero_ne_one he
