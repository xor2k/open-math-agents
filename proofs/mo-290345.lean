import OMAStatements.S_mo_290345

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_290345.main := by
  intro n hn
  refine ⟨fun z => ∏ i, z i, ?_, ?_, ?_⟩
  · intro z
    exact (hasFDerivAt_finsetProd (𝕜 := ℂ) (u := Finset.univ) (x := z)).differentiableAt
  · refine ⟨fun _ => 0, fun _ => 1, ?_⟩
    have hzero : (∏ _i : Fin n, (0 : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) rfl
    simpa only [hzero, Finset.prod_const_one] using (zero_ne_one : (0 : ℂ) ≠ 1)
  · intro r _
    apply Set.Subset.antisymm
    · exact fun _ hz => hz.1
    · intro z hz
      refine ⟨hz, ?_⟩
      intro w hw
      change ‖∏ i, w i‖ ≤ ‖∏ i, z i‖
      rw [Complex.norm_prod, Complex.norm_prod]
      exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => (hz i).symm ▸ hw i)
