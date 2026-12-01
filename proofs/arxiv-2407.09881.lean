import OMAStatements.S_arxiv_2407_09881

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_09881.main := by
  intro G H _ _ _ φ χ μ lon hcomm hμ hχlon hlon
  have hcomm' : Commute (φ μ) (φ lon) := by
    show φ μ * φ lon = φ lon * φ μ
    simpa only [map_mul] using congrArg φ hcomm
  let f : Multiplicative (ℤ × ℤ) →* H :=
    { toFun := fun x => φ μ ^ x.toAdd.1 * φ lon ^ x.toAdd.2
      map_one' := by
        change φ μ ^ (0 : ℤ) * φ lon ^ (0 : ℤ) = 1
        simp
      map_mul' := fun x y => by
        change φ μ ^ (x.toAdd.1 + y.toAdd.1) * φ lon ^ (x.toAdd.2 + y.toAdd.2) =
          (φ μ ^ x.toAdd.1 * φ lon ^ x.toAdd.2) * (φ μ ^ y.toAdd.1 * φ lon ^ y.toAdd.2)
        rw [zpow_add, zpow_add]
        exact ((hcomm'.symm.zpow_zpow x.toAdd.2 y.toAdd.1).mul_mul_mul_comm _ _).symm }
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_one f).2
    intro x hx
    change φ μ ^ x.toAdd.1 * φ lon ^ x.toAdd.2 = 1 at hx
    have hχ : χ (φ μ) ^ x.toAdd.1 = 1 := by
      simpa only [map_mul, map_zpow, map_one, hχlon, one_zpow, mul_one] using congrArg χ hx
    have hm : x.toAdd.1 = 0 := (IsMulTorsionFree.zpow_eq_one_iff_right hμ).1 hχ
    have hp : φ lon ^ x.toAdd.2 = 1 := by simpa only [hm, zpow_zero, one_mul] using hx
    have hl : x.toAdd.2 = 0 := (IsMulTorsionFree.zpow_eq_one_iff_right hlon).1 hp
    exact Multiplicative.toAdd.injective (Prod.ext hm hl)
  have hrange : f.range = (Subgroup.closure {μ, lon}).map φ := by
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact Subgroup.mul_mem _
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
    · rw [Subgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · refine ⟨Multiplicative.ofAdd (1, 0), ?_⟩
        change φ μ ^ (1 : ℤ) * φ lon ^ (0 : ℤ) = φ μ
        simp
      · refine ⟨Multiplicative.ofAdd (0, 1), ?_⟩
        change φ μ ^ (0 : ℤ) * φ lon ^ (1 : ℤ) = φ lon
        simp
  exact ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hrange)⟩
