import OMAStatements.S_mo_419161

open Module.End

theorem OMA.solution : type_of% @OMA.S_mo_419161.main := by
  intro k G V _ _ _ _ _ _ _ _ _ hirr z hz
  let f : Module.End k V :=
    { toFun := fun v => z • v
      map_add' := smul_add z
      map_smul' := fun a v => (smul_comm a z v).symm }
  obtain ⟨c, hc⟩ := exists_eigenvalue f
  have htop : f.eigenspace c = ⊤ := by
    refine (hirr (f.eigenspace c) ?_).resolve_left (hasEigenvalue_iff.mp hc)
    intro g w
    have hw : z • (w : V) = c • (w : V) := mem_eigenspace_iff.mp w.property
    apply mem_eigenspace_iff.mpr
    change z • (g • (w : V)) = c • (g • (w : V))
    rw [← mul_smul, ((Set.mem_center_iff.mp hz).comm g).eq, mul_smul, hw,
      smul_comm c g]
  have hscalar : ∀ v : V, z • v = c • v := by
    intro v
    exact mem_eigenspace_iff.mp (show v ∈ f.eigenspace c by rw [htop]; exact Submodule.mem_top)
  refine ⟨c, ?_, hscalar, ?_⟩
  · intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    apply hv
    calc
      v = z⁻¹ • (z • v) := (inv_smul_smul z v).symm
      _ = 0 := by rw [hscalar, h, zero_smul, smul_zero]
  · intro v
    rw [hscalar]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton v))
