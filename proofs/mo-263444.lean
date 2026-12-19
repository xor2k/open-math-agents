import OMAStatements.S_mo_263444

theorem OMA.solution : type_of% @OMA.S_mo_263444.main := by
  intro p hp K _ _ V q hq_smul hq_ker hq_surj
  rintro ⟨f, hf_surj, hf_smul⟩
  let i0 : Fin (p - 1) := ⟨0, by omega⟩
  let h : V →ₗ[K] V :=
    { toFun := fun v => q (f v i0)
      map_add' := fun v w => by
        rw [map_add f]
        exact map_add q (f v i0) (f w i0)
      map_smul' := fun a v => by
        rw [hf_smul]
        exact hq_smul a (f v i0) }
  have hh_surj : Function.Surjective h := by
    intro w
    obtain ⟨x, rfl⟩ := hq_surj w
    obtain ⟨v, hv⟩ := hf_surj (fun _ => x)
    refine ⟨v, ?_⟩
    change q (f v i0) = q x
    rw [hv]
  have hh_inj : Function.Injective h := LinearMap.injective_iff_surjective.mpr hh_surj
  obtain ⟨v1, hv1⟩ := hf_surj (fun _ => (1 : K))
  have hv1_zero : v1 = 0 := by
    apply hh_inj
    rw [map_zero h]
    change q (f v1 i0) = 0
    rw [hv1]
    exact (hq_ker 1).mpr ⟨1, one_pow p⟩
  rw [hv1_zero, map_zero] at hv1
  exact one_ne_zero (show (1 : K) = 0 from congrArg (fun u : V => u i0) hv1.symm)
