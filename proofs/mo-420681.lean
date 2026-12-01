import OMAStatements.S_mo_420681

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_420681.main := by
  intro s hs hdisj hcover
  have hcell (x : ℝ) : ∃! i, x ∈ s i := by
    have hx : x ∈ ⋃ i, s i := hcover.symm ▸ mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨i, hi, fun j hj => by
      by_contra hji
      exact disjoint_left.mp (hdisj hji) hj hi⟩
  let e := Set.sigmaEquiv s hcell
  have hcont : Continuous e :=
    continuous_sigma fun _ => continuous_subtype_val
  have hmeas : Measurable e := by
    intro u hu
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro i
    exact hu.preimage measurable_subtype_coe
  have hinv : Measurable e.symm := by
    intro u hu
    rw [← e.image_eq_preimage_symm]
    have hsplit :
        e '' u = ⋃ i, (Subtype.val : s i → ℝ) '' (@Sigma.mk ℕ (fun j => s j) i ⁻¹' u) := by
      conv_lhs => rw [← iUnion_image_preimage_sigma_mk_eq_self u, image_iUnion]
      simp only [image_image]
      rfl
    rw [hsplit]
    exact MeasurableSet.iUnion fun i =>
      (MeasurableEmbedding.subtype_coe (hs i)).measurableSet_image.mpr
        (MeasurableSpace.measurableSet_iInf.mp hu i)
  exact ⟨⟨e, hmeas, hinv⟩, hcont⟩
