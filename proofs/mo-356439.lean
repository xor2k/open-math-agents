import OMAStatements.S_mo_356439

open OMA.S_mo_356439

theorem OMA.solution : type_of% @OMA.S_mo_356439.main := by
  classical
  intro M N L P _ _ _ _ j ψ q D hker hcut hspan
  let T : Ideal L := Ideal.map ψ (RingHom.ker j)
  change Function.Surjective q ∧ RingHom.ker q = T
  constructor
  · intro b
    choose u hu using fun i => hcut i (D.resZ i b)
    refine ⟨∑ i, D.ext i (u i), ?_⟩
    simp only [map_sum, D.ext_square, hu, D.sum_extZ]
  · apply le_antisymm
    · intro x hx
      have hxq : q x = 0 := hx
      rw [← D.sum_ext x]
      apply Submodule.sum_mem
      intro i _
      let J : Ideal (D.U i) :=
        { carrier := {u | ∀ v, D.ext i (v * u) ∈ T}
          zero_mem' := by
            intro v
            simp
          add_mem' := by
            intro u w hu hw v
            rw [mul_add, map_add]
            exact T.add_mem (hu v) (hw v)
          smul_mem' := by
            intro c u hu v
            change D.ext i (v * (c * u)) ∈ T
            rw [← mul_assoc]
            exact hu (v * c) }
      obtain ⟨g, hg, hgen⟩ := hspan i
      have hle : RingHom.ker (D.cut i) ≤ J := by
        rw [hgen, Ideal.span_le]
        intro u hu
        obtain ⟨a, ha, rfl⟩ := hu
        change ∀ v, D.ext i (v * D.res i (ψ a)) ∈ T
        intro v
        rw [D.ext_mul]
        have hja : a ∈ RingHom.ker j := hg a ha
        exact T.mul_mem_left _ (Ideal.mem_map_of_mem ψ hja)
      have hloc : D.res i x ∈ RingHom.ker (D.cut i) := by
        change D.cut i (D.res i x) = 0
        rw [D.square, hxq, map_zero]
      have hmem : ∀ v, D.ext i (v * D.res i x) ∈ T := hle hloc
      simpa only [one_mul] using hmem 1
    · change Ideal.map ψ (RingHom.ker j) ≤ RingHom.ker q
      apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      change q (ψ a) = 0
      exact hker a ha
