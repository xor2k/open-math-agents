import OMAStatements.S_mo_94903

open OMA.S_mo_94903

theorem OMA.solution : type_of% @OMA.S_mo_94903.main := by
  constructor
  · intro E ι _ _ _ _ p hp hd f
    constructor
    · intro hf
      obtain ⟨s, C, _, h⟩ := Seminorm.bound_of_continuous hp ((normSeminorm ℝ ℝ).comp f)
        (show Continuous (fun x => ‖f x‖) from hf.norm)
      have hs : ∃ i, s.sup p ≤ p i := by
        classical
        clear h
        induction s using Finset.induction_on with
        | empty => exact ⟨Classical.arbitrary ι, by simp⟩
        | @insert a s _ ih =>
          obtain ⟨b, hb⟩ := ih
          obtain ⟨i, ha, hi⟩ := hd a b
          exact ⟨i, by rw [Finset.sup_insert]; exact sup_le ha (hb.trans hi)⟩
      obtain ⟨i, hi⟩ := hs
      refine ⟨i, C, C.property, fun x => ?_⟩
      exact (h x).trans (mul_le_mul_of_nonneg_left (hi x) C.property)
    · rintro ⟨i, C, _, h⟩
      apply WithSeminorms.continuous_of_isBounded hp (norm_withSeminorms ℝ ℝ)
      apply Seminorm.IsBounded.of_real
      intro j
      refine ⟨{i}, C, ?_⟩
      rw [Finset.sup_singleton]
      exact h
  · intro I E F _ _ _ ι f
    letI : TopologicalSpace E := lcInductiveTopology ι
    constructor
    · intro hf i
      apply hf.comp
      exact continuous_sInf_rng.mpr fun t ht => ht.2.2.2 i
    · intro h
      apply continuous_iff_le_induced.mpr
      refine sInf_le ?_
      exact ⟨LocallyConvexSpace.induced f, topologicalAddGroup_induced f,
        continuousSMul_induced f, fun i => continuous_induced_rng.mpr (h i)⟩
