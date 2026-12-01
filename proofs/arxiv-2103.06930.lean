import OMAStatements.S_arxiv_2103_06930

open scoped TensorProduct
open OMA.S_arxiv_2103_06930

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06930.main := by
  intro G _ K U _ _
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_mono (show K ⊓ U ≤ K from inf_le_left))
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨n, hn, _, hU⟩ :=
      U.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero k
    have hpow : classOf (k ^ n) = (n : ℚ) • classOf k := by
      rw [classOf, map_pow, ofMul_pow, Nat.cast_smul_eq_nsmul, classOf]
      simpa only [TensorProduct.mk_apply] using
        map_nsmul (TensorProduct.mk ℤ ℚ (Additive (Abelianization G)) 1) n
          (Additive.ofMul (Abelianization.of k))
    have hmem : classOf (k ^ n) ∈ Submodule.span ℚ (classOf '' (↑(K ⊓ U) : Set G)) :=
      Submodule.subset_span ⟨k ^ n, ⟨K.pow_mem hk n, hU⟩, rfl⟩
    rw [hpow, Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr hn.ne')] at hmem
    exact hmem
