import OMAStatements.S_arxiv_2002_04804

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_04804.main := by
  intro a b N X V₁ V₂ Ψ hΨ hX hV₁ hV₂ s hs t ht
  have constant_of_zero_deriv (f : ℝ → ℝ)
      (hf : ∀ u ∈ Set.Icc a b, HasDerivAt f 0 u) : f s = f t := by
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => 0) (C := 0)
      (fun u hu => (hf u hu).hasDerivWithinAt) (fun _ _ => by simp) ht hs
    have hzero : ‖f s - f t‖ = 0 := le_antisymm (by simpa using h) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  constructor
  · apply constant_of_zero_deriv (fun u => V₁ u ^ 2 + V₂ u ^ 2)
    intro u hu
    refine (((hV₁ u hu).pow 2).add ((hV₂ u hu).pow 2)).congr_deriv ?_
    norm_num [div_eq_mul_inv]
    ring
  · have h := constant_of_zero_deriv (fun u => Ψ (N * X u) + V₂ u) (by
      intro u hu
      have hcomp := (hΨ u hu).hasDerivAt.comp u ((hX u hu).const_mul N)
      refine (hcomp.add (hV₂ u hu)).congr_deriv ?_
      ring)
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using h)
