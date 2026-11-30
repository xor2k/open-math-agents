import OMAStatements.S_mo_311818
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_311818.main := by
  intro G L _ _ _ d hd ρ b hb
  set K : Submodule ℂ (EuclideanSpace ℂ (G × G)) :=
    Submodule.span ℂ (Set.image (fun p => b p) {p | p.1.1 = p.2.1}) with hK
  refine ⟨(K.starProjection : EuclideanSpace ℂ (G × G) →L[ℂ] EuclideanSpace ℂ (G × G)),
    Submodule.isSymmetricProjection_starProjection K, ?_, ?_⟩
  · exact Submodule.range_starProjection K
  · intro μ ν i j k l hμν
    have hmem : b (⟨μ, (i, j)⟩, ⟨ν, (k, l)⟩) ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨q, hq, rfl⟩ := hx
        have hne : q ≠ (⟨μ, (i, j)⟩, ⟨ν, (k, l)⟩) := by
          intro h
          apply hμν
          have := hq
          rw [h] at this
          exact this
        exact b.orthonormal.inner_eq_zero (Ne.symm hne)
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]
    exact (Submodule.starProjection_apply_eq_zero_iff K).2 hmem
