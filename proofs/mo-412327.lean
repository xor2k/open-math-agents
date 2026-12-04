import OMAStatements.S_mo_412327
open OMA.S_mo_412327

theorem OMA.solution : type_of% @OMA.S_mo_412327.main := by
  classical
  intro n X S hX _hS htr
  let E := EuclideanSpace ℂ (Fin n)
  let k := Module.finrank ℂ E
  have hk : Module.finrank ℂ E = k := rfl
  let b := hX.eigenvectorBasis hk
  have hproj :
      (∑ μ : Module.End.Eigenvalues X,
        (Module.End.eigenspace X (μ : ℂ)).starProjection.toLinearMap) =
        (LinearMap.id : E →ₗ[ℂ] E) := by
    apply b.toBasis.ext
    intro i
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.sum_apply, LinearMap.id_apply]
    let μ : Module.End.Eigenvalues X :=
      ⟨(hX.eigenvalues hk i : ℂ), hX.hasEigenvalue_eigenvalues hk i⟩
    have hx : b i ∈ Module.End.eigenspace X (μ : ℂ) :=
      Module.End.mem_eigenspace_iff.mpr (hX.apply_eigenvectorBasis hk i)
    rw [Finset.sum_eq_single μ]
    · exact Submodule.starProjection_eq_self_iff.mpr hx
    · intro ν _hν hne
      change (Module.End.eigenspace X (ν : ℂ)).starProjection (b i) = 0
      apply (Submodule.starProjection_apply_eq_zero_iff _).mpr
      apply (Submodule.mem_orthogonal _ _).mpr
      intro y hy
      have hcoe : (ν : ℂ) ≠ (μ : ℂ) := fun he => hne (Subtype.ext he)
      exact hX.orthogonalFamily_eigenspaces hcoe ⟨y, hy⟩ ⟨b i, hx⟩
    · simp
  have hsum :
      (∑ μ : Module.End.Eigenvalues X,
        (Module.End.eigenspace X (μ : ℂ)).starProjection.toLinearMap ∘ₗ S) = S := by
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] using
      congrArg (fun f : E →ₗ[ℂ] E => f (S x)) hproj
  refine ⟨hsum, ?_⟩
  rw [← map_sum, hsum, htr]
