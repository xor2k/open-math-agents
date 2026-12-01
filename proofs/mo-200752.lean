import OMAStatements.S_mo_200752

open TensorProduct
open scoped TensorProduct BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_200752.main := by
  intro K X Y U _ _ _ _ _ _ _ _ f ι _ b x
  have expand : coevaluation K U 1 = ∑ i, b i ⊗ₜ[K] b.coord i := by
    classical
    apply (TensorProduct.comm K U (Module.Dual K U)).injective
    apply (dualTensorHomEquivOfBasis (N := U) b).injective
    ext v
    rw [coevaluation_apply_one]
    simp only [map_sum, comm_tmul, dualTensorHomEquivOfBasis_apply, LinearMap.sum_apply,
      dualTensorHom_apply, Module.Basis.coord_apply, Module.Basis.sum_repr]
  have contract (φ : Module.Dual K U) :
      TensorProduct.map LinearMap.id (contractRight K U) ∘ₗ
          (TensorProduct.assoc K Y U (Module.Dual K U)).toLinearMap ∘ₗ
          (TensorProduct.mk K (Y ⊗[K] U) (Module.Dual K U)).flip φ =
        TensorProduct.map LinearMap.id φ := by
    apply TensorProduct.ext'
    intro y u
    simp
  rw [expand, TensorProduct.tmul_sum]
  simp only [map_sum, assoc_symm_tmul, map_tmul, LinearMap.id_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (TensorProduct.rid K Y)
    (LinearMap.congr_fun (contract (b.coord i)) (f (x ⊗ₜ[K] b i)))
