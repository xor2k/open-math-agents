import OMAStatements.S_mo_269372

open TensorProduct WithConv OMA.S_mo_269372

-- adapted from `LinearMap.convMul_eq_comp_tensorComponent` in FiniteLocallyFreeGroupSchemeExponent.killed_by_rank.variants.commutative.lean
private lemma eval_regularComponent {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    (f g : Module.Dual k H) (x : H) :
    g (regularComponent k H f x) = (toConv f * toConv g) x := by
  have h : g ∘ₗ (TensorProduct.lid k H).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id =
      LinearMap.mul' k k ∘ₗ TensorProduct.map f g := by
    apply TensorProduct.ext'
    intro a b
    simp [smul_eq_mul]
  rw [LinearMap.convMul_apply]
  exact LinearMap.congr_fun h (Coalgebra.comul x)

theorem OMA.solution : type_of% @OMA.S_mo_269372.main := by
  intro k H _ _ _ _ f
  constructor
  · rw [dualCoaction, LinearEquiv.symm_apply_eq]
    change (regularComponent k H f = dualTensorHom k H H (f ⊗ₜ[k] (1 : H))) ↔ _
    simp only [LinearMap.ext_iff, dualTensorHom_apply]
  · constructor
    · intro h g
      apply WithConv.ofConv_injective
      apply LinearMap.ext
      intro x
      change (toConv f * toConv g) x = g 1 * f x
      rw [← eval_regularComponent, h x, map_smul, smul_eq_mul, mul_comm]
    · intro h x
      apply (Module.evalEquiv k H).injective
      apply LinearMap.ext
      intro g
      simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, eval_regularComponent,
        h g, map_smul]
      change g 1 * f x = f x * g 1
      exact mul_comm _ _
