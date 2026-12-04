import OMAStatements.S_mo_86419

open OMA.S_mo_86419
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_86419.main := by
  intro V W _ _ _ _
  let ev (a : V) : SymmetricAlgebra ℝ (V →ₗ[ℝ] ℝ) →ₐ[ℝ] ℝ :=
    SymmetricAlgebra.lift (LinearMap.applyₗ a)
  let bil (a : V) : SymmetricAlgebra ℝ (V →ₗ[ℝ] ℝ) →ₗ[ℝ] W →ₗ[ℝ] W :=
    (Algebra.lsmul ℝ ℝ W).toLinearMap.comp (ev a).toLinearMap
  refine ⟨LinearMap.pi (fun a => TensorProduct.lift (bil a)), ?_⟩
  intro i x ω a
  simp [bil, ev, map_prod]
