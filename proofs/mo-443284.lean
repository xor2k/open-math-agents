import OMAStatements.S_mo_443284
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

open scoped TensorProduct
open Algebra.TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_443284.main := by
  intro k A B _ _ _ _ _ _ _
  let Φ : ((A ≃ₐ[k] A) × (B ≃ₐ[k] B)) →* ((A ⊗[k] B) ≃ₐ[k] (A ⊗[k] B)) :=
    { toFun := fun p => Algebra.TensorProduct.congr p.1 p.2
      map_one' := congr_refl
      map_mul' := fun p q => congr_trans q.1 p.1 q.2 p.2 }
  refine ⟨Φ, ?_, fun _ _ => rfl⟩
  intro p q h
  change Algebra.TensorProduct.congr p.1 p.2 = Algebra.TensorProduct.congr q.1 q.2 at h
  apply Prod.ext
  · ext a
    apply includeLeft_injective (S := k) (A := A) (algebraMap k B).injective
    simpa [congr_apply] using DFunLike.congr_fun h (a ⊗ₜ[k] (1 : B))
  · ext b
    apply includeRight_injective (B := B) (algebraMap k A).injective
    simpa [congr_apply] using DFunLike.congr_fun h ((1 : A) ⊗ₜ[k] b)
