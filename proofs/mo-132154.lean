import OMAStatements.S_mo_132154
import Mathlib

open Module TensorProduct

theorem hevAll {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (v : V) (w : W) (φ : Dual K V) (ψ : Dual K W) :
    OMA.S_mo_132154.evaluate (v ⊗ₜ[K] w) φ ψ = φ v * ψ w := by
  simp [OMA.S_mo_132154.evaluate]

theorem OMA.solution : type_of% @OMA.S_mo_132154.main := by
  intro K V W _ _ _ _ _ _ _
  refine ⟨?_, hevAll, ?_⟩
  · unfold OMA.S_mo_132154.evaluate
    rw [LinearMap.coe_comp, LinearMap.coe_comp]
    refine Function.Bijective.comp ?_ (Function.Bijective.comp ?_ ?_)
    · exact (TensorProduct.lift.equiv (RingHom.id K) (Dual K V) (Dual K W) K).symm.bijective
    · exact (TensorProduct.dualDistribEquiv K (Dual K V) (Dual K W)).bijective
    · exact (TensorProduct.congr (Module.evalEquiv K V) (Module.evalEquiv K W)).bijective
  · intro V' W' _ _ _ _ a b t φ ψ
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [hevAll]
    | add x y hx hy => simp [hx, hy]
