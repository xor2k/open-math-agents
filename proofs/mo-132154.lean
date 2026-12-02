import OMAStatements.S_mo_132154

open Module TensorProduct OMA.S_mo_132154
open scoped TensorProduct

private theorem evaluate_tmul {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (v : V) (w : W) (φ : Dual K V) (ψ : Dual K W) :
    evaluate (v ⊗ₜ[K] w) φ ψ = φ v * ψ w := by
  simp only [evaluate, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.lcurry_apply, TensorProduct.dualDistrib_apply, Module.Dual.eval_apply]

theorem OMA.solution : type_of% @OMA.S_mo_132154.main := by
  intro K V W _ _ _ _ _ _ _
  refine ⟨?_, evaluate_tmul, ?_⟩
  · -- Reflexivity, duality of tensor products, and the universal property give the equivalence.
    exact ((TensorProduct.congr (Module.evalEquiv K V) (Module.evalEquiv K W)).trans
      ((TensorProduct.dualDistribEquiv K (Dual K V) (Dual K W)).trans
        (TensorProduct.lift.equiv (RingHom.id K) (Dual K V) (Dual K W) K).symm)).bijective
  · intro V' W' _ _ _ _ a b t φ ψ
    -- adapted from `LinearMap.tensorComponent_map` in FiniteLocallyFreeGroupSchemeExponent.killed_by_rank.variants.commutative.lean
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => simp only [TensorProduct.map_tmul, evaluate_tmul, LinearMap.comp_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
