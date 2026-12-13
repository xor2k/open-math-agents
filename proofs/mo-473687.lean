import OMAStatements.S_mo_473687

namespace OMA.HopfProof

open TensorProduct HopfAlgebra
open OMA.S_mo_473687

variable {k H M N : Type} [CommRing k] [Ring H] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

noncomputable def actionLift
    (p : H →ₗ[k] (M →ₗ[k] M)) (q : H →ₗ[k] (N →ₗ[k] N)) :
    H ⊗[k] H →ₗ[k] (M ⊗[k] N →ₗ[k] M ⊗[k] N) :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun a b => TensorProduct.map (p a) (q b))
      (fun a₁ a₂ b => by
        apply TensorProduct.ext'
        intro m n
        simp [TensorProduct.add_tmul])
      (fun c a b => by
        apply TensorProduct.ext'
        intro m n
        simp [TensorProduct.smul_tmul'])
      (fun a b₁ b₂ => by
        apply TensorProduct.ext'
        intro m n
        simp [TensorProduct.tmul_add])
      (fun c a b => by
        apply TensorProduct.ext'
        intro m n
        simp [TensorProduct.tmul_smul]))

theorem actionLift_tmul (p : H →ₗ[k] (M →ₗ[k] M))
    (q : H →ₗ[k] (N →ₗ[k] N)) (a b : H) :
    actionLift p q (a ⊗ₜ[k] b) = TensorProduct.map (p a) (q b) := by
  simp [actionLift, LinearMap.mk₂_apply]

variable [Module H M] [IsScalarTower k H M] [Module H N] [IsScalarTower k H N]

theorem modRep_one : modRep k H M 1 = LinearMap.id := by
  ext m
  exact one_smul H m

theorem modRep_mul (a b : H) :
    modRep k H M (a * b) = (modRep k H M a).comp (modRep k H M b) := by
  ext m
  exact mul_smul a b m

theorem actionLift_mul (x y : H ⊗[k] H) (t : M ⊗[k] N) :
    actionLift (modRep k H M) (modRep k H N) (x * y) t =
      actionLift (modRep k H M) (modRep k H N) x
        (actionLift (modRep k H M) (modRep k H N) y t) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' ih ih' => simp [add_mul, ih, ih']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' ih ih' => simp [mul_add, ih, ih']
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      simp only [actionLift_tmul, modRep_mul, TensorProduct.map_comp, LinearMap.comp_apply]

theorem eval_tmul (f : M →ₗ[k] k) (m : M) :
    evalMap k M (f ⊗ₜ[k] m) = f m := by
  simp [evalMap, LinearMap.mk₂_apply]

theorem eval_actionLift (x : H ⊗[k] H) (f : M →ₗ[k] k) (m : M) :
    evalMap k M
        (actionLift (dualRep k H M) (modRep k H M) x (f ⊗ₜ[k] m)) =
      f (LinearMap.mul' k H ((antipode k).rTensor H x) • m) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y ih ih' => simp [add_smul, ih, ih']
  | tmul a b =>
    simp only [actionLift_tmul, TensorProduct.map_tmul, eval_tmul,
      LinearMap.rTensor_tmul, LinearMap.mul'_apply]
    exact congrArg f (mul_smul (antipode k a) b m).symm

end OMA.HopfProof

open TensorProduct HopfAlgebra OMA.HopfProof OMA.S_mo_473687

theorem OMA.solution : type_of% @OMA.S_mo_473687.main := by
  intro k H _ _ _ M N _ _ _ _ _ _ _ _
  refine ⟨⟨?_, ?_⟩, ⟨Bialgebra.counit_one, Bialgebra.counit_mul⟩, ⟨?_, ?_⟩, ?_⟩
  · change actionLift (modRep k H M) (modRep k H N) (Coalgebra.comul (R := k) 1) = _
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, actionLift_tmul,
      modRep_one, modRep_one, TensorProduct.map_id]
  · intro a b
    apply LinearMap.ext
    intro t
    change actionLift (modRep k H M) (modRep k H N) (Coalgebra.comul (R := k) (a * b)) t =
      actionLift (modRep k H M) (modRep k H N) (Coalgebra.comul (R := k) a)
        (actionLift (modRep k H M) (modRep k H N) (Coalgebra.comul (R := k) b) t)
    rw [Bialgebra.comul_mul, actionLift_mul]
  · ext f m
    change f (antipode k (1 : H) • m) = f m
    rw [antipode_one, one_smul]
  · intro a b
    ext f m
    change f (antipode k (a * b) • m) = f (antipode k b • (antipode k a • m))
    rw [antipode_mul_antidistrib, mul_smul]
  · intro h t
    suffices e : (evalMap k M).comp
        (tensorAct k H (M →ₗ[k] k) M (dualRep k H M) (modRep k H M) h) =
        Coalgebra.counit (R := k) h • evalMap k M by
      exact LinearMap.congr_fun e t
    apply TensorProduct.ext'
    intro f m
    change evalMap k M (actionLift (dualRep k H M) (modRep k H M)
      (Coalgebra.comul (R := k) h) (f ⊗ₜ[k] m)) =
      Coalgebra.counit (R := k) h * evalMap k M (f ⊗ₜ[k] m)
    rw [eval_actionLift, mul_antipode_rTensor_comul_apply, algebraMap_smul, map_smul,
      eval_tmul]
    rfl
