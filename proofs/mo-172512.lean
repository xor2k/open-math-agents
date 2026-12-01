import OMAStatements.S_mo_172512

open LinearMap
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_172512.main := by
  intro R _ _ m n _ A U V f g B M N Q
  let p := TensorProduct.map (range f).mkQ (range g).mkQ
  have hf : Function.Exact f (range f).mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
  have hg : Function.Exact g (range g).mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
  have hp : Function.Surjective p :=
    TensorProduct.map_surjective (range f).mkQ_surjective (range g).mkQ_surjective
  -- Right exactness identifies the kernel with the sum of the two block images.
  have hker : ker p = range B := by
    dsimp only [p, B]
    rw [TensorProduct.map_ker hf (range f).mkQ_surjective hg (range g).mkQ_surjective,
      range_coprod, sup_comm]
  let e : Q ≃ₗ[R] M ⊗[R] N :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (p.quotKerEquivOfSurjective hp)
  have hleft : Module.annihilator R M ≤ Module.annihilator R (M ⊗[R] N) := by
    intro r hr
    rw [Module.mem_annihilator] at hr ⊢
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact smul_zero r
    | tmul x y => rw [TensorProduct.smul_tmul', hr x, TensorProduct.zero_tmul]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  have hright : Module.annihilator R N ≤ Module.annihilator R (M ⊗[R] N) := by
    intro r hr
    rw [Module.mem_annihilator] at hr ⊢
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact smul_zero r
    | tmul x y => rw [← TensorProduct.tmul_smul, hr y, TensorProduct.tmul_zero]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  refine ⟨e.annihilator_eq, ?_, ?_⟩
  · rw [e.annihilator_eq]
    exact sup_le hleft hright
  · rintro ⟨q, hq⟩
    rw [e.annihilator_eq]
    refine le_antisymm ?_ hleft
    calc
      Module.annihilator R (M ⊗[R] N) ≤ Module.annihilator R (M ⊗[R] R) :=
        (q.lTensor M).annihilator_le_of_surjective (lTensor_surjective M hq)
      _ = Module.annihilator R M := (TensorProduct.rid R M).annihilator_eq
