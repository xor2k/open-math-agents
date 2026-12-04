import OMAStatements.S_mo_473010
open OMA.S_mo_473010
open scoped BigOperators TensorProduct

lemma contraction_coords_473010 {k V ι : Type*} [Field k] [AddCommGroup V]
    [Module k V] [Fintype ι] (b : Module.Basis ι k V) (f : V →ₗ[k] V) :
    contraction b f = ∑ i, b.coord i (f (b i)) := by
  simp [contraction]

theorem OMA.solution : type_of% @OMA.S_mo_473010.main := by
  classical
  intro k V _ _ _ G W _ _ _ _ _ _ ι κ _ _ b c ρ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    rw [contraction_coords_473010]
    unfold Representation.character
    rw [LinearMap.trace_eq_matrix_trace k b]
    simp [Matrix.trace, LinearMap.toMatrix_apply]
  · rw [contraction_coords_473010, map_one]
    simp [Module.finrank_eq_card_basis b]
  · intro f h
    simp only [contraction_coords_473010]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    simp only [Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
      Module.Basis.coord_apply, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
  · intro a
    simp [contraction_coords_473010]
