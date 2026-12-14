import OMAStatements.S_mo_324789
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.TensorProduct.Finite

theorem OMA.solution : type_of% @OMA.S_mo_324789.main := by
  intro k V _ _ _ _
  refine ⟨⟨dualTensorHomEquiv k V V, fun φ v w => rfl⟩, ?_⟩
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  simp only [Module.finrank_tensorProduct, Module.Dual, Module.End,
    Module.finrank_linearMap, Module.finrank_self, mul_one]
