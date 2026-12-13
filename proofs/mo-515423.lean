import OMAStatements.S_mo_515423
import Mathlib.Topology.DenseEmbedding

theorem OMA.solution : type_of% @OMA.S_mo_515423.main := by
  intro X _ _ _
  refine ⟨{
    toFun := fun f n => f (TopologicalSpace.denseSeq X n)
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl
    map_star' := fun _ => rfl
  }, ?_⟩
  intro f g h
  exact DFunLike.coe_injective
    ((TopologicalSpace.denseRange_denseSeq X).equalizer f.continuous g.continuous h)
