import OMAStatements.S_mo_394504
import Mathlib
open Topology
namespace OMA.S_mo_394504.Aux

lemma part1 (X : Type*) [AddCommGroup X] [UniformSpace X] [IsUniformAddGroup X]
      [Module ℝ X] [ContinuousSMul ℝ X] (D : Submodule ℝ X) (hD : Dense (D : Set X)) :
    Function.Bijective (fun f : X →L[ℝ] ℝ => f.comp D.subtypeL) := by
  haveI : IsUniformAddGroup D := inferInstanceAs (IsUniformAddGroup D.toAddSubgroup)
  have hdr : DenseRange D.subtypeL := by
    show DenseRange (Subtype.val : D → X)
    rw [DenseRange, Subtype.range_coe]; exact hD
  have hui : IsUniformInducing D.subtypeL := isUniformEmbedding_subtype_val.isUniformInducing
  constructor
  · intro f g h
    apply ContinuousLinearMap.coeFn_injective
    exact hdr.equalizer f.continuous g.continuous (funext fun x => by
      simpa using congrArg (fun k => k x) h)
  · intro g
    refine ⟨ContinuousLinearMap.extend g D.subtypeL, ?_⟩
    ext x
    exact ContinuousLinearMap.extend_eq g hdr hui x

end OMA.S_mo_394504.Aux

theorem OMA.solution : type_of% @OMA.S_mo_394504.main := by
  intro X _ _ _ _ _ _ _ _
  refine ⟨fun D hD => OMA.S_mo_394504.Aux.part1 X D hD, ?_⟩
  intro D hD S value
  have hS : Dense (S : Set X) := hD.mono Submodule.subset_span
  refine ⟨?_, ?_⟩
  · intro f g h
    ext ⟨x, hx⟩
    induction hx using Submodule.span_induction with
    | mem x hx => exact congrFun h ⟨x, hx⟩
    | zero =>
      show f 0 = g 0
      rw [map_zero, map_zero]
    | add x y hx hy ihx ihy =>
      show f (⟨x, hx⟩ + ⟨y, hy⟩) = g (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [map_add, map_add, ihx, ihy]
    | smul a x hx ih =>
      show f (a • ⟨x, hx⟩) = g (a • ⟨x, hx⟩)
      rw [map_smul, map_smul, ih]
  · ext φ
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨F, hF⟩ := (OMA.S_mo_394504.Aux.part1 X S hS).2 f
      refine ⟨F, ?_⟩
      funext x
      have := congrArg (fun k => k ⟨x, Submodule.subset_span x.property⟩) hF
      simpa [value] using this
    · rintro ⟨F, rfl⟩
      exact ⟨F.comp S.subtypeL, rfl⟩
