import OMAStatements.S_mo_248720
import Mathlib

namespace OMAH248720
open scoped Manifold ContDiff

noncomputable instance cs : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty :=
  ChartedSpace.empty _ Empty

instance ma : MulAction Circle Empty where
  smul _ x := x
  one_smul x := x.elim
  mul_smul _ _ x := x.elim

instance sm : ContMDiffSMul (𝓡 1) (𝓡 0) ∞ Circle Empty where
  contMDiff_smul := fun p => p.2.elim

end OMAH248720

open scoped Manifold ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248720.main) := by
  intro h
  have he : IsEmpty (MulAction.orbitRel.Quotient Circle Empty) :=
    ⟨fun x => Quotient.inductionOn x (fun a => a.elim)⟩
  have hq := h 1 0 0 Circle Empty (fun _ (x : Empty) => x.elim) inferInstance
    ⟨⟨∅, Set.countable_empty, Subsingleton.elim _ _⟩⟩ (ChartedSpace.empty _ _)
  omega
