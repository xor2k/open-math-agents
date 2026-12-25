import OMAStatements.S_mo_420740
import Mathlib

namespace OMA_Helpers

theorem etf (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L]
    [Module.Finite K L] : Algebra.Etale K L := by
  have h1 : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  have h2 : Algebra.FinitePresentation K L :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  constructor <;> assumption

theorem ind (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L] :
    OMA.S_mo_420740.IndFiniteEtale K L := by
  intro s
  have hf : FiniteDimensional K (IntermediateField.adjoin K (s : Set L)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  exact ⟨IntermediateField.adjoin K (s : Set L),
    fun x hx => IntermediateField.subset_adjoin K _ hx, hf, etf K _⟩

theorem et (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L] :
    Algebra.Etale K L ↔ Module.Finite K L := by
  constructor
  · intro h
    exact Algebra.FormallyUnramified.finite_of_free K L
  · intro h
    exact etf K L

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_420740.main := by
  refine ⟨fun K L _ _ _ _ => ⟨OMA_Helpers.ind K L, OMA_Helpers.et K L⟩, fun K _ _ => ?_⟩
  refine ⟨OMA_Helpers.ind K _, Algebra.FormallyEtale.of_isSeparable K _, fun h => ?_⟩
  have h1 := (OMA_Helpers.et K (AlgebraicClosure K)).1 h
  have h2 : Finite (AlgebraicClosure K) := Module.finite_of_finite K
  have h3 : Infinite (AlgebraicClosure K) := IsAlgClosed.instInfinite
  exact not_finite (AlgebraicClosure K)
