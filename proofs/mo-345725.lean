import OMAStatements.S_mo_345725
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345725.main := by
  refine ⟨inferInstance, ⟨AlgHom.id ℚ ℝ⟩, ?_⟩
  intro B _ _ _ hB ⟨f⟩
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hB
  have : Countable (MvPolynomial (Fin n) ℚ) := by
    change Countable (AddMonoidAlgebra ℚ (Fin n →₀ ℕ))
    exact Function.Injective.countable AddMonoidAlgebra.coeff_injective
  have : Countable B := Function.Surjective.countable hg
  exact (not_countable_iff.mpr (inferInstance : Uncountable ℝ))
    (Function.Injective.countable f.injective)
