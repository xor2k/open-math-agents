import OMAStatements.S_mo_99150
import Mathlib

private lemma adjoin_polynomial_equiv {f : Polynomial ℚ} (hf : f ≠ Polynomial.C (f.coeff 0)) :
    Nonempty (Polynomial ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ {f}) := by
  have hinj : Function.Injective (Polynomial.aeval (R := ℚ) f) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hcomp : p.comp f = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.comp] using hp
    exact (Polynomial.comp_eq_zero_iff.mp hcomp).resolve_right (fun h => hf h.2)
  refine ⟨(AlgEquiv.ofInjective (Polynomial.aeval (R := ℚ) f) hinj).trans ?_⟩
  exact Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval ℚ f).symm

theorem OMA.solution : type_of% @OMA.S_mo_99150.main := by
  intro f g hf hg
  obtain ⟨ef⟩ := adjoin_polynomial_equiv hf
  obtain ⟨eg⟩ := adjoin_polynomial_equiv hg
  exact ⟨ef.symm.trans eg⟩
