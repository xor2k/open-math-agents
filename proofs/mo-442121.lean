import OMAStatements.S_mo_442121
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442121.main := by
  intro K _ A _ _ _ _
  haveI : IsArtinianRing A := IsArtinianRing.of_finite K A
  letI : ∀ I : MaximalSpectrum A, Field (A ⧸ I.asIdeal) := fun I =>
    @Ideal.Quotient.field _ _ I.asIdeal I.isMaximal
  haveI : Finite (MaximalSpectrum A) := inferInstance
  let F : (A ≃ₐ[K] A) → ∀ I : MaximalSpectrum A, (A →ₐ[K] A ⧸ I.asIdeal) :=
    fun σ I => (Ideal.Quotient.mkₐ K I.asIdeal).comp σ.toAlgHom
  refine Finite.of_injective F ?_
  intro σ τ h
  ext x
  apply (IsArtinianRing.equivPi A).injective
  funext I
  have := congrArg (fun f => f I x) h
  simpa [F] using this
