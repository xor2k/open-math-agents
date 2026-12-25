import OMAStatements.S_mo_334799

open OMA.S_mo_334799

namespace OMA.P_mo_334799

noncomputable def E (I : Type) :
    TensorAlgebra ℂ (I →₀ ℂ) ≃ₐ[ℂ] MonoidAlgebra ℂ (FreeMonoid I) :=
  (TensorAlgebra.equivFreeAlgebra (Finsupp.basisSingleOne : Module.Basis I ℂ (I →₀ ℂ))).trans
    FreeAlgebra.equivMonoidAlgebraFreeMonoid

theorem E_ι (I : Type) (i : I) :
    E I (TensorAlgebra.ι ℂ (Finsupp.single i (1 : ℂ))) =
      MonoidAlgebra.of ℂ (FreeMonoid I) (FreeMonoid.of i) := by
  have hb : (Finsupp.single i 1 : I →₀ ℂ) =
      (Finsupp.basisSingleOne : Module.Basis I ℂ (I →₀ ℂ)) i := by simp
  rw [E, AlgEquiv.trans_apply, hb, TensorAlgebra.equivFreeAlgebra_ι_apply]
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]

theorem noncomm (I : Type) (i j : I) (hij : i ≠ j) :
    TensorAlgebra.ι ℂ (Finsupp.single i (1 : ℂ)) * TensorAlgebra.ι ℂ (Finsupp.single j (1 : ℂ)) ≠
      TensorAlgebra.ι ℂ (Finsupp.single j (1 : ℂ)) * TensorAlgebra.ι ℂ (Finsupp.single i (1 : ℂ)) := by
  intro h
  have h2 := congrArg (E I) h
  rw [map_mul, map_mul, E_ι, E_ι, ← map_mul, ← map_mul] at h2
  have h3 := MonoidAlgebra.of_injective h2
  have h4 := congrArg FreeMonoid.toList h3
  simp [FreeMonoid.toList_mul, FreeMonoid.toList_of] at h4
  exact hij h4.1

end OMA.P_mo_334799

open OMA.P_mo_334799 in
theorem OMA.solution : type_of% @OMA.S_mo_334799.main := by
  intro I
  refine ⟨⟨E I⟩, ?_, ?_⟩
  · let f : TensorAlgebra ℂ (I →₀ ℂ) →ₐ[ℂ] MvPolynomial I ℂ :=
      TensorAlgebra.lift ℂ (Finsupp.linearCombination ℂ (fun i => MvPolynomial.X i))
    refine ⟨f, ?_⟩
    rw [← AlgHom.range_eq_top, eq_top_iff, ← MvPolynomial.adjoin_range_X]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨TensorAlgebra.ι ℂ (Finsupp.single i (1 : ℂ)), by simp [f]⟩
  · rintro i j hij ⟨f, hf⟩
    apply noncomm I i j hij
    apply hf
    rw [map_mul, map_mul, mul_comm]
