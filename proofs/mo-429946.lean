import OMAStatements.S_mo_429946
import Mathlib.Algebra.MvPolynomial.Eval

theorem OMA.solution : type_of% @OMA.S_mo_429946.main := by
  constructor
  · intro R σ _ B _ _ I _ φ
    choose x hx using fun i : σ => Ideal.Quotient.mk_surjective (φ (MvPolynomial.X i))
    refine ⟨MvPolynomial.aeval x, MvPolynomial.algHom_ext fun i => ?_⟩
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hx i
  · intro R A B _ _ _ _ _ _ _ hA hB C _ _ I hI φ
    obtain ⟨f, hf⟩ := hA C I hI (φ.comp (IsScalarTower.toAlgHom R A B))
    letI : Algebra A C := f.toRingHom.toAlgebra
    let g : B →ₐ[A] C ⧸ I :=
      { φ.toRingHom with
        commutes' := fun a => (DFunLike.congr_fun hf a).symm }
    obtain ⟨ψ, hψ⟩ := hB C I hI g
    have hc : ∀ r : R, ψ (algebraMap R B r) = algebraMap R C r := by
      intro r
      rw [IsScalarTower.algebraMap_apply R A B, ψ.commutes]
      exact f.commutes r
    refine ⟨{ ψ.toRingHom with commutes' := hc }, ?_⟩
    exact AlgHom.ext fun b => DFunLike.congr_fun hψ b
