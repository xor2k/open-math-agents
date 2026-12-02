import OMAStatements.S_mo_195212

open MvPolynomial

private abbrev K := OMA.S_mo_195212.ResidueField

theorem OMA.solution : type_of% @OMA.S_mo_195212.main := by
  let f : MvPolynomial K K →ₐ[K] MvPolynomial K K :=
    aeval (fun a : K ↦ X a + C a)
  let inverse : MvPolynomial K K →ₐ[K] MvPolynomial K K :=
    aeval (fun a : K ↦ X a - C a)
  have hleft : inverse.comp f = AlgHom.id K (MvPolynomial K K) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp [f, inverse]
  have hleft' : Function.LeftInverse inverse f := fun p ↦ DFunLike.congr_fun hleft p
  refine ⟨f, hleft'.injective, ?_⟩
  intro A _ _ _ g
  rintro ⟨h, hh⟩
  -- The constant terms of the translated variables exhaust the coefficient field.
  have hg : Function.Surjective g := by
    intro a
    refine ⟨constantCoeff (h (X a)), ?_⟩
    have hcoeff := congrArg (fun p : MvPolynomial K K ↦ constantCoeff p) (hh (X a))
    simpa [f] using hcoeff
  -- A field of finite type over a finite field is finite.
  have : Algebra.FiniteType (ZMod 2) K := Algebra.FiniteType.of_surjective g hg
  have : Module.Finite (ZMod 2) K := finite_of_finite_type_of_isJacobsonRing _ _
  have : Finite K := Module.finite_of_finite (ZMod 2)
  exact not_finite K
