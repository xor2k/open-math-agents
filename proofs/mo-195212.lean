import OMAStatements.S_mo_195212
import Mathlib
namespace H195212
open MvPolynomial
abbrev K := OMA.S_mo_195212.ResidueField

noncomputable def f : MvPolynomial K K →ₐ[K] MvPolynomial K K := aeval (fun i => X i + C i)
noncomputable def fi : MvPolynomial K K →ₐ[K] MvPolynomial K K := aeval (fun i => X i - C i)

theorem left : Function.LeftInverse fi f := by
  intro p
  have : fi.comp f = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [f, fi]
  exact congrArg (fun φ : MvPolynomial K K →ₐ[K] MvPolynomial K K => φ p) this

end H195212

theorem OMA.solution : type_of% @OMA.S_mo_195212.main := by
  refine ⟨H195212.f, H195212.left.injective, ?_⟩
  intro A _ _ _ g ⟨h, hh⟩
  have hs : Function.Surjective g := by
    intro i
    refine ⟨MvPolynomial.coeff 0 (h (MvPolynomial.X i)), ?_⟩
    have := congrArg (MvPolynomial.coeff 0) (hh (MvPolynomial.X i))
    simp [H195212.f, MvPolynomial.coeff_map] at this
    simpa using this
  haveI : Algebra.FiniteType (ZMod 2) H195212.K := Algebra.FiniteType.of_surjective g hs
  haveI : Module.Finite (ZMod 2) H195212.K := Algebra.IsIntegral.finite
  haveI : Finite H195212.K := Module.finite_of_finite (ZMod 2)
  exact not_finite H195212.K
