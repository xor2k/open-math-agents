import OMAStatements.S_mo_283398
open MvPolynomial Polynomial
namespace OMA.Helper
open OMA.S_mo_283398
lemma key (r : Fin 3 → R) (F : Q) (h : cone F = MvPolynomial.X 2 ^ 2) :
    Polynomial.expand R 2 (pivot r F) = (Polynomial.X * Polynomial.C (r 2)) ^ 2 := by
  have e : (Polynomial.expand R 2).toRingHom.comp (pivot r).toRingHom =
      (MvPolynomial.aeval (fun i : Fin 3 => (Polynomial.X * Polynomial.C (r i) : R[X]))).toRingHom.comp
        cone.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [pivot, cone, MvPolynomial.algebraMap_eq]
    · intro p
      simp [pivot, cone]
      ring
  have := congrArg (fun φ => φ F) e
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [this, h]
  simp
end OMA.Helper
open OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_283398.main := by
  intro F h
  have h1 : OMA.S_mo_283398.exceptionalChart F = Polynomial.X := by
    apply Polynomial.expand_injective (n := 2) (by norm_num)
    rw [OMA.S_mo_283398.exceptionalChart, key _ F h]
    simp
  have h2 : OMA.S_mo_283398.pivot ![1, MvPolynomial.X 0, MvPolynomial.X 1] F
      = Polynomial.X * Polynomial.C (MvPolynomial.X 1 ^ 2) := by
    apply Polynomial.expand_injective (n := 2) (by norm_num)
    rw [key _ F h]
    simp
    ring
  have h3 : OMA.S_mo_283398.divisorChart F = Polynomial.C (MvPolynomial.X 0) * Polynomial.X ^ 2 := by
    rw [OMA.S_mo_283398.divisorChart, h2, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    simp
  have d1 : (OMA.S_mo_283398.exceptionalChart F).natTrailingDegree = 1 := by
    rw [h1]; simp
  have d2 : (OMA.S_mo_283398.divisorChart F).natTrailingDegree = 2 := by
    rw [h3, Polynomial.natTrailingDegree_mul_X_pow]
    · simp
    · simpa using MvPolynomial.X_ne_zero (R := ℂ) (0 : Fin 2)
  refine ⟨d2, d1, ?_⟩
  rw [d1, d2]; norm_num
