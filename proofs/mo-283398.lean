import OMAStatements.S_mo_283398
open OMA.S_mo_283398
open MvPolynomial Polynomial

lemma pivot_from_cone (r : Fin 3 → R) (F : Q)
    (h : cone F = MvPolynomial.X 2 ^ 2) :
    pivot r F = Polynomial.X * Polynomial.C (r 2 ^ 2) := by
  let e : R[X] →ₐ[ℂ] R[X] := (Polynomial.expand R 2).restrictScalars ℂ
  let g : A →ₐ[ℂ] R[X] :=
    MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (r i))
  have hcomp : e.comp (pivot r) = g.comp cone := by
    apply MvPolynomial.algHom_ext
    intro p
    simp [e, g, pivot, cone, Polynomial.expand_X]
    ring
  have he : Function.Injective e := by
    exact Polynomial.expand_injective (by decide)
  apply he
  change (e.comp (pivot r)) F = _
  rw [hcomp]
  change g (cone F) = _
  rw [h]
  simp [e, g, Polynomial.expand_X, mul_pow]
  exact mul_comm _ _

theorem OMA.solution : type_of% @OMA.S_mo_283398.main := by
  intro F h
  have he : exceptionalChart F = (Polynomial.X : R[X]) := by
    simpa [exceptionalChart] using
      pivot_from_cone (![MvPolynomial.X 0, MvPolynomial.X 1, 1]) F h
  have hd : divisorChart F =
      Polynomial.C (MvPolynomial.X 0 : R) * (Polynomial.X : R[X]) ^ 2 := by
    unfold divisorChart
    rw [pivot_from_cone _ F h]
    simp
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_C]
    simp
  rw [he, hd]
  have hc : (MvPolynomial.X 0 : R) ≠ 0 := MvPolynomial.X_ne_zero _
  simp [Polynomial.natTrailingDegree_mul, hc]
