import OMAStatements.S_mo_291030

open MvPolynomial OMA.S_mo_291030
open scoped BigOperators

private theorem eval_normForm {d n p : ℕ} (hp : Even p)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (x : Fin d → ℝ) :
    eval x (normForm p A) = ∑ i : Fin n, |A x i| ^ p := by
  have hAx : ∀ i : Fin n, A x i = ∑ j : Fin d, A (Pi.single j 1) i * x j := by
    intro i
    have h := congrArg (fun y : Fin d → ℝ => A y i) (pi_eq_sum_univ' x)
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      using h
  simp only [normForm, map_sum, map_pow, map_mul, eval_C, eval_X]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hAx i, ← abs_pow, abs_of_nonneg (hp.pow_nonneg _)]

theorem OMA.solution : type_of% @OMA.S_mo_291030.main := by
  intro d n p _ hp A B hA hB
  let a := LinearEquiv.ofInjective A hA
  let b := LinearEquiv.ofInjective B hB
  constructor
  · rintro ⟨e, he⟩
    refine ⟨(a.trans e).trans b.symm, MvPolynomial.funext fun x => ?_⟩
    rw [eval_normForm hp, eval_normForm hp]
    simpa [a, b] using (he (a x)).symm
  · rintro ⟨T, hT⟩
    refine ⟨(a.symm.trans T).trans b, ?_⟩
    intro x
    obtain ⟨y, rfl⟩ := a.surjective x
    have hy := congrArg (eval y) hT
    rw [eval_normForm hp, eval_normForm hp] at hy
    simpa [a, b] using hy.symm
