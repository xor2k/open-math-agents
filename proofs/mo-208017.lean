import OMAStatements.S_mo_208017
open OMA.S_mo_208017
open scoped DirectSum BigOperators

private lemma level11_monomial_component
    (φ : Fin 2 → Level11Form 2) (d : Fin 2 →₀ ℕ) (r : ℂ)
    (hd : (d.sum fun _ e => e) ≤ 2) :
    (DirectSum.component ℂ ℤ Level11Form 8)
      (MvPolynomial.aeval (fun i => DirectSum.of Level11Form 2 (φ i))
        (MvPolynomial.monomial d r)) = 0 := by
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def, map_smul]
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
  suffices h : (((DirectSum.of Level11Form 2) (φ 0)) ^ d 0 *
      ((DirectSum.of Level11Form 2) (φ 1)) ^ d 1) 8 = 0 by
    change r • (((DirectSum.of Level11Form 2) (φ 0)) ^ d 0 *
      ((DirectSum.of Level11Form 2) (φ 1)) ^ d 1) 8 = 0
    rw [h, smul_zero]
  have h0 : d 0 ≤ 2 := by omega
  have h1 : d 1 ≤ 2 := by omega
  interval_cases d 0 <;> interval_cases d 1
  all_goals try omega
  all_goals
    simp only [pow_zero, pow_one, one_mul, mul_one, pow_two, DirectSum.of_mul_of]
    first | rw [DirectSum.one_def Level11Form] | skip
    exact DirectSum.of_eq_of_ne _ _ _ (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_208017.main := by
  intro φ C P hC hP h
  have hright : (DirectSum.component ℂ ℤ Level11Form 8)
      (MvPolynomial.aeval (fun i => DirectSum.of Level11Form 2 (φ i)) P) = 0 := by
    rw [MvPolynomial.as_sum P, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro d hd
    apply level11_monomial_component
    simpa only [hP] using MvPolynomial.le_totalDegree hd
  have h8 := congrArg (DirectSum.component ℂ ℤ Level11Form 8) h
  rw [hright, pow_two, DirectSum.of_mul_of] at h8
  change (DirectSum.of Level11Form (4 + 4)
    (GradedMonoid.GMul.mul C C)) (4 + 4) = 0 at h8
  rw [DirectSum.of_eq_same] at h8
  change C.mul C = 0 at h8
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.mp hC
  apply hz
  have hzz : C z * C z = 0 := calc
    C z * C z = (C.mul C) z := (congrFun (ModularForm.coe_mul C C) z).symm
    _ = 0 := by simpa only [zero_apply] using DFunLike.congr_fun h8 z
  rw [zero_apply]
  exact mul_self_eq_zero.mp hzz
