import OMAStatements.S_mo_104924

open OMA.S_mo_104924
open scoped Matrix Topology

private lemma H_mul_H (z : ℂ) :
    H z * H z = (z ^ 2 + 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_104924.main := by
  rintro ⟨v, E, hv, hE, hvI, hEig⟩
  have hSquare (z : ℂ) : (E z ^ 2) • v z = (z ^ 2 + 1) • v z := by
    calc
      (E z ^ 2) • v z = E z • (E z • v z) := by rw [pow_two, mul_smul]
      _ = H z *ᵥ (H z *ᵥ v z) := by rw [hEig z, Matrix.mulVec_smul, hEig z]
      _ = (z ^ 2 + 1) • v z := by
        rw [Matrix.mulVec_mulVec, H_mul_H, Matrix.smul_mulVec, Matrix.one_mulVec]
  obtain ⟨j, hj⟩ : ∃ j, v Complex.I j ≠ 0 := by
    by_contra! h
    exact hvI (funext h)
  have hCancel (z : ℂ) (hz : v z j ≠ 0) : E z ^ 2 = z ^ 2 + 1 := by
    apply mul_right_cancel₀ hz
    exact congrFun (hSquare z) j
  have hEI : E Complex.I = 0 := by
    exact eq_zero_of_pow_eq_zero (by simpa [Complex.I_sq] using hCancel Complex.I hj :
      E Complex.I ^ 2 = 0)
  have hCont : ContinuousAt (fun z => v z j) Complex.I :=
    ((differentiable_pi.mp hv j) Complex.I).continuousAt
  have hNear : (fun z => E z ^ 2) =ᶠ[𝓝 Complex.I] (fun z => z ^ 2 + 1) := by
    filter_upwards [hCont.eventually_ne hj] with z hz
    exact hCancel z hz
  have hZero : HasDerivAt (fun z => E z ^ 2) 0 Complex.I := by
    simpa [hEI] using (hE Complex.I).hasDerivAt.fun_pow 2
  have hPoly : HasDerivAt (fun z : ℂ => z ^ 2 + 1) (2 * Complex.I) Complex.I := by
    simpa using ((hasDerivAt_id Complex.I).fun_pow 2).add_const 1
  have hEq : 2 * Complex.I = 0 := hPoly.unique (hZero.congr_of_eventuallyEq hNear.symm)
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero hEq
