import OMAStatements.S_mo_143399
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_143399.main := by
  intro K _ h2 a b t α ha hb hα
  let I : Matrix (Fin 2) (Fin 2) K := !![0, a; 1, 0]
  let J : Matrix (Fin 2) (Fin 2) K := !![α, -(a * t); t, -α]
  let B : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) a 0 b :=
    { i := I
      j := J
      k := I * J
      i_mul_i := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [I, Matrix.mul_apply, Fin.sum_univ_two]
      j_mul_j := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;>
          first | ring1 | linear_combination hα
      i_mul_j := rfl
      j_mul_i := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [I, J, Matrix.mul_apply, Fin.sum_univ_two] <;>
          ring1 }
  let φ := QuaternionAlgebra.lift B
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have hq' : B.lift q = 0 := hq
    simp only [QuaternionAlgebra.Basis.lift, B, I, J] at hq'
    have e00 := congrFun (congrFun hq' 0) 0
    have e01 := congrFun (congrFun hq' 0) 1
    have e10 := congrFun (congrFun hq' 1) 0
    have e11 := congrFun (congrFun hq' 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one] at e00 e01 e10 e11
    have hr : q.re = 0 := by
      have : 2 * q.re = 0 := by linear_combination e00 + e11
      simpa [h2] using this
    have hp : q.imI = 0 := by
      have : (2 * a) * q.imI = 0 := by linear_combination a * e10 + e01
      simpa [h2, ha] using this
    have h3 : q.imJ * q.imJ * 0 = 0 := by ring
    have hs : q.imJ = 0 := by
      have : b * q.imJ = 0 := by
        rw [hr] at e00; rw [hp] at e10
        linear_combination α * e00 - a * t * e10 - q.imJ * hα
      simpa [hb] using this
    have hw : q.imK = 0 := by
      have : b * q.imK = 0 := by
        rw [hr] at e00; rw [hp] at e10
        linear_combination α * e10 - t * e00 - q.imK * hα
      simpa [hb] using this
    exact QuaternionAlgebra.ext hr hp hs hw
  have hsurj : Function.Surjective φ := by
    have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := φ.toLinearMap) (by
        rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]; simp))
    exact this.1 hinj
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩
