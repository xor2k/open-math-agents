import OMAStatements.S_mo_401171

open OMA.S_mo_401171

theorem OMA.solution : type_of% @OMA.S_mo_401171.main := by
  intro A inst n
  have one (v : Fin n → A) : matAct (1 : Matrix (Fin n) (Fin n) ℤ) v = v := by
    funext i
    simp [matAct, Matrix.one_apply, ite_pow, apply_ite]
  have powers (a : A) (f : Fin n → ℤ) (s : Finset (Fin n)) :
      a ^ (∑ j ∈ s, f j) = ∏ j ∈ s, a ^ f j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zpow_add, ih]
  have comp (M N : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → A) :
      matAct (M * N) v = matAct M (matAct N v) := by
    funext i
    simp only [matAct, Matrix.mul_apply, powers, ← Finset.prod_zpow, ← zpow_mul]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun j _ =>
      Finset.prod_congr rfl fun k _ => by rw [mul_comm]
  refine ⟨one, comp, ?_, ?_, ?_⟩
  · intro M v w
    funext i
    simp only [matAct, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
  · have left (M : Matrix.SpecialLinearGroup (Fin n) ℤ) :
        Function.LeftInverse (matAct (A := A) (M⁻¹).1) (matAct M.1) := by
      intro v
      rw [← comp]
      change matAct (M⁻¹ * M).1 v = v
      rw [inv_mul_cancel]
      exact one v
    intro M
    refine ⟨(left M).injective, ?_⟩
    have right := left M⁻¹
    rw [inv_inv] at right
    exact right.surjective
  · intro B M v hv i
    exact B.prod_mem fun j _ => B.zpow_mem (hv j) _
