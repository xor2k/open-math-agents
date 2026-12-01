import OMAStatements.S_mo_391823

open Finset OMA.S_mo_391823

private theorem det_rows_ne_zero {n : ℕ}
    (Z : Module.Basis (Nat.Partition n) ℚ (Profile n)) : (rows Z).det ≠ 0 := by
  classical
  let E := Pi.basisFun ℚ (Nat.Partition n)
  have hrows : E.toMatrix Z = (rows Z).transpose := by
    exact congrFun Module.Basis.coePiBasisFun.toMatrix_eq_transpose (rows Z)
  have hinv := Module.Basis.toMatrix_mul_toMatrix_flip E Z
  rw [hrows] at hinv
  simpa only [Matrix.det_transpose] using Matrix.det_ne_zero_of_right_inverse hinv

private theorem repr_eq_det_updateRow_div {n : ℕ}
    (Z : Module.Basis (Nat.Partition n) ℚ (Profile n)) (x : Profile n)
    (l : Nat.Partition n) :
    Z.repr x l = ((rows Z).updateRow l x).det / (rows Z).det := by
  classical
  have hexpand : (∑ i, Z.repr x i • rows Z i) = x := Z.sum_repr x
  have h : ((rows Z).updateRow l x).det = Z.repr x l * (rows Z).det := by
    simpa only [hexpand, smul_eq_mul] using
      Matrix.det_updateRow_sum (rows Z) l (fun i => Z.repr x i)
  exact (eq_div_iff (det_rows_ne_zero Z)).2 h.symm

theorem OMA.solution : type_of% @OMA.S_mo_391823.main := by
  classical
  intro m d Z f V l
  have heval (w : Profile d) :
      evaluation (skew Z f V l) w = Z.repr (replacement f V w) l := by
    calc
      evaluation (skew Z f V l) w =
          ∑ j, evaluation (V j) w * Z.repr (productProfile f (V j)) l := by
        simp only [evaluation, skew, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun t _ => ?_
        ac_rfl
      _ = Z.repr (replacement f V w) l := by
        simp only [replacement, map_sum, map_smul, Finsupp.finsetSum_apply,
          Finsupp.smul_apply, smul_eq_mul]
  have hweight (w : Profile d) :
      evaluation (skew Z f V l) w =
        ((rows Z).updateRow l (replacement f V w)).det / (rows Z).det :=
    (heval w).trans (repr_eq_det_updateRow_div Z (replacement f V w) l)
  refine ⟨det_rows_ne_zero Z, hweight, ?_, fun N => hweight (ones N)⟩
  intro t
  have hunit : evaluation (skew Z f V l) (unitWeight t) = skew Z f V l t := by
    simp [evaluation, unitWeight, mul_ite]
  exact hunit.symm.trans (hweight (unitWeight t))
