import OMAStatements.S_mo_114697
import Mathlib.LinearAlgebra.Determinant

open scoped BigOperators Matrix

namespace OMA.Mo114697

private theorem alternating_rows {ι V : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V]
    (u : AlternatingMap ℝ V ℝ ι) (w : ι → V) (M : Matrix ι ι ℝ) :
    u (fun i => ∑ j, M i j • w j) = M.det * u w := by
  let e := Pi.basisFun ℝ ι
  let L : (ι → ℝ) →ₗ[ℝ] V := e.constr ℝ w
  let f := u.compLinearMap L
  have hw : (fun i => L (e i)) = w := funext (e.constr_basis ℝ w)
  have hL : (fun i => L (M i)) = fun i => ∑ j, M i j • w j := by
    funext i
    simp [L, e, Module.Basis.constr_apply, Pi.basisFun_repr]
  have hM : e.toMatrix (fun i => M i) = Mᵀ := by
    ext i j
    simp [e, Module.Basis.toMatrix_apply, Pi.basisFun_repr, Matrix.transpose_apply]
  have hf := congrArg (fun g : AlternatingMap ℝ (ι → ℝ) ℝ ι => g (fun i => M i))
    (f.eq_smul_basis_det e)
  simpa [f, AlternatingMap.compLinearMap_apply, Function.comp_def, hL, hw,
    Module.Basis.det_apply, hM, Matrix.det_transpose, mul_comm] using hf

end OMA.Mo114697

theorem OMA.solution : type_of% @OMA.S_mo_114697.main := by
  classical
  intro V _ _ k m u H v b b' C A hH hb hA
  let M : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
    Matrix.fromBlocks 1 0 C A
  have hM : M.det = A.det := by
    simp [M, Matrix.det_fromBlocks_zero₁₂]
  have hrows : (fun i => ∑ j, M i j • Sum.elim v b j) = Sum.elim v b' := by
    funext i
    cases i with
    | inl i =>
      simp [M, Fintype.sum_sum_type, Matrix.one_apply]
    | inr i =>
      simpa [M, Fintype.sum_sum_type] using (hb i).symm
  have hu : u (Sum.elim v b') = A.det * u (Sum.elim v b) := by
    simpa only [hrows, hM] using OMA.Mo114697.alternating_rows u (Sum.elim v b) M
  let G : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => H (b i) (b j)
  let G' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => H (b' i) (b' j)
  have hleft (i : Fin m) (x : V) :
      H (b' i) x = ∑ s, A i s * H (b s) x := by
    rw [hb]
    simp [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, (hH _ _).1]
  have hright (x : V) (j : Fin m) :
      H x (b' j) = ∑ t, A j t * H x (b t) := by
    rw [hb]
    simp [map_add, map_sum, map_smul, smul_eq_mul, (hH _ _).2]
  have hG : G' = A * (G * Aᵀ) := by
    ext i j
    simp only [G', G, Matrix.of_apply, hleft, hright, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.mul_sum]
    congr 1
    funext s
    congr 1
    funext t
    ring
  have hdet : G'.det = (A.det * A.det) * G.det := by
    rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hsqrt : Real.sqrt |G'.det| = |A.det| * Real.sqrt |G.det| := by
    rw [hdet, abs_mul, abs_of_nonneg (mul_self_nonneg A.det),
      Real.sqrt_mul (mul_self_nonneg A.det), Real.sqrt_mul_self_eq_abs]
  change |u (Sum.elim v b')| / Real.sqrt |G'.det| =
    |u (Sum.elim v b)| / Real.sqrt |G.det|
  rw [hu, abs_mul, hsqrt]
  exact mul_div_mul_left _ _ (mt abs_eq_zero.mp hA)
