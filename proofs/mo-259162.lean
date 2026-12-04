import OMAStatements.S_mo_259162

open OMA.S_mo_259162
open Matrix

namespace OMA.Mo259162

abbrev G := ↥(poincare 1)
abbrev S := G × ℝ

instance oddLieRingModule : LieRingModule G S where
  bracket x s := (⁅x, s.1⁆, 0)
  add_lie x y s := Prod.ext (add_lie x y s.1) (by simp)
  lie_add x s t := Prod.ext (lie_add x s.1 t.1) (by simp)
  leibniz_lie x y s := Prod.ext (leibniz_lie x y s.1) (by simp)

instance oddLieModule : LieModule ℝ G S where
  smul_lie a x s := Prod.ext (smul_lie a x s.1) (by change (0 : ℝ) = a * 0; simp)
  lie_smul a x s := Prod.ext (lie_smul a x s.1) (by change (0 : ℝ) = a * 0; simp)

def gamma : S →ₗ[ℝ] S →ₗ[ℝ] G where
  toFun s :=
    { toFun := fun t => s.2 • t.1 + t.2 • s.1
      map_add' := by
        intro t u
        change s.2 • (t.1 + u.1) + (t.2 + u.2) • s.1 = _
        simp only [smul_add, add_smul]
        abel
      map_smul' := by
        intro a t
        change s.2 • (a • t.1) + (a * t.2) • s.1 = _
        simp only [smul_add, smul_smul, RingHom.id_apply]
        rw [mul_comm s.2 a] }
  map_add' := by
    intro s t
    apply LinearMap.ext
    intro u
    change (s.2 + t.2) • u.1 + u.2 • (s.1 + t.1) =
      (s.2 • u.1 + u.2 • s.1) + (t.2 • u.1 + u.2 • t.1)
    simp only [add_smul, smul_add]
    abel
  map_smul' := by
    intro a s
    apply LinearMap.ext
    intro t
    change (a * s.2) • t.1 + t.2 • (a • s.1) = a • (s.2 • t.1 + t.2 • s.1)
    simp only [smul_add, smul_smul]
    rw [mul_comm t.2 a]

lemma gamma_apply (s t : S) : gamma s t = s.2 • t.1 + t.2 • s.1 := rfl

lemma odd_lie (x : G) (s : S) : ⁅x, s⁆ = (⁅x, s.1⁆, (0 : ℝ)) := rfl

lemma gamma_super : IsSuperExtension gamma := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t
    simp only [gamma_apply, add_comm]
  · intro x s t
    simp only [gamma_apply, odd_lie, lie_add, lie_smul, zero_smul, add_zero, add_comm]
  · intro s t u
    apply Prod.ext
    · change ⁅gamma s t, u.1⁆ + ⁅gamma t u, s.1⁆ + ⁅gamma u s, t.1⁆ = 0
      simp only [gamma_apply, add_lie, smul_lie]
      rw [← lie_skew u.1 t.1, ← lie_skew s.1 t.1, ← lie_skew s.1 u.1]
      simp only [smul_neg]
      abel
    · change (0 : ℝ) + 0 + 0 = 0
      simp

def boostMatrix : Matrix (Idx 1) (Idx 1) ℝ
  | Sum.inl (Sum.inl _), Sum.inl (Sum.inr _) => 1
  | Sum.inl (Sum.inr _), Sum.inl (Sum.inl _) => 1
  | _, _ => 0

def timeMatrix : Matrix (Idx 1) (Idx 1) ℝ
  | Sum.inl (Sum.inr _), Sum.inr _ => 1
  | _, _ => 0

def boost : G := by
  refine ⟨boostMatrix, ?_⟩
  change (∀ j, boostMatrix (Sum.inr ()) j = 0) ∧
    boostMatrix.toBlocks₁₁ ∈ skewAdjointMatricesSubmodule _
  refine ⟨fun j => ?_, ?_⟩
  · cases j <;> rfl
  · unfold skewAdjointMatricesSubmodule
    apply (mem_pairSelfAdjointMatricesSubmodule _ _ _).mpr
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.toBlocks₁₁, boostMatrix,
        LieAlgebra.Orthogonal.indefiniteDiagonal, Fintype.sum_sum_type, Matrix.diagonal_apply]

def timeShift : G := by
  refine ⟨timeMatrix, ?_⟩
  change (∀ j, timeMatrix (Sum.inr ()) j = 0) ∧
    timeMatrix.toBlocks₁₁ ∈ LieAlgebra.Orthogonal.so' (Fin 1) (Fin 1) ℝ
  refine ⟨fun j => ?_, ?_⟩
  · cases j <;> rfl
  · have h : timeMatrix.toBlocks₁₁ = 0 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> rfl
    rw [h]
    exact zero_mem _

lemma boost_time_ne : ⁅boost, timeShift⁆ ≠ 0 := by
  intro h
  have he := congrArg (fun A : G => A.val (Sum.inl (Sum.inl 0)) (Sum.inr ())) h
  change (boostMatrix * timeMatrix - timeMatrix * boostMatrix)
    (Sum.inl (Sum.inl 0)) (Sum.inr ()) = 0 at he
  norm_num [Matrix.mul_apply, Fintype.sum_sum_type, boostMatrix, timeMatrix] at he

end OMA.Mo259162

open OMA.Mo259162

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259162.main) := by
  intro h
  have he := h 1 S gamma gamma_super ((boost, 0) : S) ((0, 1) : S) ((timeShift, 0) : S)
  rw [gamma_apply] at he
  change ⁅(0 : ℝ) • (0 : G) + (1 : ℝ) • boost, ((timeShift, 0) : S)⁆ = 0 at he
  simp only [zero_smul, one_smul, zero_add, odd_lie] at he
  exact boost_time_ne (congrArg Prod.fst he)
