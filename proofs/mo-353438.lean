import OMAStatements.S_mo_353438
open OMA.S_mo_353438

theorem OMA.solution : type_of% @OMA.S_mo_353438.main := by
  intro a dt
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ + dt • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let F : ℝ × ℝ → ℝ × ℝ := fun z => L z + (a * dt ^ 2 / 2, a * dt)
  have hL (z : ℝ × ℝ) : L z = (z.1 + dt * z.2, z.2) := by
    apply Prod.ext <;> simp [L, smul_eq_mul]
  have htraj (z₀ : ℝ × ℝ) (t : ℝ) :
      F (trajectory a z₀ t) = trajectory a z₀ (t + dt) := by
    apply Prod.ext <;> simp [F, hL, trajectory] <;> ring
  have hmatrix (z : ℝ × ℝ) :
      column (L z) = (!![1, dt; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec (column z) := by
    funext i
    fin_cases i <;> simp [hL, column, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨F, ⟨htraj, ?_, ?_⟩, ?_⟩
  · intro z
    rw [← hmatrix]
    funext i
    fin_cases i <;> simp [F, column]
  · intro z
    have hderiv : HasFDerivAt F L z := by
      exact L.hasFDerivAt.add_const _
    refine ⟨hderiv.differentiableAt, ?_⟩
    intro δ
    rw [hderiv.fderiv]
    exact hmatrix δ
  · intro G hG
    funext z
    have hz : trajectory a z 0 = z := by simp [trajectory]
    rw [← hz]
    exact (hG.1 z 0).trans (htraj z 0).symm
