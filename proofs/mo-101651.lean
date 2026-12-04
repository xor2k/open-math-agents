import OMAStatements.S_mo_101651

open OMA.S_mo_101651
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_101651.main := by
  classical
  intro n M b i
  dsimp only
  intro h
  let A := delete n M i
  let c : {j : Fin n // j ≠ i} → ℝ := fun j => b j.val
  change A.det ≠ 0 at h
  change (∃ x, A *ᵥ x = c ∧ ∀ j, 0 ≤ x j) ↔
    ∀ j, 0 ≤ A.det * (A.updateCol j c).det
  have hc (x : {j : Fin n // j ≠ i} → ℝ) :
      A.cramer (A *ᵥ x) = A.det • x := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hm : A *ᵥ A.cramer c = A.det • c := by
    exact Matrix.mulVec_cramer A c
  have happ (y : {j : Fin n // j ≠ i} → ℝ) (j : {j : Fin n // j ≠ i}) :
      A.cramer y j = (A.updateCol j y).det := by
    rfl
  have hs : 0 < A.det * A.det := mul_self_pos.mpr h
  have hsol : ∃ x, A *ᵥ x = c := by
    refine ⟨A.det⁻¹ • A.cramer c, ?_⟩
    rw [Matrix.mulVec_smul, hm, smul_smul, inv_mul_cancel₀ h, one_smul]
  have heq (x : {j : Fin n // j ≠ i} → ℝ) (hx : A *ᵥ x = c)
      (j : {j : Fin n // j ≠ i}) :
      (A.updateCol j c).det = A.det * x j := by
    have e := congrFun (hc x) j
    rw [hx, happ] at e
    simpa only [Pi.smul_apply, smul_eq_mul] using e
  constructor
  · rintro ⟨x, hx, hp⟩ j
    rw [heq x hx j, ← mul_assoc]
    exact mul_nonneg hs.le (hp j)
  · intro hp
    obtain ⟨x, hx⟩ := hsol
    refine ⟨x, hx, fun j => ?_⟩
    have hj := hp j
    rw [heq x hx j, ← mul_assoc] at hj
    exact nonneg_of_mul_nonneg_right hj hs
