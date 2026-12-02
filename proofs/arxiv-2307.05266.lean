import OMAStatements.S_arxiv_2307_05266
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_05266.main := by
  intro P V Q _ _ _ _ B C wall hBC p u e hp he hL hB
  set D : Matrix V V ℝ := diagonal wall
  have sq : ∀ {X : Type} [Fintype X] (A : Matrix X V ℝ) (x : V → ℝ),
      x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    intro X _ A x
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hCB : C * Bᵀ = 0 := by
    have := congrArg transpose hBC
    simpa [transpose_mul] using this
  have energy : u ⬝ᵥ (OMA.S_arxiv_2307_05266.velocityLaplacian B C wall *ᵥ u)
      = (B *ᵥ u) ⬝ᵥ (B *ᵥ u) + (C *ᵥ u) ⬝ᵥ (C *ᵥ u) + (D *ᵥ u) ⬝ᵥ (D *ᵥ u) := by
    simp only [OMA.S_arxiv_2307_05266.velocityLaplacian, add_mulVec, dotProduct_add, sq]
    rfl
  have rhs : u ⬝ᵥ (Bᵀ *ᵥ p) = e * (p ⬝ᵥ p) := by
    rw [dotProduct_mulVec, vecMul_transpose, hB, smul_dotProduct, smul_eq_mul]
  rw [hL, rhs, hB, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at energy
  have hpp : p ⬝ᵥ p ≠ 0 := by
    intro h; exact hp (dotProduct_self_eq_zero.mp h)
  have c0 := dotProduct_self_star_nonneg (C *ᵥ u)
  have d0 := dotProduct_self_star_nonneg (D *ᵥ u)
  simp only [star_trivial] at c0 d0
  constructor
  · intro h1
    subst h1
    have : (D *ᵥ u) ⬝ᵥ (D *ᵥ u) = 0 := by nlinarith
    exact dotProduct_self_eq_zero.mp this
  · intro hD
    have hL' := hL
    simp only [OMA.S_arxiv_2307_05266.velocityLaplacian, add_mulVec, ← mulVec_mulVec] at hL'
    rw [show Dᵀ *ᵥ (D *ᵥ u) = 0 by rw [hD, mulVec_zero], add_zero] at hL'
    have h2 := congrArg (fun x => C *ᵥ x) hL'
    simp only [mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, hCB, Matrix.zero_mul, Matrix.zero_mulVec, zero_add] at h2
    have h3 : (Cᵀ *ᵥ (C *ᵥ u)) ⬝ᵥ (Cᵀ *ᵥ (C *ᵥ u)) = 0 := by
      rw [dotProduct_mulVec, vecMul_transpose]
      simp only [mulVec_mulVec, ← Matrix.mul_assoc, h2, zero_dotProduct]
    have h4 := dotProduct_self_eq_zero.mp h3
    have h5 : (C *ᵥ u) ⬝ᵥ (C *ᵥ u) = 0 := by
      rw [← sq, ← mulVec_mulVec, h4, dotProduct_zero]
    rw [hD, h5] at energy
    rw [dotProduct_zero] at energy
    have : e * (p ⬝ᵥ p) * (1 - e) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h he
      · exact absurd h hpp
    · linarith
