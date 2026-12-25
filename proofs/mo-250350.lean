import OMAStatements.S_mo_250350
import Mathlib

open OMA.S_mo_250350

theorem OMA.solution : type_of% @OMA.S_mo_250350.main := by
  let Q : Matrix (Fin 4) (Fin 4) ℤ :=
    ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]]
  change ((1 - 1 + 2 - 0 + 0 : ℤ) + (1 - 1 + 2 - 0 + 0) - (1 - 3 + 3 - 1 + 0) = 4) ∧
    ((1 - 1 + 0 - 1 + 1 : ℤ) + 2 * ((1 - 0 + 2 - 0 + 1) - 2) = 4) ∧
    ((1 - 1 + 4 - 1 + 1 : ℤ) = 4) ∧
    Nonempty (((Fin 2 → ℤ) × (Fin 2 → ℤ)) ≃+ (Fin 4 → ℤ)) ∧
    (Q.transpose = Q ∧ Q * Q = 1 ∧ Q.det = 1) ∧
    (∀ v : Fin 4 → ℤ, Even (v ⬝ᵥ Q.mulVec v)) ∧
    (∀ a b : ℝ, (a, b) ≠ (0, 0) →
      0 < (let u : Fin 4 → ℝ := ![a, a, b, b]; (2 : ℝ) * (u 0 * u 1 + u 2 * u 3)) ∧
      (let w : Fin 4 → ℝ := ![a, -a, b, -b]; (2 : ℝ) * (w 0 * w 1 + w 2 * w 3) < 0)) ∧
    (∀ (a₀ a₁ a₂ a₃ : ℤ),
      (let x : Fin 4 → ℤ := ![a₀, 0, a₂, 0]; x ⬝ᵥ Q.mulVec x = 0) ∧
      (let y : Fin 4 → ℤ := ![0, a₁, 0, a₃]; y ⬝ᵥ Q.mulVec y = 0) ∧
      (Q 0 1 = 1 ∧ Q 2 3 = 1 ∧ Q 0 2 = 0 ∧ Q 0 3 = 0 ∧ Q 1 2 = 0 ∧ Q 1 3 = 0) ∧
      ((![a₀, a₁, 0, 0] : Fin 4 → ℤ) ⬝ᵥ Q.mulVec ![0, 0, a₂, a₃] = 0))
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2) H_2 direct sum splitting (Z^2 x Z^2) ~=+ Z^4
    refine ⟨{
      toFun := fun p => ![p.1 0, p.2 0, p.1 1, p.2 1]
      invFun := fun v => (![v 0, v 2], ![v 1, v 3])
      left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)
      right_inv := fun v => funext fun i => by fin_cases i <;> rfl
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => funext fun i => by fin_cases i <;> rfl
    }⟩
  · -- (3a) Q symmetric, involutive, det = 1
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · ext i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_four]; simp [Q])
    · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp [Q, Matrix.det_fin_three]
      decide
  · -- (3b) Even lattice
    intro v
    refine ⟨v 0 * v 1 + v 2 * v 3, ?_⟩
    simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  · -- (4) Zero signature: positive 2-plane and negative 2-plane
    intro a b hab
    have hsq : 0 < a ^ 2 + b ^ 2 := by
      by_contra h
      push Not at h
      have ha : a = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg a, sq_nonneg b])
      have hb : b = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg a, sq_nonneg b])
      exact hab (Prod.ext ha hb)
    constructor <;> simp <;> nlinarith
  · -- (5) Lagrangian halves and orthogonal dual pairs
    intro a₀ a₁ a₂ a₃
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
