import OMAStatements.S_mo_256596
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.Ring

open OMA.S_mo_256596
open scoped Kronecker InnerProductSpace

namespace TensorProof

private lemma splitMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    leibnizMatrix A B =
      A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) +
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ B := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [leibnizMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply]

private lemma skewInner {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ)
    (h : ∀ i j, star (A j i) = -A i j) (u v : ι → ℂ) :
    stdInner (A.mulVec u) v + stdInner u (A.mulVec v) = 0 := by
  simp only [stdInner, Matrix.mulVec, dotProduct, star_sum, star_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [h]
  ring

end TensorProof

open TensorProof

theorem OMA.solution : type_of% @OMA.S_mo_256596.main := by
  constructor
  · intro g _ _ m n V W hV hW sV sW
    constructor
    · intro x y
      rw [hV, hW]
      simp only [splitMatrix, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
        one_mul, mul_one]
      ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply]
      ring
    · intro x u v
      apply skewInner
      intro p q
      simp only [leibnizMatrix, star_add, apply_ite star, star_zero, sV, sW]
      by_cases hi : p.1 = q.1 <;> by_cases hj : p.2 = q.2 <;>
        simp [hi, hj, show q.1 = p.1 ↔ p.1 = q.1 from eq_comm,
          show q.2 = p.2 ↔ p.2 = q.2 from eq_comm, add_comm]
  · intro g _ _ V _ _ _ ρ h U hU
    refine ⟨?_, U.inf_orthogonal_eq_bot, U.sup_orthogonal_of_hasOrthogonalProjection⟩
    intro x v hv
    apply (U.mem_orthogonal _).mpr
    intro u hu
    have e := h x u v
    rw [(U.mem_orthogonal v).mp hv _ (hU x u hu), zero_add] at e
    exact e
