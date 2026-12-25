import OMAStatements.S_mo_403931
import Mathlib

namespace OMA_H_O
open OMA.S_mo_403931 Matrix

lemma energy (n : ℕ) (U : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin n → ℝ))
    (q p : ℝ → Fin n → ℝ) (hU : ∀ x, HasFDerivAt U (dotCLM (g x)) x)
    (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (-g (q t)) t) (t : ℝ) :
    U (q t) + (1 / 2 : ℝ) * ∑ i : Fin n, (p t i) ^ 2 =
      U (q 0) + (1 / 2 : ℝ) * ∑ i : Fin n, (p 0 i) ^ 2 := by
  have key : ∀ t, HasDerivAt (fun t => U (q t) + (1 / 2 : ℝ) * ∑ i : Fin n, (p t i) ^ 2) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t => U (q t)) (dotCLM (g (q t)) (p t)) t :=
      (hU (q t)).comp_hasDerivAt t (hq t)
    have h2 : HasDerivAt (fun t => ∑ i : Fin n, (p t i) ^ 2)
        (∑ i : Fin n, 2 * p t i * (-g (q t) i)) t := by
      apply HasDerivAt.fun_sum
      intro i _
      have h3 : HasDerivAt (fun t => p t i) (-g (q t) i) t := (hasDerivAt_pi.1 (hp t)) i
      have h4 := h3.pow 2
      refine HasDerivAt.congr_deriv (f := fun t => (p t i) ^ 2) h4 ?_
      simp
    have h5 := h1.add (h2.const_mul (1 / 2 : ℝ))
    refine HasDerivAt.congr_deriv (f := fun t => U (q t) + (1 / 2 : ℝ) * ∑ i : Fin n, (p t i) ^ 2) h5 ?_
    simp only [dotCLM, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    ring
  exact is_const_of_deriv_eq_zero (fun t => (key t).differentiableAt) (fun t => (key t).deriv) t 0

lemma one {n : ℕ} (g : (Fin n → ℝ) → (Fin n → ℝ)) (ε : ℝ) (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    leapfrog g ε (momFlip (leapfrog g ε x)) = momFlip x := by
  obtain ⟨q, p⟩ := x
  simp only [leapfrog, momFlip, kick, drift]
  generalize hq' : q + ε • (p - (ε / 2) • g q) = q'
  have e1 : -(p - (ε / 2) • g q - (ε / 2) • g q') - (ε / 2) • g q' = -(p - (ε / 2) • g q) := by
    abel
  have e2 : q' + ε • -(p - (ε / 2) • g q) = q := by
    rw [← hq', smul_neg]; abel
  rw [e1, e2]
  ext i
  · rfl
  · simp

lemma many {n : ℕ} (g : (Fin n → ℝ) → (Fin n → ℝ)) (ε : ℝ) (L : ℕ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    (leapfrog g ε)^[L] (momFlip ((leapfrog g ε)^[L] x)) = momFlip x := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [Function.iterate_succ_apply' _ _ x, Function.iterate_succ_apply, one, ih]

lemma kickS {n : ℕ} (h : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.transpose = H) :
    (kickMat h H).transpose * stdJ n * kickMat h H = stdJ n := by
  simp [kickMat, stdJ, fromBlocks_transpose, fromBlocks_multiply, hH]

lemma driftS (n : ℕ) (h : ℝ) :
    (driftMat n h).transpose * stdJ n * driftMat n h = stdJ n := by
  simp [driftMat, stdJ, fromBlocks_transpose, fromBlocks_multiply]

lemma mh (a b : ℝ) : Real.exp (-a) * min 1 (Real.exp (a - b)) =
    min (Real.exp (-a)) (Real.exp (-b)) := by
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, ← Real.exp_add, mul_one]
  congr 2
  ring

end OMA_H_O

open OMA.S_mo_403931 OMA_H_O Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_403931.main := by
  refine ⟨energy, ?_, ?_, ?_⟩
  · intro n g ε L qp
    show momFlip ((leapfrog g ε)^[L] (momFlip ((leapfrog g ε)^[L] qp))) = qp
    rw [many]
    simp [momFlip]
  · intro n ε H₁ H₂ h1 h2 M
    constructor
    · have e : M.transpose * stdJ n * M = (kickMat (ε / 2) H₁).transpose *
          ((driftMat n ε).transpose * ((kickMat (ε / 2) H₂).transpose * stdJ n *
            kickMat (ε / 2) H₂) * driftMat n ε) * kickMat (ε / 2) H₁ := by
        simp only [M, leapfrogMat, transpose_mul, Matrix.mul_assoc]
      rw [e, kickS _ _ h2, driftS, kickS _ _ h1]
    · simp [M, leapfrogMat, kickMat, driftMat, det_mul]
  · intro X H T hT x
    simp only [mhAccept, hT, mh]
    exact min_comm _ _
