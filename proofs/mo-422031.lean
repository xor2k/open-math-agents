import OMAStatements.S_mo_422031
import Mathlib

-- Proof against a statement another account has sent (pull request 132437); not merged yet.
-- S(F_2) is trivial, so [[1,1],[0,1]] centralizes it; but it does not commute with
-- diag(w, w⁻¹) for a primitive cube root of unity w in the algebraic closure of F_2.

open OMA.S_mo_422031

def OMA422031.g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
  ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two_of]; decide⟩

theorem OMA.solution : type_of% @OMA.S_mo_422031.main := by
  intro hEq
  have hin : OMA422031.g0 ∈ {g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) |
      ∀ s ∈ Sk, g * s = s * g} := by
    intro s hs
    obtain ⟨t, ht⟩ := hs
    have ht1 : t = 1 := by
      rcases (show ∀ u : ZMod 2, u = 0 ∨ u = 1 by decide) (t : ZMod 2) with h | h
      · exact absurd h t.ne_zero
      · exact Units.ext (by rw [h]; rfl)
    have hs1 : s = 1 := by
      apply Subtype.ext
      rw [ht, ht1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diag]
    rw [hs1, mul_one, one_mul]
  rw [← hEq] at hin
  -- a root of X^2 + X + 1 in the algebraic closure
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (1 : K)).degree ≠ 0 := by
    have : (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (1 : K)).degree = 2 := by
      compute_degree!
    rw [this]
    decide
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root _ hdeg
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hw
  have h2 : (2 : K) = 0 := by
    have e : (algebraMap (ZMod 2) K) 2 = 2 := map_ofNat _ 2
    rw [← e]
    have : (2 : ZMod 2) = 0 := by decide
    rw [this, map_zero]
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    simp at hw
  have hc := congrFun (congrFun (hin (Units.mk0 w hw0)) 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, diag, OMA422031.g0] at hc
  -- hc : w⁻¹ = w
  have hsq : w * w = 1 := by
    have := congrArg (fun x => w * x) hc
    rw [mul_inv_cancel₀ hw0] at this
    exact this.symm
  have : w = 0 := by linear_combination hw - hsq - h2
  exact hw0 this
