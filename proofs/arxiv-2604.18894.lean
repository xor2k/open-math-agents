import OMAStatements.S_arxiv_2604_18894
import Mathlib

namespace H2604
open OMA.S_arxiv_2604_18894 Matrix
lemma inv (x : ℝ) : (A x)⁻¹ = !![1, -x; 0, 1] := by
  apply Matrix.inv_eq_left_inv
  ext i j; fin_cases i <;> fin_cases j <;> simp [A]
lemma c1 (x : ℝ) : (A x)⁻¹ * As1 * A x = !![0, -2 * x - 1; 0, 2] := by
  rw [inv]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, As1] <;> ring
lemma c2 (x : ℝ) : (A x)⁻¹ * As2 * A x = !![1 - x, 1 - x ^ 2; 1, 1 + x] := by
  rw [inv]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, As2] <;> ring
lemma feas (x : ℝ) : Feasible x ↔ x ∈ Set.Icc (-1 : ℝ) (-1 / 2) := by
  unfold Feasible; rw [c1, c2]
  constructor
  · rintro ⟨h1, h2⟩
    have a := h1 0 1; have b := h2 0 0; have c := h2 1 1; have d := h2 0 1
    simp at a b c d
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> fin_cases i <;> fin_cases j <;> simp <;> first | nlinarith | (rw [abs_le]; constructor <;> linarith)
lemma fx (x : ℝ) : f x = 4 + 2 * x + 2 * x ^ 2 := by
  simp [f, A, G, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]; ring
end H2604
open OMA.S_arxiv_2604_18894 H2604 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_18894.main := by
  refine ⟨fun x => ⟨c1 x, c2 x⟩, feas, fx, ?_, ?_, ⟨by rw [c1]; norm_num, by rw [c2]; norm_num⟩, ?_⟩
  · refine ⟨(feas _).2 (by norm_num), fun x hx => ?_⟩
    rw [feas] at hx; obtain ⟨h1, h2⟩ := hx
    rw [fx, fx]; constructor
    · nlinarith
    · intro h; nlinarith
  · refine ⟨(feas _).2 (by norm_num), fun x hx => ?_⟩
    rw [feas] at hx; obtain ⟨h1, h2⟩ := hx
    rw [fx, fx]; constructor
    · nlinarith [sq_nonneg (x + 1/2)]
    · intro h; nlinarith [sq_nonneg (x + 1/2)]
  · intro x
    rw [Matrix.isDiag_iff_diagonal_diag]
    constructor
    · intro h
      have := congrFun (congrFun h 0) 1
      simp [A, G, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_two] at this; linarith
    · rintro rfl; ext i j; fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
