import OMAStatements.S_arxiv_2402_09813
import Mathlib

namespace H2402
open Matrix OMA.S_arxiv_2402_09813
noncomputable def hs : Fin (1+1+0) → Matrix (Fin 1) (Fin 1) ℝ := fun k _ _ => ![2, -1] k
def vel : Fin (1+1+0) → Fin 1 → ℝ := fun k _ => ![0, 1] k
lemma sum_hs : (∑ k, hs k) = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [hs, Fin.sum_univ_two]; norm_num
lemma eqA (i : Fin 1) (a b : KineticIndex (1+1+0) 1) :
    equivalentMatrix vel hs 2 i a b = !![(-4:ℝ), -6; 3, 5] a.1 b.1 := by
  have hinv : (∑ k, hs k)⁻¹ = 1 := by rw [sum_hs, inv_one]
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
  simp [equivalentMatrix, splitCoefficient, relaxation, equilibriumProjection, hinv,
    Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, vel, hs, Matrix.sub_apply,
    Matrix.one_apply, Matrix.diagonal_apply] <;> norm_num
end H2402
open OMA.S_arxiv_2402_09813 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2402_09813.main) := by
  intro h
  have := h 1 1 0 one_pos one_pos H2402.vel H2402.hs ?_ ?_ ?_ 2 one_lt_two le_rfl
  · have hk := (this.1 ?_) 1
    · have := hk.2 (fun _ => 1) (by intro e; simpa using congrFun e 0)
      simp [H2402.hs, dotProduct, Matrix.mulVec] at this; norm_num at this
    · refine ⟨(Matrix.of fun a b => (![![(2:ℝ), 3], ![3, 5]] a.1 b.1) : Matrix (KineticIndex (1+1+0) 1) (KineticIndex (1+1+0) 1) ℝ), ⟨?_, ?_⟩, ?_⟩
      · ext a b; obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
        fin_cases a1 <;> fin_cases b1 <;> rfl
      · intro x hx
        have hx' : x (0,0) ≠ 0 ∨ x (1,0) ≠ 0 := by
          by_contra hc; push Not at hc; apply hx; funext ⟨a1, a2⟩
          fin_cases a1 <;> fin_cases a2 <;> simp [hc.1, hc.2]
        simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]
        rcases hx' with h0 | h0
        · have := mul_self_pos.2 h0
          nlinarith [sq_nonneg (2 * x (0,0) + 3 * x (1,0)), sq_nonneg (x (1,0))]
        · have := mul_self_pos.2 h0
          nlinarith [sq_nonneg (2 * x (0,0) + 3 * x (1,0)), sq_nonneg (x (1,0))]
      · intro i; refine Matrix.IsSymm.ext ?_; intro a b
        rw [Matrix.mul_apply, Matrix.mul_apply]; simp only [H2402.eqA, Matrix.of_apply]
        obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
        fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        simp [Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num
  · refine ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two], ?_, ?_, ?_⟩
    · intro k; fin_cases k <;> rfl
    · intro i k; fin_cases i; fin_cases k <;> simp [H2402.vel]
    · intro j hj; exfalso; have := j.isLt; omega
  · intro k; ext i j; fin_cases i; fin_cases j; rfl
  · rw [H2402.sum_hs]; refine ⟨by simp, ?_⟩
    intro x hx
    have : x 0 ≠ 0 := by intro e; apply hx; funext i; fin_cases i; exact e
    simp [dotProduct]; positivity
