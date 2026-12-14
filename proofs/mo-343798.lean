import OMAStatements.S_mo_343798
import Mathlib

open OMA.S_mo_343798 Complex
namespace SympProof

def build (v : Fin 5 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, v 1, v 0, v 3;
    -v 1, 0, v 4, -v 0;
    -v 0, -v 4, 0, v 2;
    -v 3, v 0, -v 2, 0]

lemma mem (v : Fin 5 → ℂ) : build v ∈ stdSpace := by
  change (build v).transpose = -build v ∧ Matrix.trace (J4 * build v) = 0
  constructor
  · ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [build]
  · simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four,
      J4, build, Fin.coe_ofNat_eq_mod]

def coords (X : stdSpace) : Fin 5 → ℂ :=
  ![X.val 0 2, X.val 0 1, X.val 2 3, X.val 0 3, X.val 1 2]

lemma recover (X : stdSpace) : build (coords X) = X.val := by
  obtain ⟨hs, ht⟩ := X.property
  have skew (i j : Fin 4) : X.val j i = -X.val i j :=
    congrArg (fun M => M i j) hs
  have diag (i : Fin 4) : X.val i i = 0 := by linear_combination (skew i i) / 2
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four,
    J4, Fin.coe_ofNat_eq_mod, skew 0 2, skew 1 3] at ht
  have aux : X.val 1 3 = -X.val 0 2 := by linear_combination -ht / 2
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [build, coords, diag, skew 0 1, skew 0 2, skew 0 3, skew 1 2, skew 1 3, skew 2 3, aux]

lemma dim : Module.finrank ℂ stdSpace = 5 := by
  let e : stdSpace ≃ₗ[ℂ] (Fin 5 → ℂ) :=
    { toFun := coords
      invFun := fun v => ⟨build v, mem v⟩
      left_inv := fun X => Subtype.ext (recover X)
      right_inv := by intro v; funext i; fin_cases i <;> rfl
      map_add' := by intro X Y; funext i; fin_cases i <;> rfl
      map_smul' := by intro a X; funext i; fin_cases i <;> rfl }
  rw [e.finrank_eq]
  simp

lemma gc {z : ℂ} (h : 0 < z.re) : Gammaℂ z ≠ 0 := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos h)
    (Gammaℝ_ne_zero_of_re_pos (by simp; linarith))

lemma dc (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun s => (Gammaℂ (f s))⁻¹) :=
  differentiable_Gammaℂ_inv.comp hf

lemma stable (g : Matrix (Fin 4) (Fin 4) ℂ) (ν : ℂ) (h : isGSp4 g ν)
    (X : Matrix (Fin 4) (Fin 4) ℂ) (hx : X ∈ stdSpace) : stdAction g ν X ∈ stdSpace := by
  obtain ⟨hs, ht⟩ := hx
  unfold isGSp4 at h
  constructor
  · simp [stdAction, Matrix.transpose_mul, hs, Matrix.mul_assoc]
  · rw [stdAction, Matrix.mul_smul, Matrix.trace_smul, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h,
      Matrix.smul_mul, Matrix.trace_smul, ht, smul_zero, smul_zero]

end SympProof
open SympProof

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_343798.main := by
  have jt : J4.transpose = -J4 := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [J4, Fin.coe_ofNat_eq_mod]
  have jj : J4 * J4 = -1 := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, J4, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
  refine ⟨jt, jj, ?_, ?_, dim, stable, ?_, ?_, ?_, ?_⟩
  · rw [isGSp4, jt, neg_mul, jj, neg_neg, one_mul, one_smul]
  · intro a b n ha hb
    unfold isGSp4
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      simp [gsp4Diag, J4, Fin.coe_ofNat_eq_mod, Matrix.diagonal_mul, Matrix.mul_diagonal] <;>
      field_simp
  · intro k
    constructor
    · ext i j : 2
      fin_cases k <;> fin_cases i <;> fin_cases j <;>
        simp [stdBasisVec, Fin.coe_ofNat_eq_mod]
    · fin_cases k <;>
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four,
          J4, stdBasisVec, Fin.coe_ofNat_eq_mod]
  · intro a b n ha hb hn
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals
      ext i j : 2
      fin_cases i <;> fin_cases j <;>
        simp [stdAction, gsp4Diag, stdBasisVec, Fin.coe_ofNat_eq_mod,
          Matrix.diagonal_mul, Matrix.mul_diagonal] <;> field_simp
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals
      ext i j : 2
      fin_cases i <;> fin_cases j <;>
        simp [stdAction, Matrix.mul_apply, Fin.sum_univ_four, J4, stdBasisVec,
          Fin.coe_ofNat_eq_mod]
  · intro k l hl hk
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s
      simp only [spinLFactor, Gammaℝ_mul_Gammaℝ_add_one]
    · intro s
      simp only [stdLFactor, Gammaℝ_mul_Gammaℝ_add_one]
    · simp only [spinLFactor, mul_inv]
      apply Differentiable.mul <;> apply dc <;> fun_prop
    · simp only [stdLFactor, mul_inv]
      apply Differentiable.mul
      · exact differentiable_Gammaℝ_inv.mul (dc _ (by fun_prop))
      · apply dc
        fun_prop
    · intro s hs
      have h1 : (2 : ℝ) ≤ l := by exact_mod_cast hl
      have h2 : (l : ℝ) ≤ k := by exact_mod_cast hk
      refine ⟨mul_ne_zero (gc ?_) (gc ?_),
        mul_ne_zero (mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs) (gc ?_)) (gc ?_)⟩
      all_goals norm_num [div_re] <;> linarith
