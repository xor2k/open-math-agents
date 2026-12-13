import OMAStatements.S_mo_404634
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.LinearCombination

open Matrix

namespace Householder

variable {n : ℕ}

private lemma reflectVec (u : Fin n → ℝ) (hu : u ≠ 0) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Qᵀ * Q = 1 ∧ Q.det = -1 ∧
      ∀ x, Q *ᵥ x = x - ((2 / (u ⬝ᵥ u)) * (u ⬝ᵥ x)) • u := by
  let c := 2 / (u ⬝ᵥ u)
  have hc : c * (u ⬝ᵥ u) = 2 := div_mul_cancel₀ _ (mt dotProduct_self_eq_zero.mp hu)
  let A := c • vecMulVec u u
  have ha : Aᵀ = A := by simp [A, transpose_smul, transpose_vecMulVec]
  have hsq : A * A = A + A := by
    unfold A
    rw [smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul c (u ⬝ᵥ u),
      hc, two_smul, smul_add]
  refine ⟨1 - A, ?_, ?_, ?_⟩
  · rw [transpose_sub, transpose_one, ha, sub_mul, mul_sub A, mul_one, one_mul, hsq]
    abel
  · unfold A
    rw [← smul_vecMulVec, vecMulVec_eq (ι := Unit), det_one_sub_mul_comm, det_unique]
    simp [Matrix.mul_apply]
    change 1 - c * (u ⬝ᵥ u) = -1
    rw [hc]
    norm_num
  · intro x
    rw [sub_mulVec, one_mulVec]
    unfold A
    rw [smul_mulVec, vecMulVec_mulVec]
    ext i
    simp [c, mul_assoc, mul_comm]

end Householder

theorem OMA.solution : type_of% @OMA.S_mo_404634.main := by
  intro n hn
  constructor
  · intro Q v hQ
    simp only [sq]
    change (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]
  intro v hv
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let e : Fin n → ℝ := Pi.single i 1
  let f : Fin n → ℝ := Pi.single j 1
  change ∃ Q : Matrix (Fin n) (Fin n) ℝ, Qᵀ * Q = 1 ∧ Q.det = 1 ∧ Q *ᵥ e = v
  by_cases he : e = v
  · exact ⟨1, by simp, by simp, by simpa using he⟩
  have hf : f ≠ 0 := by
    intro h
    simpa [f] using congrFun h j
  obtain ⟨A, ha, da, ma⟩ := Householder.reflectVec f hf
  obtain ⟨B, hb, db, mb⟩ := Householder.reflectVec (e - v) (sub_ne_zero.mpr he)
  have hfe : f ⬝ᵥ e = 0 := by
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    simp [e, f, dotProduct_single, hij, Ne.symm hij]
  have hae : A *ᵥ e = e := by simp [ma, hfe]
  have hee : e ⬝ᵥ e = 1 := by simp [e, dotProduct_single]
  have hvv : v ⬝ᵥ v = 1 := by simpa [dotProduct, sq] using hv
  have hd : (e - v) ⬝ᵥ (e - v) ≠ 0 :=
    mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr he)
  have hc : 2 / ((e - v) ⬝ᵥ (e - v)) * ((e - v) ⬝ᵥ e) = 1 := by
    rw [div_mul_eq_mul_div, div_eq_iff hd, sub_dotProduct, sub_dotProduct,
      dotProduct_sub, dotProduct_sub, hee, hvv, dotProduct_comm v e]
    ring
  refine ⟨B * A, ?_, ?_, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, hb, one_mul, ha]
  · rw [det_mul, da, db, neg_mul_neg, one_mul]
  · rw [← mulVec_mulVec, hae, mb, hc, one_smul, sub_sub_cancel]
