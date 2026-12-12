import OMAStatements.S_mo_461746
import Mathlib

open OMA.S_mo_461746 Matrix Complex

private lemma recoverFirst {n : ℕ} (p : su n × su n) :
    (1 / 2 : ℂ) • ((complexify n p).1 - (complexify n p).1ᴴ) = p.1.1 := by
  simp only [complexify, conjTranspose_add, conjTranspose_smul, p.1.2.1, p.2.2.1,
    Complex.star_def, conj_I, neg_smul, smul_neg, neg_neg]
  rw [add_sub_add_right_eq_sub, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_461746.main := by
  intro n
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro A B
    unfold lieBracket
    constructor
    · rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, A.2.1, B.2.1,
        neg_mul_neg, neg_mul_neg, neg_sub]
    · rw [trace_sub, trace_mul_comm, sub_self]
  · intro p q h
    have ha : p.1.1 = q.1.1 := by
      rw [← recoverFirst p, h, recoverFirst q]
    have he := congrArg Subtype.val h
    change p.1.1 + I • p.2.1 = q.1.1 + I • q.2.1 at he
    rw [ha] at he
    exact Prod.ext (Subtype.ext ha)
      (Subtype.ext ((smul_right_inj I_ne_zero).mp (add_left_cancel he)))
  · intro M
    let A : su n := ⟨(1 / 2 : ℂ) • (M.1 - M.1ᴴ), by
      constructor
      · rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
          ← neg_sub M.1 M.1ᴴ, smul_neg]
        simp
      · simp [trace_smul, trace_sub, trace_conjTranspose, M.2]⟩
    let B : su n := ⟨(-(I / 2)) • (M.1 + M.1ᴴ), by
      constructor
      · rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
          add_comm M.1ᴴ]
        simp [neg_div, add_comm]
      · simp [trace_smul, trace_add, trace_conjTranspose, M.2]⟩
    refine ⟨(A, B), Subtype.ext ?_⟩
    change (1 / 2 : ℂ) • (M.1 - M.1ᴴ) + I • (-(I / 2)) • (M.1 + M.1ᴴ) = M.1
    rw [smul_smul, mul_neg, ← mul_div_assoc, I_mul_I, neg_div, neg_neg,
      ← smul_add, sub_add_add_cancel, ← two_smul ℂ, smul_smul]
    norm_num
  · intro p q
    simp only [lieBracket, complexify, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_sub, smul_smul, I_mul_I, neg_one_smul]
    abel
