import OMAStatements.S_mo_483660
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_483660.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q v hq hv
    constructor
    · simp [hv]
      ring
    · simp [map_mul, hq]
  · intro q₁ q₂ v
    simp [star_mul, mul_assoc]
  · intro q v₁ v₂ c
    constructor
    · rw [mul_add, add_mul]
    · simp only [← Quaternion.coe_mul_eq_smul]
      rw [← mul_assoc q, ← Quaternion.coe_commutes, mul_assoc, mul_assoc, mul_assoc]
  · intro q hq
    constructor
    · intro h
      have hsq : star q * q = 1 := by
        rw [Quaternion.star_mul_self, hq, Quaternion.coe_one]
      have hcomm : ∀ v : Quaternion ℝ, v.re = 0 → q * v = v * q := by
        intro v hv
        calc
          q * v = q * v * (star q * q) := by rw [hsq, mul_one]
          _ = (q * v * star q) * q := (mul_assoc _ _ _).symm
          _ = v * q := by rw [h v hv]
      let i : Quaternion ℝ := ⟨0, 1, 0, 0⟩
      let j : Quaternion ℝ := ⟨0, 0, 1, 0⟩
      have hi := hcomm i rfl
      have hj := hcomm j rfl
      have hiJ : q.imK = -q.imK := by
        simpa [i] using (Quaternion.imJ_mul q i).symm.trans
          ((congrArg (fun x : Quaternion ℝ => x.imJ) hi).trans (Quaternion.imJ_mul i q))
      have hiK : -q.imJ = q.imJ := by
        simpa [i] using (Quaternion.imK_mul q i).symm.trans
          ((congrArg (fun x : Quaternion ℝ => x.imK) hi).trans (Quaternion.imK_mul i q))
      have hjK : q.imI = -q.imI := by
        simpa [j] using (Quaternion.imK_mul q j).symm.trans
          ((congrArg (fun x : Quaternion ℝ => x.imK) hj).trans (Quaternion.imK_mul j q))
      have himI : q.imI = 0 := by linarith
      have himJ : q.imJ = 0 := by linarith
      have himK : q.imK = 0 := by linarith
      have hreal : q = (q.re : Quaternion ℝ) :=
        Quaternion.ext _ _ rfl himI himJ himK
      have hre : q.re ^ 2 = 1 := by
        simpa [Quaternion.normSq_def', himI, himJ, himK] using hq
      rcases sq_eq_one_iff.mp hre with h1 | h1
      · left
        rw [h1, Quaternion.coe_one] at hreal
        exact hreal
      · right
        rw [h1, Quaternion.coe_neg, Quaternion.coe_one] at hreal
        exact hreal
    · rintro (rfl | rfl) v _
      · rw [star_one, one_mul, mul_one]
      · rw [← Quaternion.coe_one, ← Quaternion.coe_neg, Quaternion.star_coe,
          Quaternion.coe_commutes, mul_assoc, ← Quaternion.coe_mul, neg_mul_neg,
          one_mul, Quaternion.coe_one, mul_one]
