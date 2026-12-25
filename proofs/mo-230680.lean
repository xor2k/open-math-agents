import OMAStatements.S_mo_230680
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230680.main := by
  intro Pic H2 _ _ _ f
  have hkill : ∀ L : Pic, (∃ n : ℕ, 0 < n ∧ n • L = 0) → f L = 0 := by
    rintro L ⟨n, hn, hnL⟩
    have h0 : (n : ℝ) • f L = 0 := by
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, hnL, map_zero]
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have := congrArg (fun v : H2 ↦ (n : ℝ)⁻¹ • v) h0
    simpa [smul_smul, inv_mul_cancel₀ hne] using this
  refine ⟨hkill, fun L ↦ map_neg f L, fun n m L K hn heq ↦ ?_, ?_⟩
  · have h1 : (n : ℝ) • f L = (m : ℝ) • f K := by
      have hf := congrArg f heq
      rw [map_nsmul, map_zsmul] at hf
      rwa [Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul]
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have := congrArg (fun v : H2 ↦ (n : ℝ)⁻¹ • v) h1
    simpa [smul_smul, inv_mul_cancel₀ hne, div_eq_inv_mul] using this
  · dsimp only
    let T : AddSubgroup Pic :=
      { carrier := {L | ∃ n : ℕ, 0 < n ∧ n • L = 0}
        add_mem' := fun ⟨n, hn, hnx⟩ ⟨m, hm, hmy⟩ ↦
          ⟨n * m, Nat.mul_pos hn hm, by
            rw [nsmul_add, mul_nsmul, hnx, smul_zero, zero_add,
              mul_nsmul', hmy, smul_zero]⟩
        zero_mem' := ⟨1, Nat.one_pos, by simp⟩
        neg_mem' := fun ⟨n, hn, hnx⟩ ↦ ⟨n, hn, by rw [smul_neg, hnx, neg_zero]⟩ }
    exact ⟨QuotientAddGroup.lift T f (fun L hL ↦ hkill L hL), fun _ ↦ rfl⟩
