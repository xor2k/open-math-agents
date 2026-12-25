import OMAStatements.S_mo_261715
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_261715.main := by
  intro V _ _ H x
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨1, one_pos, by simpa using hy⟩
    | zero => exact ⟨1, one_pos, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨m, hm, hy⟩ := hy
      obtain ⟨n, hn, hz⟩ := hz
      refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
      rw [smul_add]
      refine H.add_mem ?_ ?_
      · rw [mul_comm, mul_smul]
        exact H.nsmul_mem hy n
      · rw [mul_smul]
        exact H.nsmul_mem hz m
    | smul q y _ hy =>
      obtain ⟨n, hn, hy⟩ := hy
      refine ⟨q.den * n, Nat.mul_pos q.den_pos hn, ?_⟩
      have h : (q.den * n) • (q • y) = q.num • (n • y) := by
        rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ n y,
          ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul]
        congr 1
        push_cast
        rw [← Rat.mul_den_eq_num q]
        ring
      rw [h]
      exact H.zsmul_mem hy _
  · rintro ⟨n, hn, h⟩
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have h2 : x = (n : ℚ)⁻¹ • (n • x) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hn', one_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h)
