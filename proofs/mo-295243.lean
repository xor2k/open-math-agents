import OMAStatements.S_mo_295243
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295243.main := by
  intro n k A hn h01 hrow
  have hd : (k : ℤ) ∣ A.det := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := Matrix.det_updateCol_sum A (Fin.last m) (fun _ => (1 : ℤ))
    have e : (fun r => ∑ i, (fun _ : Fin (m + 1) => (1 : ℤ)) i • A r i)
        = (k : ℤ) • (fun _ => (1 : ℤ)) := by
      funext r
      have := hrow r
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, one_mul]
      exact_mod_cast this
    rw [e, Matrix.det_updateCol_smul] at h
    simp only [one_smul] at h
    exact ⟨_, h.symm⟩
  refine ⟨hd, fun h0 => ?_⟩
  obtain ⟨t, ht⟩ := hd
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
    exact h0 ht
  rw [ht, abs_mul, Nat.abs_cast]
  have : 1 ≤ |t| := Int.one_le_abs ht0
  nlinarith [Nat.cast_nonneg (α := ℤ) k]
