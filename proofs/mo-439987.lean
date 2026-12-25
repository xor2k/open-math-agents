import OMAStatements.S_mo_439987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439987.main := by
  refine ⟨⟨by decide, fun k ↦ by push_cast; ring⟩, ?_, ?_⟩
  · intro V E F heul htri hF3
    refine ⟨⟨F / 2, by omega⟩, by omega, by omega, by omega⟩
  · intro n hn
    have hsum : (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (if i = 0 ∨ i = n then (1 : ℤ) else 0)) =
        1 + (-1 : ℤ) ^ n := by
      rw [Finset.sum_range_succ]
      have hsub : (∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * (if i = 0 ∨ i = n then (1 : ℤ) else 0)) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i hi hi0
          rw [Finset.mem_range] at hi
          simp [hi0, show i ≠ n by omega]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [hsub]; simp
    refine ⟨hsum, fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
    · rw [hm, ← two_mul, pow_mul]; norm_num
    · rw [hm, pow_succ, pow_mul]; norm_num
