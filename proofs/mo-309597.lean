import OMAStatements.S_mo_309597
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi

theorem OMA.solution : type_of% @OMA.S_mo_309597.main := by
  intro m k _ _ c a recA
  let block (n : ℕ) (i : Fin k) := a (n + i.val)
  obtain ⟨N, M, hlt, heq⟩ : ∃ N M : ℕ, N < M ∧ block N = block M := by
    obtain ⟨x, y, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite block
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · exact ⟨x, y, hxy, h⟩
    · exact ⟨y, x, hyx, h.symm⟩
  have same (t : ℕ) : a (N + t) = a (M + t) := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht : t < k
      · exact congrFun heq ⟨t, ht⟩
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt ht)
      rw [Nat.add_comm k s, ← Nat.add_assoc, ← Nat.add_assoc, recA, recA]
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.add_assoc, Nat.add_assoc, ih (s + i.val) (by omega)]
  refine ⟨N, M - N, by omega, ?_⟩
  intro n hn
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show N + t + (M - N) = M + t by omega]
  exact (same t).symm
