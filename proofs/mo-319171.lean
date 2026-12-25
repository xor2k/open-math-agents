import OMAStatements.S_mo_319171
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319171.main := by
  intro b h0 h1 h2 n p
  have hv : ∀ n k, n < k → b n k = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact h1 j
    | succ n ih =>
      intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [h2, ih (j + 1) (by omega), ih j (by omega)]
      simp
  have hd : ∀ n, b n n = n.factorial := by
    intro n
    induction n with
    | zero => rw [h0]; rfl
    | succ n ih =>
      rw [h2, hv n (n + 1) (by omega), ih, Nat.factorial_succ, Nat.zero_add]
  refine ⟨hd n, ?_, ?_⟩
  · intro h
    by_contra hn
    have h3 := h n (by omega)
    rw [hd n] at h3
    exact Nat.factorial_ne_zero n h3
  · intro h k hk
    exact hv n k (by omega)
