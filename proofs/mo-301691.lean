import OMAStatements.S_mo_301691

open OMA.S_mo_301691

namespace OMA.S_mo_301691

lemma backward_iterate_coordinate {R : Type} (n : ℕ) (x : ℕ → R) (k : ℕ) :
    (backward^[n]) x k = x (k + n) := by
  induction n generalizing x k with
  | zero => rfl
  | succ n ih =>
      first
      | rw [Function.iterate_succ_apply']
      | rw [Function.iterate_succ_apply]
      first
      | change (backward^[n]) x (k + 1) = x (k + n.succ)
        rw [ih]
        exact congrArg x (by omega)
      | change (backward^[n]) (backward x) k = x (k + n.succ)
        rw [ih]
        rfl

lemma finite_coordinates_below (s : Finset ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ k ∈ s, k < N := by
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨1, le_rfl, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨N, hN, hbound⟩ := ih
      refine ⟨max N (a + 1), hN.trans (le_max_left _ _), ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with h | h
      · subst k
        exact lt_of_lt_of_le (Nat.lt_succ_self a) (le_max_right _ _)
      · exact lt_of_lt_of_le (hbound k h) (le_max_left _ _)

end OMA.S_mo_301691

theorem OMA.solution : type_of% @OMA.S_mo_301691.main := by
  intro R inst s
  constructor
  · intro x
    funext k
    rfl
  · obtain ⟨N, hN, hbound⟩ := finite_coordinates_below s
    refine ⟨N, hN, ?_⟩
    intro n hn x
    have hvanish : ∀ k : ℕ, (backward^[n]) (projection s x) k = 0 := by
      intro k
      rw [backward_iterate_coordinate]
      have hk : k + n ∉ s := by
        intro hmem
        have hlt : k + n < N := hbound (k + n) hmem
        omega
      exact if_neg hk
    exact funext hvanish
