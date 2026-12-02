import OMAStatements.S_oeis_a347840
import Mathlib

namespace OMA.S_oeis_a347840.Sol
lemma aux : ∀ k n : ℕ, 1 ≤ n → aAux k n < 2 * n := by
  intro k
  induction k with
  | zero => intro n hn; simp [aAux]; omega
  | succ k ih =>
    intro n hn
    simp only [aAux]
    split_ifs with h
    · have := ih ((n+1)/4) (by omega)
      omega
    · omega
end OMA.S_oeis_a347840.Sol

theorem OMA.solution : type_of% @OMA.S_oeis_a347840.main := by
  intro n hn
  exact OMA.S_oeis_a347840.Sol.aux n n hn
