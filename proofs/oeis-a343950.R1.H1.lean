import OMAReductions.R_oeis_a343950_R1
import Mathlib

namespace OMA.R_oeis_a343950_R1

private def squareCheck (x y z : ℕ) : Bool :=
  let s := x ^ 2 + 4 * y ^ 2 + 5 * z ^ 2
  decide (s = s.sqrt * s.sqrt)

private lemma isSquare_of_check {x y z : ℕ} (h : squareCheck x y z = true) :
    IsSquare (x ^ 2 + 4 * y ^ 2 + 5 * z ^ 2) :=
  ⟨_, of_decide_eq_true h⟩

/-- Choose `2 ^ k` and a second summand `t`, leaving a positive third summand `x`. -/
private def search (n : ℕ) : Bool :=
  (List.range' 1 7).any fun k =>
    let p := 2 ^ k
    (List.range' 1 (n - p - 1)).any fun t =>
      let x := n - p - t
      squareCheck x p t || squareCheck x t p

private lemma search_correct {n : ℕ} (h : search n = true) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (∃ k : ℕ, 1 ≤ k ∧ (y = 2 ^ k ∨ z = 2 ^ k)) ∧
      IsSquare (x ^ 2 + 4 * y ^ 2 + 5 * z ^ 2) := by
  obtain ⟨k, hk, h⟩ := List.any_eq_true.mp h
  let p := 2 ^ k
  obtain ⟨t, ht, h⟩ := List.any_eq_true.mp h
  let x := n - p - t
  have hk₁ : 1 ≤ k := (List.mem_range'_1.mp hk).1
  obtain ⟨ht₁, ht₂⟩ := List.mem_range'_1.mp ht
  have hp : 0 < p := Nat.two_pow_pos k
  have hx : 0 < x := by dsimp [x]; omega
  have hsum : x + p + t = n := by dsimp [x]; omega
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact ⟨x, p, t, hx, hp, ht₁, hsum, ⟨k, hk₁, Or.inl rfl⟩, isSquare_of_check h⟩
  · exact ⟨x, t, p, hx, ht₁, hp, by omega, ⟨k, hk₁, Or.inr rfl⟩, isSquare_of_check h⟩

private theorem search_checked : ∀ i : Fin 143, search (i.val + 8) = true := by
  decide +kernel

end OMA.R_oeis_a343950_R1

theorem OMA.solution : OMA.R_oeis_a343950_R1.H1 := by
  intro n hn h₇
  let i : Fin 143 := ⟨n - 8, by omega⟩
  have hi : i.val + 8 = n := by dsimp [i]; omega
  exact OMA.R_oeis_a343950_R1.search_correct (hi ▸ OMA.R_oeis_a343950_R1.search_checked i)
