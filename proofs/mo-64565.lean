import OMAStatements.S_mo_64565
import Mathlib.Algebra.Group.Int.Defs

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64565.main) := by
  intro h
  let S : ℕ → ℕ → AddSubgroup ℤ := fun i x => if x < i then ⊤ else ⊥
  have mono : ∀ i j, i ≤ j → ∀ x, S i x ≤ S j x := by
    intro i j hij x
    by_cases hx : x < i
    · simp [S, hx, Nat.lt_of_lt_of_le hx hij]
    · simp [S, hx]
  have cover : ∀ x (a : ℤ), ∃ i, a ∈ S i x := by
    intro x a
    exact ⟨x + 1, by simp [S]⟩
  obtain ⟨i, hi⟩ := h ℕ (fun _ => ℤ) S mono cover (fun _ => 1)
  have heq : (1 : ℤ) = 0 := AddSubgroup.mem_bot.mp (by simpa [S] using hi i)
  exact absurd heq (by decide)
