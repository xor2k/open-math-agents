import OMAStatements.S_mo_439875

namespace OMA_mo_439875

open OMA.S_mo_439875

private def diagonal {k : ℕ} (p : Fin k → List ℕ) : DiagramPair k := (p, p)

private def target : DiagramPair 4 :=
  diagonal ![[1], [1, 1], [3], [2, 2]]

private def summands : Fin 3 → DiagramPair 4 :=
  ![diagonal ![[1], [2], [3], [3, 1]],
    diagonal ![[1], [2], [3], [2, 2]],
    diagonal ![[1], [1, 1], [1, 1, 1], [2, 2]]]

private theorem admissible_diagonal {k : ℕ} (p : Fin k → List ℕ)
    (h : ∀ j, partitionRows (p j) ∧ (p j).sum = j.val + 1) :
    Admissible (diagonal p) := by
  constructor
  · intro i j hij
    apply Fin.ext
    have hs : (p i).sum = (p j).sum := congrArg List.sum hij
    rw [(h i).2, (h j).2] at hs
    omega
  · intro j
    exact ⟨(h j).1, (h j).1, (h j).2, List.forall₂_refl _⟩

private theorem target_admissible : Admissible target := by
  apply admissible_diagonal
  simp [partitionRows, Fin.forall_fin_succ]

private theorem summands_admissible : ∀ j, Admissible (summands j) := by
  intro j
  fin_cases j <;> apply admissible_diagonal <;>
    simp [partitionRows, Fin.forall_fin_succ]

private theorem summands_injective : Function.Injective summands := by
  unfold Function.Injective
  decide

private theorem summands_ne_target : ∀ j, summands j ≠ target := by
  decide

private theorem balanced : Balanced target summands (fun _ => 1) := by
  rintro ⟨d, w⟩
  cases d <;> fin_cases w <;> rfl

/-- The width-two and width-three equations force all three weights to agree. -/
private theorem minimal : Minimal target summands := by
  intro b ⟨i, hi⟩ hb j
  have h₂ := hb (true, 1)
  have h₃ := hb (true, 2)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h₂ h₃
  change (b 0 : ℤ) * (-1) + ((b 1 : ℤ) * 1 + (b 2 : ℤ) * 0) = 0 at h₂
  change (b 0 : ℤ) * 1 + ((b 1 : ℤ) * 0 + (b 2 : ℤ) * (-1)) = 0 at h₃
  have h₁₀ : b 1 = b 0 := by omega
  have h₂₀ : b 2 = b 0 := by omega
  have heq (j : Fin 3) : b j = b 0 := by
    fin_cases j
    · rfl
    · exact h₁₀
    · exact h₂₀
  rw [heq i] at hi
  rw [heq j]
  exact Nat.pos_of_ne_zero hi

end OMA_mo_439875

open OMA_mo_439875 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439875.main) := by
  intro h
  have h32 : (3 : ℕ) = 2 :=
    h.2 4 (by decide) target target_admissible 3 (by decide) summands
      summands_injective summands_admissible summands_ne_target
      (fun _ => 1) (fun _ => by decide) (by decide) balanced minimal
  omega
