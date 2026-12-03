import OMAStatements.S_arxiv_2503_13692

open OMA.S_arxiv_2503_13692

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13692.main := by
  classical
  intro A B hfinite M hminor
  funext n
  apply Set.ext
  intro f
  change f ∈ M n ↔ ∀ k, Preserves f (projections A k) (M k)
  constructor
  · intro hf k r hr
    have hex : ∀ i : Fin (n + 1), ∃ j : Fin (k + 1),
        (fun x : Fin (k + 1) → A => x j) = r i := by
      intro i
      exact hr i
    choose α hα using hex
    have heq : (fun x : Fin (k + 1) → A => f (fun i => r i x)) =
        (fun x : Fin (k + 1) → A => f (x ∘ α)) := by
      funext x
      apply congrArg f
      funext i
      exact (congrFun (hα i) x).symm
    rw [heq]
    exact hminor n k f hf α
  · intro hf
    let r : Fin (n + 1) → (Fin (n + 1) → A) → A := fun i x => x i
    have hr : ∀ i, r i ∈ projections A n := by
      intro i
      exact ⟨i, rfl⟩
    exact hf n r hr
