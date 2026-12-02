import OMAStatements.S_mo_235052

open OMA.S_mo_235052

private abbrev SwapPair := Fin 3 × Fin 3

/-- The four saturated chains from the identity to the reverse permutation. -/
private def chains : Finset (Fin 3 → SwapPair) :=
  { ![(0, 1), (1, 2), (0, 1)], ![(0, 1), (0, 2), (1, 2)],
    ![(1, 2), (0, 1), (1, 2)], ![(1, 2), (0, 2), (0, 1)] }

private theorem chain_filter :
    (Finset.univ.filter IsChain : Finset (Fin 3 → SwapPair)) = chains := by
  have check : ∀ s : Fin 3 → SwapPair, IsChain s ↔ s ∈ chains := by
    decide +kernel
  ext s
  simpa using check s

private def columnProduct (A : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 3) : ℤ :=
  ∏ k, (A k i - A k j)

private theorem columnProduct_reverse (A : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 3) :
    columnProduct A j i = -columnProduct A i j := by
  simp only [columnProduct, Fin.prod_univ_three]
  ring

/-- In the four chain terms, each mixed term in the product of the sums of
the adjacent column differences occurs exactly once. -/
private theorem alpha_three (A : Matrix (Fin 3) (Fin 3) ℤ) :
    alpha 3 A = columnProduct A 0 2 - columnProduct A 0 1 - columnProduct A 1 2 := by
  unfold alpha
  rw [chain_filter]
  simp (disch := decide) [chains, columnProduct, Fin.prod_univ_three]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_235052.main := by
  intro A
  constructor
  · intro k l
    have invariant (i j : Fin 3) :
        columnProduct (A.submatrix (Equiv.swap k l) id) i j = columnProduct A i j :=
      Equiv.prod_comp (Equiv.swap k l) (fun r => A r i - A r j)
    simp only [alpha_three, invariant]
  · intro i j hij
    have reindex (a b : Fin 3) :
        columnProduct (A.submatrix id (Equiv.swap i j)) a b =
          columnProduct A (Equiv.swap i j a) (Equiv.swap i j b) := rfl
    simp only [alpha_three, reindex]
    clear reindex
    have cases : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases cases i with rfl | rfl | rfl <;>
      rcases cases j with rfl | rfl | rfl <;> try contradiction
    all_goals
      simp (disch := decide) only [Equiv.swap_apply_def, if_pos, if_neg,
        columnProduct_reverse A 0 1, columnProduct_reverse A 0 2,
        columnProduct_reverse A 1 2]
      ring
