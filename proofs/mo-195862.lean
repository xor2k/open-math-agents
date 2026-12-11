import OMAStatements.S_mo_195862

namespace OMA.S_mo_195862

private def twoCells : YoungDiagram where
  cells := {(0, 0), (0, 1)}
  isLowerSet := by
    intro b a hab hb
    rcases a with ⟨i, j⟩
    rcases b with ⟨m, n⟩
    change (i ≤ m ∧ j ≤ n) at hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at hb ⊢
    omega

private def emptyDiagram : YoungDiagram where
  cells := ∅
  isLowerSet := by
    intro a b hab ha
    exact (Finset.notMem_empty a ha).elim

private theorem emptyTranspose : emptyDiagram.transpose = emptyDiagram := by
  ext c
  change c ∈ emptyDiagram.transpose ↔ c ∈ emptyDiagram
  rw [YoungDiagram.mem_transpose]
  change c.swap ∈ (∅ : Finset Cell) ↔ c ∈ (∅ : Finset Cell)
  simp

private theorem twoIndices : indices twoCells emptyDiagram = {0, 1} := by
  simp [indices, twoCells, emptyDiagram, content]

private theorem regularTwo : Regular twoCells emptyDiagram 2 := by
  constructor
  · intro s hs
    have h : s = (0, 0) ∨ s = (0, 1) := by simpa [twoCells] using hs
    rcases h with rfl | rfl <;>
      norm_num [linearFactor, hook, YoungDiagram.row, YoungDiagram.col, twoCells,
        emptyDiagram, Finset.filter_insert, Finset.filter_singleton, Finset.card_insert_of_notMem]
  · constructor
    · simp [emptyDiagram]
    · rw [emptyTranspose, twoIndices]
      intro k hk _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> norm_num [linearFactor]

private theorem predictedTwo : predicted twoCells emptyDiagram 2 = (3 : ℂ)⁻¹ := by
  unfold predicted
  rw [emptyTranspose, twoIndices]
  norm_num [coefficient, twoCells, emptyDiagram, delta, content, linearFactor,
    Finset.prod_insert, Finset.sum_insert, zpow_neg]

end OMA.S_mo_195862

open OMA.S_mo_195862

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195862.main) := by
  intro h
  have he := h twoCells emptyDiagram 2 regularTwo
  rw [predictedTwo] at he
  have hz : Z twoCells emptyDiagram 2 = 1 := by simp [Z, emptyDiagram]
  rw [hz] at he
  have hn : (3 : ℂ) ≠ 0 := by norm_num
  have hm := congrArg (fun z : ℂ => z * 3) he
  rw [one_mul, inv_mul_cancel₀ hn] at hm
  norm_num at hm
