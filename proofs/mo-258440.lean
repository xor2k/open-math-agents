import OMAStatements.S_mo_258440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258440.main := by
  intro V _ _ 𝓑 t k l hk hl
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset V).powersetCard t) (t := 𝓑) (fun T B => T ⊆ B)
  have e1 : ∀ T ∈ (Finset.univ : Finset V).powersetCard t,
      (𝓑.bipartiteAbove (fun T B => T ⊆ B) T).card = l := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    exact hl T hT.2
  have e2 : ∀ B ∈ 𝓑,
      (((Finset.univ : Finset V).powersetCard t).bipartiteBelow (fun T B => T ⊆ B) B).card
        = k.choose t := by
    intro B hB
    have : ((Finset.univ : Finset V).powersetCard t).bipartiteBelow (fun T B => T ⊆ B) B
        = B.powersetCard t := by
      ext T
      simp [Finset.bipartiteBelow, Finset.mem_powersetCard]
      tauto
    rw [this, Finset.card_powersetCard, hk B hB]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2] at key
  simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul] at key
  rw [Nat.mul_comm]; exact key
