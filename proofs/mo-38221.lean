import OMAStatements.S_mo_38221
import Mathlib

open OMA.S_mo_38221 in
theorem OMA.solution : type_of% @OMA.S_mo_38221.main := by
  intro n p r
  have h1 : boundary n (ball n p) r = ball n (p + r) \ ball n p := by
    ext x
    simp only [boundary, ball, OMA.S_mo_38221.dist, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨h0, y, hy, hd⟩
      have hp : p < x.card := by
        by_contra hc
        have := h0 x (not_lt.mp hc)
        simp at this
      refine ⟨?_, not_le.mpr hp⟩
      have hsub : x ⊆ y ∪ symmDiff x y := by
        intro a ha
        by_cases hay : a ∈ y
        · exact Finset.mem_union_left _ hay
        · exact Finset.mem_union_right _ (by simp [Finset.mem_symmDiff, ha, hay])
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    · rintro ⟨hx, hp⟩
      have hp' : p < x.card := not_le.mp hp
      refine ⟨?_, ?_⟩
      · intro y hy
        rw [Finset.card_pos]
        rw [Finset.nonempty_iff_ne_empty]; intro he
        have : x = y := by
          rw [Finset.symmDiff_eq_empty] at he
          exact he
        subst this
        omega
      · obtain ⟨y, hyx, hyc⟩ := Finset.exists_subset_card_eq (show p ≤ x.card by omega)
        refine ⟨y, by omega, ?_⟩
        have : symmDiff x y = x \ y := by
          ext a; simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
          constructor
          · rintro (h | h)
            · exact h
            · exact absurd (hyx h.1) h.2
          · intro h; exact Or.inl h
        rw [this, Finset.card_sdiff_of_subset hyx]
        omega
  refine ⟨h1, ?_⟩
  rw [h1]
  have : ball n (p + r) \ ball n p = (Finset.Ioc p (p + r)).biUnion (fun i => Finset.powersetCard i (Finset.univ : Finset (Fin n))) := by
    ext x
    simp only [ball, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Ioc, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨x.card, ⟨by omega, h⟩, rfl⟩
    · rintro ⟨i, ⟨a, b⟩, rfl⟩
      exact ⟨b, by omega⟩
  rw [this, Finset.card_biUnion]
  · simp
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr (fun x hx hx' => hij (by
      rw [Finset.mem_powersetCard] at hx hx'; omega))
