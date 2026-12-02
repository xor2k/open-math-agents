import OMAStatements.S_mo_320497

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_320497.main := by
  intro n k x
  have h1 : ∀ a b : ZMod 2, a ≠ b → a + 1 = b := by decide
  have h2 : ∀ a : ZMod 2, a ≠ a + 1 := by decide
  let e : (Fin n → ZMod 2) ≃ Finset (Fin n) :=
    { toFun := fun y => Finset.univ.filter fun j => x j ≠ y j
      invFun := fun S j => if j ∈ S then x j + 1 else x j
      left_inv := by
        intro y
        ext j
        simp only [mem_filter, mem_univ, true_and]
        split_ifs with h
        · exact h1 (x j) (y j) h
        · exact not_ne_iff.mp h
      right_inv := by
        intro S
        ext j
        simp only [mem_filter, mem_univ, true_and]
        split_ifs with h
        · simpa [h] using h2 (x j)
        · simp [h] }
  have hcard : (Finset.univ.filter fun y : Fin n → ZMod 2 => hammingDist x y ≤ k).card =
      (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ k).card := by
    refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      simpa [e, hammingDist] using hy
    · intro y₁ _ y₂ _ h
      exact e.injective h
    · intro S hS
      refine ⟨e.symm S, ?_, e.apply_symm_apply S⟩
      simp only [mem_filter, mem_univ, true_and] at hS ⊢
      have he : hammingDist x (e.symm S) = S.card := by
        change (e (e.symm S)).card = S.card
        rw [e.apply_symm_apply]
      rw [he]
      exact hS
  rw [hcard]
  have hsplit : (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ k) =
      (Finset.range (k + 1)).biUnion fun i => Finset.powersetCard i (Finset.univ : Finset (Fin n)) := by
    ext S
    simp
  rw [hsplit, Finset.card_biUnion]
  · simp [Finset.card_powersetCard]
  · intro i _ j _ hij
    change Disjoint (Finset.powersetCard i Finset.univ) (Finset.powersetCard j Finset.univ)
    rw [Finset.disjoint_left]
    intro S hSi hSj
    rw [Finset.mem_powersetCard] at hSi hSj
    exact hij (hSi.2.symm.trans hSj.2)
