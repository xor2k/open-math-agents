import OMAStatements.S_oeis_a029766

open OMA.S_oeis_a029766

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a029766.main) := by
  classical
  intro claim
  let edges := (⊤ : SimpleGraph (Fin 3)).edgeFinset
  -- A tree on three vertices is determined by its two edges and its root.
  let encode : UnaryBinary 3 → (edges.powersetCard 2 : Type) × Fin 3 := fun t =>
    (⟨t.val.1.edgeFinset, by
      apply Finset.mem_powersetCard.mpr
      refine ⟨SimpleGraph.edgeFinset_mono le_top, ?_⟩
      have h := t.property.1.card_edgeFinset
      simp only [Fintype.card_fin] at h
      omega⟩, t.val.2)
  have injective : Function.Injective encode := by
    intro t u h
    apply Subtype.ext
    apply Prod.ext
    · apply SimpleGraph.edgeFinset_inj.mp
      exact congrArg (fun x => x.1.val) h
    · change (encode t).2 = (encode u).2
      exact congrArg Prod.snd h
  have bound : Nat.card (UnaryBinary 3) ≤ 9 := by
    refine (Nat.card_le_card_of_injective encode injective).trans ?_
    rw [Nat.card_prod, Nat.card_eq_finsetCard, Nat.card_fin, Finset.card_powersetCard]
    rw [show edges.card = 3 by
      change (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide]
    decide
  have one : binaryPartitions 1 = 1 := by
    rw [binaryPartitions, dif_pos (by decide : (1 : ℕ) ≤ 1)]
  have two : binaryPartitions 2 = 2 := by
    rw [binaryPartitions, dif_neg (by decide : ¬ (2 : ℕ) ≤ 1)]
    change binaryPartitions 1 + binaryPartitions 1 = 2
    rw [one]
  have h := claim 3 (by decide)
  change Nat.card (UnaryBinary 3) = 6 * binaryPartitions 2 at h
  rw [two] at h
  omega
