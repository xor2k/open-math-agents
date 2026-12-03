import OMAStatements.S_mo_334729

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334729.main) := by
  intro h
  have h1 := h (ZMod 2) 1
  have hcard : Nat.card (ZMod 2) = 2 := by simp
  rw [hcard] at h1
  have hrhs :
      (∑ k ∈ Finset.range (1 + 1),
        2 ^ ((1 - k) * k) * (OMA.S_mo_334729.qbinom 2 1 k) ^ 2 *
          OMA.S_mo_334729.glOrder 2 k) = 2 := by
    decide
  rw [hrhs] at h1
  have hlhs :
      Nat.card {p : Matrix (Fin 1) (Fin 1) (ZMod 2) × Matrix (Fin 1) (Fin 1) (ZMod 2) //
        p.1 * p.2 = 0} = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  omega
