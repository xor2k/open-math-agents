import OMAStatements.S_mo_482599

open OMA.S_mo_482599

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482599.main) := by
  intro h
  have plane : IsProjPlane (Set.univ : Set Empty) ∅ := by
    simp [IsProjPlane]
  have characteristic : HasCharacteristic (Set.univ : Set Empty) ∅ 2 := by
    intro Q hQ
    have hEmpty : Q = ∅ := by
      ext x
      exact x.elim
    have hCard := hQ.2.1
    simp [hEmpty] at hCard
  obtain ⟨D, _, φ, _⟩ := h Empty ∅ plane 2 Nat.prime_two characteristic
  have hVector : (fun _ : Fin 3 => (1 : D)) ≠ 0 := by
    intro heq
    exact one_ne_zero (congrFun heq 0)
  exact (φ.symm (Projectivization.mk D _ hVector)).elim
