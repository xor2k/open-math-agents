import OMAStatements.S_mo_381972

open OMA.S_mo_381972

theorem OMA.solution : type_of% @OMA.S_mo_381972.main := by
  refine ⟨?_, ?_, ⟨Equiv.prodSumDistrib Nat, ?_⟩, ?_, ?_⟩
  · intro X x
    rfl
  · intro X Y Z f g x
    rfl
  · rintro X Y X' Y' f g ⟨n, x | y⟩ <;> rfl
  · let distribute (X Y : Type) : (Nat ⊕ Nat) × (X × Y) ≃ ((D X × Y) ⊕ (X × D Y)) :=
      (Equiv.sumProdDistrib Nat Nat (X × Y)).trans <|
        (Equiv.prodAssoc Nat X Y).symm.sumCongr
          (((Equiv.prodAssoc Nat X Y).symm.trans
            ((Equiv.prodComm Nat X).prodCongr (Equiv.refl Y))).trans
            (Equiv.prodAssoc X Nat Y))
    refine ⟨fun X Y => (Equiv.natSumNatEquivNat.symm.prodCongr (Equiv.refl (X × Y))).trans
      (distribute X Y), ?_⟩
    rintro X Y X' Y' f g ⟨n, x, y⟩
    change distribute X' Y' (Equiv.natSumNatEquivNat.symm n, (f x, g y)) =
      Sum.map (Prod.map (dmap f) g) (Prod.map f (dmap g))
        (distribute X Y (Equiv.natSumNatEquivNat.symm n, (x, y)))
    generalize Equiv.natSumNatEquivNat.symm n = tag
    cases tag <;> rfl
  · intro h
    obtain ⟨f, _⟩ := h Empty
    exact (f (0, PUnit.unit)).elim
