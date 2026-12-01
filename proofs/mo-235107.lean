import OMAStatements.S_mo_235107

theorem OMA.solution : type_of% @OMA.S_mo_235107.main := by
  intro P R M _ _ _ _ line H _ germ germ_injective germ_zero u n _ hpow
  apply germ_injective
  rw [germ_zero]
  funext p
  -- Conjugation reduces a stalk endomorphism to multiplication by its value at one.
  let scalar : Module.End (R p) (M p) ≃+* R p :=
    ((line p).conjRingEquiv.trans (RingEquiv.moduleEndSelf (R := R p)).symm).trans
      (RingEquiv.toOpposite (R p)).symm
  have hnil : IsNilpotent (germ u p) := ⟨n, hpow p⟩
  exact (map_eq_zero_iff scalar scalar.injective).mp (hnil.map scalar).eq_zero
