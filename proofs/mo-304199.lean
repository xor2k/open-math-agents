import OMAStatements.S_mo_304199

theorem OMA.solution : type_of% @OMA.S_mo_304199.main := by
  intro R _ _ V p ℓ hp hcop hmem
  have hnotdvd : ¬ p ∣ ℓ := hp.coprime_iff_not_dvd.mp hcop
  have hℓ : ℓ ≠ 0 := fun h => hnotdvd (h ▸ dvd_zero p)
  have hcast : (ℓ : R ⧸ V) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk V), Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  have hann (x : R ⧸ V) : ℓ • x = 0 := by
    rw [nsmul_eq_mul, hcast, zero_mul]
  have : Module.Finite ℤ (R ⧸ V) :=
    Module.Finite.of_surjective (Ideal.Quotient.mk V).toAddMonoidHom.toIntLinearMap
      Ideal.Quotient.mk_surjective
  have htorsion : IsAddTorsion (R ⧸ V) := fun x =>
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨ℓ, Nat.pos_of_ne_zero hℓ, hann x⟩
  have : Finite (R ⧸ V) :=
    Module.finite_of_fg_torsion _ (isAddTorsion_iff_isTorsion_int.mp htorsion)
  change Nat.card (R ⧸ V) ≠ 0 ∧ (Nat.card (R ⧸ V)).Coprime p
  refine ⟨Nat.card_pos.ne', Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr ?_)⟩
  intro hcard
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hcard
  exact hnotdvd (hx ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hann x))
