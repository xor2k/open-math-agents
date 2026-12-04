import OMAStatements.S_mo_260038

open OMA.S_mo_260038

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260038.main) := by
  intro h
  let p : Ideal ℚ := ⊥
  let hp : p.IsPrime := Ideal.isPrime_bot
  let R := Localization.AtPrime p
  let e : ℚ ≃ₐ[ℚ] R :=
    IsLocalization.atUnits ℚ p.primeCompl (by
      intro x hx
      exact isUnit_iff_ne_zero.mpr (by simpa [p] using hx))
  have hm : IsLocalRing.maximalIdeal R = ⊥ := by
    ext x
    rw [Ideal.mem_bot, IsLocalRing.mem_maximalIdeal]
    obtain ⟨y, rfl⟩ := e.surjective x
    constructor
    · intro hn
      by_contra hy
      exact hn ((isUnit_iff_ne_zero.mpr
        (show y ≠ 0 from fun hy' => hy (by simp [hy']))).map e.toRingHom)
    · rintro hx
      rw [hx]
      exact not_isUnit_zero
  have hcomplete : IsAdicComplete (IsLocalRing.maximalIdeal R) R := by
    rw [hm]
    infer_instance
  let C := CompletedAtPrime p
  let f : ℚ ≃+* C :=
    e.toRingEquiv.trans (AdicCompletion.ofAlgEquiv (IsLocalRing.maximalIdeal R)).toRingEquiv
  let hd : IsDomain C := f.symm.injective.isDomain f.symm
  let g : C ≃ₐ[C] FractionRing C :=
    IsLocalization.atUnits C (nonZeroDivisors C) (by
      intro x hx
      obtain ⟨y, rfl⟩ := f.surjective x
      exact (isUnit_iff_ne_zero.mpr (by
        intro hy
        subst y
        simp at hx)).map f.toRingHom)
  obtain ⟨i, hi, _⟩ := (h ℚ p).2
  have hz (x : FractionQuotient p) : x = 0 := by
    refine Submodule.Quotient.induction_on _ x ?_
    intro z
    obtain ⟨r, hr⟩ := g.surjective z
    have hmem : z ∈ ((Algebra.linearMap C (FractionRing C)).range.restrictScalars ℚ) :=
      ⟨r, (g.commutes r).symm.trans hr⟩
    simpa using hmem
  exact one_ne_zero (hi ((hz (i 1)).trans (hz (i 0)).symm))
