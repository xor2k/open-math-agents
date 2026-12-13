import OMAStatements.S_mo_295303

theorem OMA.solution : type_of% @OMA.S_mo_295303.main := by
  intro p hp
  have hprime : Prime (p : ℤ_[p]) := PadicInt.prime_p
  have h : ¬ ∃ K : Ideal ℤ_[p], IsCompl (Ideal.span {(p : ℤ_[p])}) K := by
    rintro ⟨K, hK⟩
    have hbot : K = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      have hm : (p : ℤ_[p]) * x ∈ Ideal.span {(p : ℤ_[p])} ⊓ K :=
        ⟨Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), K.mul_mem_left _ hx⟩
      rw [hK.inf_eq_bot] at hm
      exact (mul_eq_zero.mp (show (p : ℤ_[p]) * x = 0 from hm)).resolve_left hprime.ne_zero
    apply hprime.not_unit
    apply Ideal.span_singleton_eq_top.mp
    simpa [hbot] using hK.sup_eq_top
  refine ⟨h, fun hs => h ?_⟩
  exact exists_isCompl (Ideal.span {(p : ℤ_[p])} : Submodule ℤ_[p] ℤ_[p])
