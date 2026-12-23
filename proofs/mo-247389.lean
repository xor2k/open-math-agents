import OMAStatements.S_mo_247389
import Mathlib

open IsLocalRing

theorem OMA.solution : type_of% @OMA.S_mo_247389.main := by
  intro k R _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    have hne : OMA.S_mo_247389.thick R n ≠ ⊤ := by
      intro h
      have : OMA.S_mo_247389.thick R n ≤ maximalIdeal R := Ideal.pow_le_self (by omega)
      exact (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (h ▸ this))
    have : Nontrivial (R ⧸ OMA.S_mo_247389.thick R n) := Ideal.Quotient.nontrivial_iff.mpr hne
    have hl : IsLocalRing (R ⧸ OMA.S_mo_247389.thick R n) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    refine ⟨?_, hl⟩
    rw [isArtinianRing_iff_isNilpotent_maximalIdeal]
    refine ⟨n + 1, ?_⟩
    rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← Ideal.map_pow]
    simp
  · intro A _ _ _
    obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hk
    refine ⟨k, ?_⟩
    have : maximalIdeal A ^ (k + 1) ≤ maximalIdeal A ^ k := Ideal.pow_le_pow_right (by omega)
    simp only [OMA.S_mo_247389.thick]
    rw [eq_bot_iff]; rw [Ideal.zero_eq_bot] at hk; exact hk ▸ this
  · intro A _ _ _ n hA f
    constructor
    · intro hf
      have hker : OMA.S_mo_247389.thick R n ≤ RingHom.ker f := by
        intro x hx
        rw [RingHom.mem_ker]
        have h1 : Ideal.map f (OMA.S_mo_247389.thick R n) ≤ OMA.S_mo_247389.thick A n := by
          simp only [OMA.S_mo_247389.thick]
          rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf _
        have := h1 (Ideal.mem_map_of_mem f hx)
        rw [hA] at this; simpa using this
      refine ⟨Ideal.Quotient.liftₐ _ f (fun x hx => hker hx), ?_, ?_⟩
      · ext x; rfl
      · intro g hg
        apply Ideal.Quotient.algHom_ext
        rw [hg]; ext x; rfl
    · rintro ⟨g, hg, -⟩
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      have hx' : x ^ (n + 1) ∈ OMA.S_mo_247389.thick R n := Ideal.pow_mem_pow hx _
      have : f x ^ (n + 1) = 0 := by
        rw [← hg, ← map_pow]
        simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx']
      exact (IsLocalRing.mem_maximalIdeal _).mpr (fun hu => by
        have := hu.pow (n + 1)
        rw [‹f x ^ (n + 1) = 0›] at this
        exact not_isUnit_zero this)
  · intro A B _ _ _ _ u n m h g
    ext x
    rfl
