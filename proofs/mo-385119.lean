import OMAStatements.S_mo_385119
import Mathlib

open OMA.S_mo_385119

theorem OMA.solution : type_of% @OMA.S_mo_385119.main := by
  have hker : ∀ (R : Type _) [CommRing R] (I : Ideal R),
      RingHom.ker (toFormalComp R I) = ⨅ n : ℕ, I ^ n := by
    intro R _ I
    ext r
    simp only [RingHom.mem_ker, Ideal.mem_iInf, Subtype.ext_iff, funext_iff,
      toFormalComp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Subring.coe_zero, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨hker, ?_, ?_, ?_⟩
  · intro R _ _ _ I hI
    have hinj : Function.Injective (toFormalComp R I) := by
      rw [injective_iff_map_eq_zero]
      intro r hr
      have hmem : r ∈ ⨅ n : ℕ, I ^ n := by
        rw [← hker R I]
        exact hr
      have hbot : (⨅ n : ℕ, I ^ n) = ⊥ :=
        Ideal.iInf_pow_eq_bot_of_isDomain I hI
      rw [hbot] at hmem
      exact hmem
    refine ⟨hinj, fun r s M1 M2 hM => ?_⟩
    ext i j
    exact hinj (congrFun (congrFun hM i) j)
  · intro R _ _ _ I hI
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hmem : r ∈ ⨅ n : ℕ, I ^ n := by
      rw [← hker R I]
      exact hr
    have hle : (⨅ n : ℕ, I ^ n) ≤ ⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n :=
      iInf_mono fun n => Ideal.pow_right_mono hI n
    have hbot : (⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n) = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R) Ideal.IsPrime.ne_top'
    have h0 : r ∈ (⊥ : Ideal R) := hbot ▸ hle hmem
    exact h0
  · intro k L _ _ _ _ r s A
    constructor
    · intro hfix
      have hex : ∀ i j, ∃ b : k, algebraMap k L b = A i j := fun i j =>
        (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) (K := L) (A i j)).mpr
          fun σ => hfix σ i j
      choose B hB using hex
      refine ⟨Matrix.of B, ?_, ?_⟩
      · ext i j; exact hB i j
      · intro B' hB'
        ext i j
        apply (algebraMap k L).injective
        change algebraMap k L (B' i j) = algebraMap k L (B i j)
        rw [hB i j]
        exact congrFun (congrFun hB' i) j
    · rintro ⟨B, rfl, _⟩ σ i j
      exact σ.commutes (B i j)
