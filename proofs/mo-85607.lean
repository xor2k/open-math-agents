import OMAStatements.S_mo_85607

/-!
Proof that in a finite Galois extension `L / K` with Dedekind domain `A` having fraction
field `K`, integral closure `B` in `L`, and maximal ideal `P` of `B` lying over `p` of `A`,
the order of the inertia group `P.inertia (L ≃ₐ[K] L)` equals `P.ramificationIdx A *
Field.finInsepDegree (A ⧸ p) (B ⧸ P)`, and hence equals `P.ramificationIdx A` if and only
if the residue field extension `(B ⧸ P) / (A ⧸ p)` is separable.

We combine the fundamental identity `r * e * f = |Gal(L/K)|`, orbit-stabilizer for the
transitive action on primes over `p`, the isomorphism `(Stab P) / (Inertia P) ≃ Aut((B ⧸ P) / (A ⧸ p))`,
normality of the residue extension (so `|Aut| = finSepDegree`), and `finSepDegree * finInsepDegree = f`.
-/

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_85607.main := by
  intro A K L B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p P _ _ _
  let := Ideal.Quotient.field p
  let := Ideal.Quotient.field P
  let := IsIntegralClosure.MulSemiringAction A K L B
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain A K L B
  have : Module.Finite A B := IsIntegralClosure.finite A K L B
  have : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have : IsGaloisGroup (L ≃ₐ[K] L) A B := IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) A B K L
  have h_inj : Function.Injective (algebraMap A B) := by
    have hcomp : (algebraMap B L).comp (algebraMap A B) = (algebraMap K L).comp (algebraMap A K) := by
      ext a
      simp [← IsScalarTower.algebraMap_apply]
    have hcomp_inj : Function.Injective ((algebraMap B L).comp (algebraMap A B)) := by
      rw [hcomp]
      exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
    exact Function.Injective.of_comp hcomp_inj
  have : Module.IsTorsionFree A B := by
    refine Module.IsTorsionFree.of_smul_eq_zero ?_
    intro a b hab
    rw [Algebra.smul_def, mul_eq_zero] at hab
    rcases hab with ha | hb
    · left
      exact h_inj (ha.trans (map_zero (algebraMap A B)).symm)
    · exact Or.inr hb
  have : Module.Finite (A ⧸ p) (B ⧸ P) := by
    have : Module.Finite A (B ⧸ P) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ A P).toLinearMap Ideal.Quotient.mk_surjective
    exact Module.Finite.of_restrictScalars_finite A (A ⧸ p) (B ⧸ P)
  have : Normal (A ⧸ p) (B ⧸ P) := Ideal.Quotient.normal (L ≃ₐ[K] L) p P
  have h_aut_eq_sep : Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) =
      Field.finSepDegree (A ⧸ p) (B ⧸ P) :=
    (Nat.card_congr (Normal.algHomEquivAut (A ⧸ p) (AlgebraicClosure (B ⧸ P))
      (E := B ⧸ P))).symm
  have h_idx : Subgroup.index (P.inertia (MulAction.stabilizer (L ≃ₐ[K] L) P)) =
      Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) :=
    Nat.card_congr (Ideal.Quotient.stabilizerQuotientInertiaEquiv (L ≃ₐ[K] L) p P).toEquiv
  have h_stab : Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) P) =
      Nat.card (P.inertia (L ≃ₐ[K] L)) * Field.finSepDegree (A ⧸ p) (B ⧸ P) := by
    rw [← h_aut_eq_sep, ← h_idx,
      ← ((P.inertia (L ≃ₐ[K] L)).subgroupOf (MulAction.stabilizer (L ≃ₐ[K] L) P)).card_mul_index,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Ideal.inertia_le_stabilizer (M := L ≃ₐ[K] L) P)).toEquiv,
      AddSubgroup.subgroupOf_inertia]
  have h_orb : (p.primesOver B).ncard * Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) P) =
      Nat.card (L ≃ₐ[K] L) := by
    rw [← Algebra.IsInvariant.orbit_eq_primesOver A B (L ≃ₐ[K] L) p P]
    simpa using Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (L ≃ₐ[K] L) P)
  have h_fund : (p.primesOver B).ncard *
      (P.ramificationIdx A * (Field.finSepDegree (A ⧸ p) (B ⧸ P) *
        Field.finInsepDegree (A ⧸ p) (B ⧸ P))) = Nat.card (L ≃ₐ[K] L) := by
    have h0 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p B (L ≃ₐ[K] L)
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P (L ≃ₐ[K] L),
      Ideal.inertiaDegIn_eq_inertiaDeg p P (L ≃ₐ[K] L),
      Ideal.inertiaDeg_eq_of_isMaximal p P,
      ← Field.finSepDegree_mul_finInsepDegree (A ⧸ p) (B ⧸ P)] at h0
    exact h0
  have h_sep_ne : Field.finSepDegree (A ⧸ p) (B ⧸ P) ≠ 0 := NeZero.ne _
  have h_primes_ne : (p.primesOver B).ncard ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h_orb
    exact Nat.card_pos.ne' h_orb.symm
  have h_eq : (p.primesOver B).ncard * Field.finSepDegree (A ⧸ p) (B ⧸ P) *
        Nat.card (P.inertia (L ≃ₐ[K] L)) =
      (p.primesOver B).ncard * Field.finSepDegree (A ⧸ p) (B ⧸ P) *
        (P.ramificationIdx A * Field.finInsepDegree (A ⧸ p) (B ⧸ P)) := by
    calc
      (p.primesOver B).ncard * Field.finSepDegree (A ⧸ p) (B ⧸ P) *
          Nat.card (P.inertia (L ≃ₐ[K] L))
          = (p.primesOver B).ncard * Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) P) := by
            rw [h_stab]; ring
      _ = Nat.card (L ≃ₐ[K] L) := h_orb
      _ = (p.primesOver B).ncard *
            (P.ramificationIdx A * (Field.finSepDegree (A ⧸ p) (B ⧸ P) *
              Field.finInsepDegree (A ⧸ p) (B ⧸ P))) := h_fund.symm
      _ = (p.primesOver B).ncard * Field.finSepDegree (A ⧸ p) (B ⧸ P) *
            (P.ramificationIdx A * Field.finInsepDegree (A ⧸ p) (B ⧸ P)) := by ring
  have h_card : Nat.card (P.inertia (L ≃ₐ[K] L)) =
      P.ramificationIdx A * Field.finInsepDegree (A ⧸ p) (B ⧸ P) :=
    mul_left_cancel₀ (mul_ne_zero h_primes_ne h_sep_ne) h_eq
  refine ⟨h_card, ?_⟩
  rw [h_card, mul_eq_left₀ (P.ramificationIdx_pos A).ne',
    ← separableClosure.eq_top_iff, ← IntermediateField.finrank_eq_one_iff_eq_top,
    Field.finInsepDegree]
