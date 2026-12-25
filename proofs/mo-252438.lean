import OMAStatements.S_mo_252438

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_252438.main := by
  intro R K L _ _ _ _ _ _ _ _ _ _ _
  have hinj : Function.Injective (Polynomial.map (algebraMap R K)) :=
    Polynomial.map_injective _ (IsFractionRing.injective R K)
  have lift : ∀ P : K[X], (∀ k, IsIntegral R (P.coeff k)) → ∃ Q : R[X], Q.map (algebraMap R K) = P := by
    intro P h
    refine (mem_lifts P).mp ((lifts_iff_coeff_lifts P).mpr fun k => ?_)
    exact IsIntegrallyClosed.isIntegral_iff.mp (h k)
  have power : ∀ P : K[X], P.Monic → ∀ n : ℕ, n ≠ 0 →
      (∃ Q : R[X], Q.map (algebraMap R K) = P ^ n) → ∃ Q : R[X], Q.map (algebraMap R K) = P := by
    rintro P hP n hn ⟨Q, hQ⟩
    have hQm : Q.Monic := by
      apply monic_of_injective (IsFractionRing.injective R K)
      rw [hQ]; exact hP.pow n
    obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hQm
      (show P ∣ Q.map (algebraMap R K) by rw [hQ]; exact dvd_pow_self P hn)
    rw [hP.leadingCoeff, C_1, mul_one] at hg
    exact ⟨g, hg⟩
  refine ⟨fun P hP => ?_, fun Q hQ => ?_, power⟩
  · set P' := P.map (algebraMap K L) with hP'
    have hsplit : P' = (P'.roots.map fun a => X - C a).prod :=
      (IsAlgClosed.splits P').eq_prod_roots_of_monic (hP.map _)
    constructor
    · intro h
      have hco : ∀ k, IsIntegral R (P.coeff k) := by
        intro k
        have : IsIntegral R (P'.coeff k) := by
          let S := integralClosure R L
          have : P' ∈ lifts (algebraMap S L) := by
            rw [hsplit]
            refine Subsemiring.multiset_prod_mem _ _ fun q hq => ?_
            obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hq
            refine (mem_lifts _).mpr ⟨X - C (⟨a, h a ha⟩ : S), ?_⟩
            rw [Polynomial.map_sub, map_X, map_C]
            rfl
          obtain ⟨b, hb⟩ := (lifts_iff_coeff_lifts P').mp this k
          rw [← hb]
          exact b.2
        rw [hP', coeff_map] at this
        exact (isIntegral_algebraMap_iff (algebraMap K L).injective).mp this
      obtain ⟨Q, hQ⟩ := lift P hco
      exact ⟨Q, hQ, fun Q' hQ' => hinj (hQ'.trans hQ.symm)⟩
    · rintro ⟨Q, hQ, -⟩ a ha
      have hQm : Q.Monic := by
        apply monic_of_injective (IsFractionRing.injective R K)
        rw [hQ]; exact hP
      refine ⟨Q, hQm, ?_⟩
      have hr := (mem_roots'.mp ha).2
      rw [IsRoot.def, hP', ← hQ, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
        eval_map] at hr
      exact hr
  · have pb := AdjoinRoot.powerBasis' hQ
    exact ⟨Module.Free.of_basis (AdjoinRoot.powerBasis' hQ).basis,
      (Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' hQ).basis).trans (by simp)⟩
