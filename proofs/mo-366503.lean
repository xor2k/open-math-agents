import OMAStatements.S_mo_366503

open OMA.S_mo_366503
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_366503.main := by
  classical
  intro n P hP m g hg
  let I : Ideal (RingN n) := Ideal.span (circuitPolys P)
  let J := testIdeal P g
  let r : RingN n →+* MvPolynomial (Fin n ⊕ Fin m) ℂ :=
    (rename Sum.inl).toRingHom
  have hIP : I ≤ P := by
    apply Ideal.span_le.mpr
    rintro p ⟨S, q, hq, rfl⟩
    change q ∈ P.comap (rename ((↑) : S → Fin n)).toRingHom
    rw [hq]
    exact Ideal.subset_span (Set.mem_singleton q)
  have hsep : separator g ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  have hr : I ≤ J.comap r := by
    apply Ideal.span_le.mpr
    intro p hp
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩)
  have hgc (i : Fin m) : g i ∈ P := by
    rw [← hg]
    exact Ideal.subset_span (Set.mem_range_self i)
  change I.radical = P ↔ 1 ∈ J
  constructor
  · intro h
    have hsum : (∑ i, X (Sum.inr i) * r (g i)) ∈ J.radical := by
      apply Ideal.sum_mem
      intro i _
      apply Ideal.mul_mem_left
      have hi : g i ∈ I.radical := h.symm ▸ hgc i
      obtain ⟨k, hk⟩ := hi
      refine ⟨k, ?_⟩
      rw [← map_pow]
      exact hr hk
    have hone : (1 : MvPolynomial (Fin n ⊕ Fin m) ℂ) ∈ J.radical := by
      have hadd := J.radical.add_mem (Ideal.le_radical hsep) hsum
      change (1 - (∑ i, X (Sum.inr i) * r (g i))) +
        (∑ i, X (Sum.inr i) * r (g i)) ∈ J.radical at hadd
      simpa only [sub_add_cancel] using hadd
    obtain ⟨k, hk⟩ := hone
    simpa only [one_pow] using hk
  · intro h
    apply le_antisymm
    · exact (Ideal.radical_mono hIP).trans (le_of_eq hP.radical)
    rw [← hg]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [Ideal.radical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    intro Q hQ
    rcases hQ with ⟨hIQ, hprime⟩
    have : Q.IsPrime := hprime
    by_contra hi
    let K := FractionRing (RingN n ⧸ Q)
    let f : RingN n →+* K :=
      (algebraMap (RingN n ⧸ Q) K).comp (Ideal.Quotient.mk Q)
    have hfi : f (g i) ≠ 0 := by
      intro he
      apply hi
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply IsFractionRing.injective (RingN n ⧸ Q) K
      simpa [f] using he
    let e : MvPolynomial (Fin n ⊕ Fin m) ℂ →+* K :=
      eval₂Hom (f.comp C) (Sum.elim (fun j => f (X j))
        (fun j => if j = i then (f (g i))⁻¹ else 0))
    have her : e.comp r = f := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [e, r]
      · intro j
        simp [e, r]
    have he (p : RingN n) : e (r p) = f p := DFunLike.congr_fun her p
    have hJe : J ≤ RingHom.ker e := by
      apply Ideal.span_le.mpr
      intro p hp
      rcases Set.mem_insert_iff.mp hp with rfl | ⟨q, hq, rfl⟩
      · change e (separator g) = 0
        rw [separator, map_sub, map_one, map_sum]
        simp only [map_mul]
        change 1 - (∑ j, e (X (Sum.inr j)) * e (r (g j))) = 0
        simp only [he]
        have hX (j : Fin m) : e (X (Sum.inr j)) =
            if j = i then (f (g i))⁻¹ else 0 := by simp [e]
        simp only [hX, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        exact sub_eq_zero.mpr (inv_mul_cancel₀ hfi).symm
      · change e (r q) = 0
        rw [he]
        have hqQ : q ∈ Q := hIQ (Ideal.subset_span hq)
        change algebraMap (RingN n ⧸ Q) K (Ideal.Quotient.mk Q q) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hqQ, map_zero]
    have hone : e 1 = 0 := hJe h
    exact one_ne_zero ((map_one e).symm.trans hone)
