import OMAStatements.S_mo_254325

namespace OMA.S_mo_254325.Proof

open MvPowerSeries

private lemma mul_eq_zero_of_fst_eq_zero {k : Type} [Field k] {x y : DualNumber k}
    (hx : x.fst = 0) (hy : y.fst = 0) : x * y = 0 := by
  ext <;> simp [hx, hy]

private lemma eq_zero_of_contraction {k : Type} [Field k] (a₁ b : k)
    (atFirst : Node b →ₐ[DualNumber k] Node a₁)
    (firstLocal : (residue a₁).comp atFirst.toRingHom = residue b)
    (firstBranch : atFirst (coordinate b 1) ∈ Ideal.span {epsilon a₁}) :
    b = 0 := by
  have hrel : coordinate b 0 * coordinate b 1 = baseScalar b (parameter b) := by
    have h0 : Ideal.Quotient.mk (nodeIdeal b) (relation b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    simpa [coordinate, baseScalar, relation, sub_eq_zero] using h0
  have hmap : atFirst (coordinate b 0) * atFirst (coordinate b 1) = baseScalar a₁ (parameter b) := by
    rw [← map_mul, hrel]
    exact atFirst.commutes (parameter b)
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp firstBranch
  obtain ⟨U, hU⟩ := Ideal.Quotient.mk_surjective (atFirst (coordinate b 0))
  obtain ⟨W, hW⟩ := Ideal.Quotient.mk_surjective w
  have hquot : Ideal.Quotient.mk (nodeIdeal a₁) (U * (W * C DualNumber.eps)) =
      Ideal.Quotient.mk (nodeIdeal a₁) (C (parameter b)) := by
    rw [map_mul, map_mul, hU, hW]
    change atFirst (coordinate b 0) * (w * epsilon a₁) = baseScalar a₁ (parameter b)
    rw [hw, hmap]
  have hmem : U * (W * C DualNumber.eps) - C (parameter b) ∈ nodeIdeal a₁ :=
    Ideal.Quotient.eq.mp hquot
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton'.mp hmem
  let π := (TrivSqZeroExt.fstHom k k k).toRingHom
  have he : π DualNumber.eps = 0 := rfl
  have hp (c : k) : π (parameter c) = 0 := rfl
  have hQfst : (constantCoeff Q).fst = 0 := by
    have h := congrArg (MvPowerSeries.map π) hQ
    simp only [relation, map_mul, map_sub, map_C, map_X, he, hp, map_zero, mul_zero,
      sub_zero] at h
    have hX (i : Fin 2) : (X i : MvPowerSeries (Fin 2) k) ≠ 0 := by
      intro hi
      have hc := congrArg (coeff (Finsupp.single i 1)) hi
      simpa [coeff_X] using hc
    have hzero := (mul_eq_zero.mp h).resolve_right (mul_ne_zero (hX 0) (hX 1))
    change π (constantCoeff Q) = 0
    rw [← constantCoeff_map, hzero, map_zero]
  have hUfst : (constantCoeff U).fst = 0 := by
    have h1 : seriesResidue k U = residue a₁ (Ideal.Quotient.mk (nodeIdeal a₁) U) := rfl
    rw [hU] at h1
    have h2 : residue a₁ (atFirst (coordinate b 0)) = residue b (coordinate b 0) :=
      DFunLike.congr_fun firstLocal (coordinate b 0)
    rw [h2] at h1
    simpa [seriesResidue, residue, coordinate] using h1
  have hconst := congrArg constantCoeff hQ
  simp only [map_mul, map_sub, relation, constantCoeff_X, constantCoeff_C,
    mul_zero, zero_sub] at hconst
  have hLHS : constantCoeff Q * -(parameter a₁) = 0 := by
    rw [mul_neg, mul_eq_zero_of_fst_eq_zero hQfst (y := parameter a₁) rfl, neg_zero]
  have hRHS : constantCoeff U * (constantCoeff W * DualNumber.eps) = 0 := by
    rw [← mul_assoc, mul_comm (constantCoeff U) (constantCoeff W), mul_assoc,
      mul_eq_zero_of_fst_eq_zero hUfst (y := DualNumber.eps) rfl, mul_zero]
  rw [hLHS, hRHS, zero_sub] at hconst
  have hpb : parameter b = 0 := by
    simpa using hconst.symm
  exact congrArg TrivSqZeroExt.snd hpb

end OMA.S_mo_254325.Proof

theorem OMA.solution : type_of% @OMA.S_mo_254325.main := by
  intro k _ a₁ a₂ b atFirst _ firstLocal _ firstBranch _
  have hb : b = 0 := OMA.S_mo_254325.Proof.eq_zero_of_contraction a₁ b atFirst firstLocal firstBranch
  subst b
  exact ⟨AlgEquiv.refl⟩
