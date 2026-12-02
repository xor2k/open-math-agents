import OMAStatements.S_mo_428329

open Polynomial

namespace OMA.S_mo_428329

-- A rational function satisfying a monic polynomial equation over ℂ[X] belongs to ℂ[X].
private lemma polynomial_composition {f g : ℂ[X]} {y : RatFunc ℂ}
    (hg : g.Monic) (hgdeg : g.natDegree = 10)
    (hy : aeval y g = algebraMap ℂ[X] (RatFunc ℂ) f) :
    ∃ p : ℂ[X], g.comp p = f := by
  have hIntegral : IsIntegral ℂ[X] y := by
    refine ⟨g.map (algebraMap ℂ ℂ[X]) - C f, (hg.map _).sub_of_left ?_, ?_⟩
    · apply degree_C_le.trans_lt
      rw [degree_map, degree_eq_natDegree hg.ne_zero, hgdeg]
      norm_num
    · change aeval y (g.map (algebraMap ℂ ℂ[X]) - C f) = 0
      rw [map_sub, aeval_map_algebraMap, aeval_C, hy, sub_self]
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hIntegral
  refine ⟨p, (IsFractionRing.injective ℂ[X] (RatFunc ℂ)) ?_⟩
  rw [comp_eq_aeval]
  change (IsScalarTower.toAlgHom ℂ ℂ[X] (RatFunc ℂ)) (aeval p g) = _
  rw [← aeval_algHom_apply]
  change aeval (algebraMap ℂ[X] (RatFunc ℂ) p) g = _
  rw [hp, hy]

-- adapted from `coeff_comp_C_mul_X` in proofs/mo-510730.lean
private lemma coeff_comp_scale (P : ℂ[X]) (a : ℂ) (k : ℕ) :
    (P.comp (C a * X)).coeff k = P.coeff k * a ^ k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, coeff_add, coeff_add, hp, hq, add_mul]
  | monomial n c =>
    rw [monomial_comp, mul_pow, ← map_pow, ← C_mul_X_pow_eq_monomial,
      ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rfl
    · simp

private noncomputable def lowerTerms : ℂ[X] := X ^ 4 + X ^ 3 + X ^ 2 + X

private noncomputable def witness : ℂ[X] := X ^ 10 + lowerTerms

private lemma witness_degree : witness.natDegree = 10 := by
  unfold witness lowerTerms
  compute_degree!

-- A nonzero translation supplies the four coefficients of degrees six through nine.
-- With zero translation, the four coefficients of degrees one through four suffice.
private lemma witness_translate_support (d : ℂ) :
    4 ≤ ((Finset.Icc 1 9).filter (fun k => (witness.comp (X + C d)).coeff k ≠ 0)).card := by
  classical
  by_cases hd : d = 0
  · subst d
    simp only [map_zero, add_zero, comp_X]
    have hsub : Finset.Icc 1 4 ⊆ (Finset.Icc 1 9).filter (fun k => witness.coeff k ≠ 0) := by
      intro k hk
      obtain ⟨hk₁, hk₄⟩ := Finset.mem_Icc.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk₁, by omega⟩, ?_⟩
      interval_cases k <;> norm_num [witness, lowerTerms, coeff_X_pow, coeff_X]
    exact (show 4 ≤ (Finset.Icc 1 4 : Finset ℕ).card by decide).trans
      (Finset.card_le_card hsub)
  · have hlow : (lowerTerms.comp (X + C d)).natDegree ≤ 4 := by
      rw [natDegree_comp, natDegree_X_add_C, mul_one]
      unfold lowerTerms
      compute_degree!
    have hsub : Finset.Icc 6 9 ⊆
        (Finset.Icc 1 9).filter (fun k => (witness.comp (X + C d)).coeff k ≠ 0) := by
      intro k hk
      obtain ⟨hk₆, hk₉⟩ := Finset.mem_Icc.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk₉⟩, ?_⟩
      rw [witness, add_comp, pow_comp, X_comp, coeff_add,
        coeff_eq_zero_of_natDegree_lt (show (lowerTerms.comp (X + C d)).natDegree < k by omega),
        add_zero, coeff_X_add_C_pow]
      exact mul_ne_zero (pow_ne_zero _ hd)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega))))
    exact (show 4 ≤ (Finset.Icc 6 9 : Finset ℕ).card by decide).trans
      (Finset.card_le_card hsub)

end OMA.S_mo_428329

open OMA.S_mo_428329 in
theorem OMA.solution : type_of% @OMA.S_mo_428329.main := by
  classical
  intro h
  obtain ⟨g, y, hg, hgdeg, hcard, hy⟩ := h witness witness_degree
  obtain ⟨p, hp⟩ := polynomial_composition hg hgdeg hy
  have hpdeg : p.natDegree = 1 := by
    have hdeg := congrArg natDegree hp
    rw [natDegree_comp, hgdeg, witness_degree] at hdeg
    omega
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hpdeg.le
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hpdeg
  let d := -(a⁻¹ * b)
  have hd : a * d + b = 0 := by
    dsimp [d]
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ ha, one_mul, neg_add_cancel]
  have hlinear : (C a * X + C b).comp (X + C d) = C a * X := by
    simp only [add_comp, mul_comp, X_comp, C_comp, mul_add, ← C_mul]
    rw [add_assoc, ← C_add, hd, C_0, add_zero]
  have hshift : witness.comp (X + C d) = g.comp (C a * X) := by
    rw [← hp, comp_assoc, hlinear]
  have hsubset :
      (Finset.Icc 1 9).filter (fun k => (witness.comp (X + C d)).coeff k ≠ 0) ⊆
        (Finset.Icc 1 9).filter (fun k => g.coeff k ≠ 0) := by
    intro k hk
    obtain ⟨hk, hkne⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hk, ?_⟩
    rw [hshift, coeff_comp_scale] at hkne
    exact fun hzero => hkne (by rw [hzero, zero_mul])
  exact (by decide : ¬ (4 : ℕ) ≤ 3)
    ((witness_translate_support d).trans ((Finset.card_le_card hsubset).trans hcard))
