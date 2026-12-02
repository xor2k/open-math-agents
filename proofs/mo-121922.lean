import OMAStatements.S_mo_121922

namespace OMA.P121922

open OMA.S_mo_121922

private theorem nonneg_on_mixtures {n : ℕ} (L : Joint n →L[ℝ] ℝ)
    (hL : ∀ p ∈ stdSimplex ℝ (Fin n), 0 ≤ L (productLaw p))
    {P : Joint n} (hP : P ∈ mixtures n) : 0 ≤ L P := by
  have hsub : productLaw '' stdSimplex ℝ (Fin n) ⊆ {Q : Joint n | 0 ≤ L Q} := by
    rintro Q ⟨p, hp, rfl⟩
    exact hL p hp
  exact closure_minimal (convexHull_min hsub (convex_halfSpace_ge L.toLinearMap.isLinear 0))
    (isClosed_le continuous_const L.continuous) hP

private noncomputable def expectationMap {n : ℕ} (h : Fin n → ℝ) : Joint n →L[ℝ] ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (h i * h j) • ContinuousLinearMap.proj (i, j)

private theorem expectationMap_apply {n : ℕ} (h : Fin n → ℝ) (P : Joint n) :
    expectationMap h P = expectation P h := by
  simp [expectationMap, expectation, smul_eq_mul]

private theorem expectation_productLaw {n : ℕ} (p h : Fin n → ℝ) :
    expectation (productLaw p) h = (∑ i, h i * p i) ^ 2 := by
  calc
    expectation (productLaw p) h = ∑ i, ∑ j, (h i * p i) * (h j * p j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold productLaw
      ring
    _ = _ := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]

private noncomputable def cycleGapMap : Joint 5 →L[ℝ] ℝ :=
  let coord : Fin 5 × Fin 5 → Joint 5 →L[ℝ] ℝ := ContinuousLinearMap.proj
  (∑ i : Fin 5, ∑ j : Fin 5, coord (i, j)) -
    (4 : ℝ) • (coord (0, 1) + coord (1, 2) + coord (2, 3) + coord (3, 4) + coord (4, 0))

private theorem cycleGapMap_apply (P : Joint 5) : cycleGapMap P = cycleGap P := by
  simp [cycleGapMap, cycleGap, smul_eq_mul, mul_add]

-- The nonadjacent vertices b and e can be merged into the one with the larger
-- sum of neighbors. The remaining path is bipartite, so its edge sum is
-- bounded by the product of the sums on its two parts.
private theorem cycle_bound (a b c d e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ (a + b + c + d + e) ^ 2 - 4 * (a * b + b * c + c * d + d * e + e * a) := by
  rcases le_total c d with h | h
  · have hedge : a * b + b * c + c * d + d * e + e * a ≤ (a + d) * (b + c + e) := by
      nlinarith only [mul_nonneg hb (sub_nonneg.mpr h), mul_nonneg ha hc]
    nlinarith only [hedge, sq_nonneg ((a + d) - (b + c + e))]
  · have hedge : a * b + b * c + c * d + d * e + e * a ≤ (a + c) * (b + d + e) := by
      nlinarith only [mul_nonneg he (sub_nonneg.mpr h), mul_nonneg ha hd]
    nlinarith only [hedge, sq_nonneg ((a + c) - (b + d + e))]

private theorem sum_fin_five {α : Type*} [AddCommMonoid α] (f : Fin 5 → α) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private theorem cycleGap_productLaw (p : Fin 5 → ℝ) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ cycleGap (productLaw p) := by
  have hmass : (∑ i : Fin 5, ∑ j : Fin 5, productLaw p (i, j)) = (∑ i, p i) ^ 2 := by
    rw [pow_two, Finset.sum_mul]
    simp only [productLaw, Finset.mul_sum]
  unfold cycleGap
  rw [hmass]
  simpa only [sum_fin_five, productLaw, add_assoc] using
    cycle_bound (p 0) (p 1) (p 2) (p 3) (p 4) (hp 0) (hp 1) (hp 2) (hp 3) (hp 4)

private noncomputable def witness : Joint 5 := fun (i, j) =>
  if i = j then 13 / 145 else if i + 1 = j ∨ j + 1 = i then 8 / 145 else 0

private theorem witness_probability : symmetricProbability witness := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [witness]
    split_ifs <;> norm_num
  · intro i j
    simp only [witness, eq_comm, or_comm]
  · simp only [sum_fin_five]
    norm_num [witness, Fin.ext_iff, Fin.val_add]

private theorem witness_gap : cycleGap witness < 0 := by
  unfold cycleGap
  rw [witness_probability.2.2]
  norm_num [witness, Fin.ext_iff, Fin.val_add]

-- The quadratic form of the witness, multiplied by 145, is the sum of the
-- squares of the cyclic forms with coefficients (2, 1, -1, -1, 1) and
-- five times the square of the total.
private theorem witness_expectation (h : Fin 5 → ℝ) : 0 ≤ expectation witness h := by
  let a := h 0
  let b := h 1
  let c := h 2
  let d := h 3
  let e := h 4
  have hsum : expectation witness h =
      ((2 * a + b - c - d + e) ^ 2 + (2 * b + c - d - e + a) ^ 2 +
        (2 * c + d - e - a + b) ^ 2 + (2 * d + e - a - b + c) ^ 2 +
        (2 * e + a - b - c + d) ^ 2 + 5 * (a + b + c + d + e) ^ 2) / 145 := by
    simp only [expectation, sum_fin_five]
    norm_num [witness, Fin.ext_iff, Fin.val_add, a, b, c, d, e]
    ring
  rw [hsum]
  positivity

private theorem cycleGap_nonneg {P : Joint 5} (hP : P ∈ mixtures 5) : 0 ≤ cycleGap P := by
  rw [← cycleGapMap_apply]
  exact nonneg_on_mixtures cycleGapMap (fun p hp => by
    rw [cycleGapMap_apply]
    exact cycleGap_productLaw p hp.1) hP

end OMA.P121922

open OMA.S_mo_121922 OMA.P121922 in
theorem OMA.solution : type_of% @OMA.S_mo_121922.main := by
  refine ⟨?_, fun _ hP => cycleGap_nonneg hP, ?_⟩
  · intro n P hP h
    rw [← expectationMap_apply]
    exact nonneg_on_mixtures (expectationMap h) (fun p _ => by
      rw [expectationMap_apply, expectation_productLaw]
      positivity) hP
  · exact ⟨witness, witness_probability, witness_expectation, witness_gap,
      fun hP => (not_lt_of_ge (cycleGap_nonneg hP)) witness_gap⟩
