import OMAStatements.S_oeis_a271082

open OMA.S_oeis_a271082
open Polynomial

noncomputable def rowStep (s : Polynomial ℤ × ℤ) (d : ℕ) : Polynomial ℤ × ℤ :=
  (X * s.1 + C s.2, s.2 * (2 : ℤ) ^ d)

noncomputable def rowSum (b : ℤ) (ds : List ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range ds.length,
    C (b * (2 : ℤ) ^ (ds.take j).sum) * X ^ (ds.length - 1 - j)

private lemma rowSum_cons (b : ℤ) (d : ℕ) (ds : List ℕ) :
    rowSum b (d :: ds) = rowSum (b * 2 ^ d) ds + C b * X ^ ds.length := by
  unfold rowSum
  rw [List.length_cons, Finset.sum_range_succ']
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hexp : ds.length + 1 - 1 - (j + 1) = ds.length - 1 - j := by omega
    rw [hexp]
    simp [pow_add, mul_assoc]
  · simp

private lemma rowFold (ds : List ℕ) (p : Polynomial ℤ) (b : ℤ) :
    ds.foldl rowStep (p, b) =
      (p * X ^ ds.length + rowSum b ds, b * (2 : ℤ) ^ ds.sum) := by
  induction ds generalizing p b with
  | nil => simp [rowSum]
  | cons d ds ih =>
    rw [List.foldl_cons]
    change ds.foldl rowStep (X * p + C b, b * 2 ^ d) = _
    rw [ih, rowSum_cons]
    simp only [List.length_cons, List.sum_cons, pow_succ, pow_add, mul_assoc]
    congr 1
    ring

private lemma rowFormula (x : ℕ) (ds : List ℕ) :
    rowPolynomial x ds =
      C (x : ℤ) * X ^ ds.length + rowSum 1 ds - C ((2 : ℤ) ^ ds.sum) := by
  change (ds.foldl rowStep (C (x : ℤ), 1)).1 -
    C (ds.foldl rowStep (C (x : ℤ), 1)).2 = _
  rw [rowFold]
  simp

private lemma rowEval (ds : List ℕ) (x : ℕ) (p : Polynomial ℤ) (b : ℤ)
    (hx : Arrives x ds) (hp : p.eval 3 = b * (x : ℤ)) :
    (ds.foldl rowStep (p, b)).1.eval 3 = (ds.foldl rowStep (p, b)).2 := by
  induction ds generalizing x p b with
  | nil =>
    change x = 1 at hx
    simpa [hx] using hp
  | cons d ds ih =>
    rcases hx with ⟨_, _, _, hd, _, hnext⟩
    rw [List.foldl_cons]
    apply ih _ _ _ hnext
    have heq : ((3 * x + 1) / 2 ^ d) * 2 ^ d = 3 * x + 1 :=
      Nat.div_mul_cancel hd
    have heqZ : (↑((3 * x + 1) / 2 ^ d) : ℤ) * 2 ^ d = 3 * (x : ℤ) + 1 := by
      exact_mod_cast heq
    change (X * p + C b).eval 3 = (b * 2 ^ d) * (↑((3 * x + 1) / 2 ^ d) : ℤ)
    simp only [eval_add, eval_mul, eval_X, eval_C, hp]
    linear_combination -b * heqZ

private lemma rowCoeff (x : ℕ) (ds : List ℕ) (hq : ds ≠ []) (k : ℕ)
    (hk : ds.length ≤ k) :
    (rowPolynomial x ds).coeff k = if ds.length = k then (x : ℤ) else 0 := by
  have hn : 0 < ds.length := List.length_pos_iff.mpr hq
  have hk0 : k ≠ 0 := by omega
  have hsum : (rowSum 1 ds).coeff k = 0 := by
    unfold rowSum
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : ds.length - 1 - j ≠ k := by omega
    rw [coeff_C_mul_X_pow, if_neg (Ne.symm hne)]
  rw [rowFormula, coeff_sub, coeff_add, hsum, add_zero]
  simp only [coeff_C_mul_X_pow, coeff_C, if_neg hk0, sub_zero, eq_comm]

private lemma rowDegree (x : ℕ) (ds : List ℕ) (hq : ds ≠ []) (hx : 0 < x) :
    (rowPolynomial x ds).natDegree = ds.length ∧
      (rowPolynomial x ds).leadingCoeff = (x : ℤ) := by
  have hc : (rowPolynomial x ds).coeff ds.length = (x : ℤ) := by
    simpa using rowCoeff x ds hq ds.length (le_refl _)
  have hc0 : (rowPolynomial x ds).coeff ds.length ≠ 0 := by
    rw [hc]
    exact_mod_cast (Nat.ne_of_gt hx)
  have hdeg : (rowPolynomial x ds).natDegree = ds.length := by
    apply le_antisymm _ (le_natDegree_of_ne_zero hc0)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    simpa [Nat.ne_of_lt hk] using rowCoeff x ds hq k (Nat.le_of_lt hk)
  exact ⟨hdeg, by simpa [leadingCoeff, hdeg] using hc⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a271082.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x ds
    simpa [rowSum] using rowFormula x ds
  · intro x ds hq hx
    have hx0 : 0 < x := by
      cases ds with
      | nil => exact (hq rfl).elim
      | cons d ds => exact Nat.zero_lt_of_lt hx.1
    refine ⟨?_, rowDegree x ds hq hx0⟩
    change ((ds.foldl rowStep (C (x : ℤ), 1)).1 -
      C (ds.foldl rowStep (C (x : ℤ), 1)).2).eval 3 = 0
    rw [eval_sub, eval_C, rowEval ds x _ _ hx (by simp), sub_self]
  · norm_num [rowPolynomial, List.foldl_cons, List.foldl_nil]
    ring
  · norm_num [rowPolynomial, List.foldl_cons, List.foldl_nil]
    ring
